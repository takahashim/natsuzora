# frozen_string_literal: true

require_relative 'compiled_lexer'
require_relative 'parse_error'
require_relative 'diff_marker'
require_relative 'scalar_type'
require_relative 'ast/scalar'
require_relative 'ast/record'
require_relative 'ast/list'
require_relative 'ast/ref'
require_relative 'field'
require_relative 'type_def'
require_relative 'document'

module Natsuzora
  module Contract
    # Parser for contract notation.
    # Uses LexerKit stream directly without creating Token objects.
    class Parser
      # The most levels of nested blocks a schema may have.
      MAX_NESTING = 100

      def initialize(input)
        # Valid UTF-8 is checked first, whatever the declared encoding of the
        # string (`spec/contract.md`, "文字エンコーディング").
        unless input.b.force_encoding(Encoding::UTF_8).valid_encoding?
          raise ParseError.new('invalid UTF-8', 0, 0)
        end

        # Columns count characters (`spec/contract.md`, "パースエラーの位置").
        @stream = CompiledLexer.instance.stream(input.b.force_encoding(Encoding::UTF_8), column: :char)
        # Byte offset of the most recently consumed token; used for EOF error messages
        # and for errors that point back at the just-read identifier (e.g. unknown scalar type).
        # Its line and column are found only for an error.
        @last_start = 0
        # Type of the most recently consumed token (nil before the first one)
        @prev_type = nil
        # Nesting depth of the blocks being parsed (`spec/contract.md`, "リソースの上限")
        @depth = 0
      end

      # Parse the entire contract file.
      def parse_file
        types = {}

        skip_separators

        while type_definition?
          check_line_start
          type_name, contract = parse_type_def
          raise_current_parse_error("duplicate type '#{type_name}'") if types.key?(type_name)

          types[type_name] = TypeDef.new(contract)
          skip_separators
        end

        root = parse_object_body
        raise_current_parse_error('unexpected token after fields') unless eof?

        Document.new(
          types: types,
          fields: build_fields_from_object(root)
        ).check_types_defined!
      end

      # Parse with diff markers (2-generation support).
      def parse_file_with_diff
        types = {}
        fields = {}
        seen_field = false

        skip_separators

        until eof?
          check_line_start
          marker = try_parse_diff_marker

          if type_definition?
            type_name, type_def = parse_type_def_with_diff(marker)
            raise_current_parse_error('type definitions must come before fields') if seen_field
            raise_current_parse_error("duplicate type '#{type_name}'") if types.key?(type_name)

            types[type_name] = type_def
          elsif current_type == :IDENTIFIER
            name, field = parse_field_with_diff(marker)
            seen_field = true
            raise_current_parse_error("duplicate field '#{name}'") if fields.key?(name)

            fields[name] = field
          elsif marker
            raise_current_parse_error("expected field name or 'type' after diff marker")
          else
            raise_current_parse_error('unexpected token after fields')
          end

          skip_separators
        end

        Document.new(types: types, fields: fields).check_types_defined!
      end

      private

      def current_type
        @stream.token_name
      end

      def current_text
        @stream.text
      end

      def peek_type
        @stream.peek_token_name
      end

      def eof?
        @stream.eof?
      end

      def advance
        @last_start = @stream.start unless eof?
        @prev_type = current_type unless eof?
        text = @stream.text
        @stream.advance
        text
      end

      def check_error!
        return unless @stream.error?

        line, col = @stream.line_col
        # The token is one byte: the message shows the whole character it starts.
        char = @stream.input.byteslice(@stream.start, 4).force_encoding(Encoding::UTF_8).scrub[0]
        raise ParseError.new("unexpected character '#{char}'", line, col)
      end

      # A field (or type definition) starts on a new line (`spec/contract.md`, "フィールド区切り").
      def check_line_start
        return if @prev_type.nil? || @prev_type == :NEWLINE

        raise_current_parse_error('a field must start on a new line')
      end

      # A `}` that closes a block is on its own line, or follows the `{` of an empty block.
      def check_block_end
        return unless !eof? && current_type == :CLOSE_BRACE
        return if @prev_type == :NEWLINE || @prev_type == :OPEN_BRACE

        raise_current_parse_error("'}' must be on its own line")
      end

      def skip_separators
        while !eof? && (current_type == :NEWLINE || current_type == :COMMENT)
          check_error!
          advance
        end
        check_error! unless eof?
      end

      def expect_token(type, message)
        return if !eof? && current_type == type

        raise_at_current_or_last(message)
      end

      def expect_identifier
        check_error!
        raise_at_current_or_last('expected field name (lowercase identifier)') if eof? || current_type != :IDENTIFIER

        advance
      end

      def expect_type_name
        check_error!
        raise_at_current_or_last('expected type name (uppercase identifier)') if eof? || current_type != :TYPE_NAME

        advance
      end

      def try_parse_diff_marker
        return nil if eof?

        check_error!
        case current_type
        when :PLUS
          advance
          DiffMarker::ADDED
        when :MINUS
          advance
          DiffMarker::REMOVED
        when :STAR
          advance
          DiffMarker::CHANGED
        end
      end

      def type_definition?
        return false if eof?
        return false unless current_type == :IDENTIFIER && current_text == 'type'

        peek_type == :TYPE_NAME
      end

      def parse_type_def
        advance # consume 'type'
        type_name = expect_type_name
        expect_token(:OPEN_BRACE, "expected '{' after type name")
        [type_name, parse_braced_object_body]
      end

      def parse_type_def_with_diff(marker)
        raise_current_parse_error('* marker is not allowed for type definitions') if marker == DiffMarker::CHANGED

        advance # consume 'type'
        type_name = expect_type_name
        expect_token(:OPEN_BRACE, "expected '{' after type name")
        current_body, next_body = parse_braced_object_body_pair(true)
        contract = marker == DiffMarker::ADDED ? next_body : current_body
        next_contract = marker.nil? && next_body != current_body ? next_body : nil
        [type_name, TypeDef.new(contract, marker: marker, next_contract: next_contract)]
      end

      def parse_object_body
        parse_object_body_pair(false).first
      end

      # Parses an object body for the two generations: `[current, next]`. With
      # +diff+, fields may carry markers: `+` fields exist only in the next
      # object, `-` fields only in the current one, `*` fields have the left
      # type in the current object and the right type in the next.
      def parse_object_body_pair(diff)
        current = {}
        following = {}
        current_required = []
        following_required = []

        skip_separators

        while !eof? && current_type != :CLOSE_BRACE
          skip_separators
          break if eof? || current_type == :CLOSE_BRACE

          check_line_start
          marker = diff ? try_parse_diff_marker : nil
          name = expect_identifier
          raise_current_parse_error("duplicate field '#{name}'") if current.key?(name) || following.key?(name)

          current_contract, next_contract = parse_field_types(marker, diff)
          unless marker == DiffMarker::ADDED
            current_required << name
            current[name] = current_contract
          end
          unless marker == DiffMarker::REMOVED
            following_required << name
            following[name] = next_contract
          end
          skip_separators
        end
        check_block_end

        [AST::Record.new(current, current_required), AST::Record.new(following, following_required)]
      end

      def parse_field_with_diff(marker)
        name = expect_identifier
        current_contract, next_contract = parse_field_types(marker, true)
        field = case marker
                when DiffMarker::ADDED then Field.new(next_contract, marker: marker)
                when DiffMarker::REMOVED then Field.new(current_contract, marker: marker)
                when DiffMarker::CHANGED then Field.new(current_contract, marker: marker, next_type: next_contract)
                else
                  Field.new(current_contract, next_type: next_contract == current_contract ? nil : next_contract)
                end
        [name, field]
      end

      # The types of one field for the two generations: `[current, next]`.
      def parse_field_types(marker, diff)
        raise_at_current_or_last("expected ':' or '{'") if eof?

        check_error!
        case current_type
        when :COLON
          advance
          first = parse_type_pair(diff)
          if !eof? && current_type == :ARROW
            raise_current_parse_error("'->' is only allowed with * marker") unless marker == DiffMarker::CHANGED

            advance
            return [first[0], parse_type_pair(diff)[1]]
          end

          raise_at_current_or_last("* marker requires '->' for type change") if marker == DiffMarker::CHANGED

          first
        when :OPEN_BRACE
          raise_current_parse_error('* marker is not allowed for nested objects') if marker == DiffMarker::CHANGED

          parse_braced_object_body_pair(diff)
        else
          raise_current_parse_error("expected ':' or '{'")
        end
      end

      def parse_braced_object_body_pair(diff)
        advance # consume '{'
        inner = within_block { parse_object_body_pair(diff) }
        expect_token(:CLOSE_BRACE, "expected '}'")
        advance
        inner
      end

      # Runs the block of a `{ ... }` against the nesting limit.
      def within_block
        @depth += 1
        raise_current_parse_error("blocks are nested deeper than #{MAX_NESTING} levels") if @depth > MAX_NESTING
        yield
      ensure
        @depth -= 1
      end

      def parse_braced_object_body
        advance # consume '{'
        inner = within_block { parse_object_body }
        expect_token(:CLOSE_BRACE, "expected '}'")
        advance
        inner
      end

      def raise_current_parse_error(message)
        line, col = @stream.line_col
        raise ParseError.new(message, line, col)
      end

      def raise_at_current_or_last(message)
        line, col = eof? ? @stream.line_col_at(@last_start) : @stream.line_col
        raise ParseError.new(message, line, col)
      end

      def parse_type
        parse_type_pair(false).first
      end

      # A type for the two generations: `[current, next]`.
      def parse_type_pair(diff)
        raise_at_current_or_last('expected type') if eof?

        check_error!
        # Check for array type: []type or []{...}
        if current_type == :OPEN_BRACKET
          advance
          expect_token(:CLOSE_BRACKET, "expected ']'")
          advance

          raise_at_current_or_last("expected type after '[]'") if eof?

          current_items, next_items =
            case current_type
            when :OPEN_BRACE
              parse_braced_object_body_pair(diff)
            when :TYPE_NAME
              ref = parse_type_reference
              [ref, ref]
            else
              scalar = parse_scalar_type
              [scalar, scalar]
            end

          return [AST::List.new(current_items), AST::List.new(next_items)]
        end

        # Check for type reference (uppercase)
        if current_type == :TYPE_NAME
          ref = parse_type_reference
          return [ref, ref]
        end

        scalar = parse_scalar_type
        [scalar, scalar]
      end

      def parse_type_reference
        type_name = expect_type_name
        AST::Ref.new(type_name)
      end

      def parse_scalar_type
        type_name = expect_identifier

        scalar_type = case type_name
                      when 'string' then ScalarType::STRING
                      when 'integer' then ScalarType::INTEGER
                      when 'bool' then ScalarType::BOOL
                      when 'scalar' then ScalarType::SCALAR
                      else
                        raise ParseError.new(
                          "unknown type '#{type_name}' (did you mean to use uppercase for a type reference?)",
                          *@stream.line_col_at(@last_start)
                        )
                      end

        AST::Scalar.new(scalar_type, parse_modifier)
      end

      def parse_modifier
        return AST::Scalar::Modifier::NONE if eof?

        check_error!
        case current_type
        when :QUESTION
          advance
          AST::Scalar::Modifier::NULLABLE
        when :EXCLAMATION
          advance
          AST::Scalar::Modifier::REQUIRED
        else
          AST::Scalar::Modifier::NONE
        end
      end

      def build_fields_from_object(object_contract)
        object_contract.properties.transform_values do |contract|
          Field.new(contract)
        end
      end
    end

    # Parse contract notation into a resolved Contract.
    def self.parse(input)
      parser = Parser.new(input)
      file = parser.parse_file
      file.to_contract
    end

    # Parse contract notation into a Document.
    def self.parse_file(input)
      parser = Parser.new(input)
      parser.parse_file
    end

    # Parse contract notation with diff markers.
    def self.parse_file_with_diff(input)
      parser = Parser.new(input)
      parser.parse_file_with_diff
    end
  end
end
