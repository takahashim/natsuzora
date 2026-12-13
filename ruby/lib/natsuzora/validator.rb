# frozen_string_literal: true

module Natsuzora
  # Centralized validation functions for Natsuzora templates
  module Validator
    class << self
      # Validate an identifier (variable name, each binding, include argument key)
      #
      # Rules:
      # - Cannot be a reserved word (if, unless, else, each, as, in, of, unsecure, true, false, null, include)
      # - Cannot start with '_' (reserved for internal use)
      # - Cannot contain '@' (reserved for future use)
      #
      # +at+ is the token the name comes from: its position goes into the error, and is
      # found only then.
      def validate_identifier!(name, at = nil)
        raise ReservedWordError.new("'#{name}' is a reserved word", line: at&.line, column: at&.column) if Token::RESERVED_WORDS.include?(name)

        raise ParseError.new("Identifier cannot start with '_': #{name}", line: at&.line, column: at&.column) if name.start_with?('_')

        return unless name.include?('@')

        raise ParseError.new("Identifier cannot contain '@': #{name}", line: at&.line, column: at&.column)
      end

      # Validate an include name at parse time
      #
      # Lexer ensures each segment follows Identifier rules (starts with letter).
      # This validates additional constraints:
      # - Must start with '/'
      # - Must have at least one segment after '/'
      def validate_include_name_syntax!(name, at = nil)
        raise ParseError.new("Include name must start with '/'", line: at&.line, column: at&.column) unless name.start_with?('/')

        return unless name == '/'

        raise ParseError.new('Include name must have at least one segment', line: at&.line, column: at&.column)
      end

      # Validate an include name at load time
      #
      # Defense in depth: re-check basic rules even though lexer enforces them
      def validate_include_name_runtime!(name)
        raise IncludeError, "Include name must start with '/': #{name}" unless name.start_with?('/')

        # These should be impossible with the new lexer, but check anyway
        return unless name.include?('..') || name.include?('//') || name.include?('\\') || name.include?(':')

        raise IncludeError, "Invalid include name: #{name}"
      end

      # Strings in the data must be valid UTF-8 (spec 2.0, 3.2). The bytes are
      # read as UTF-8 whatever encoding the string carries, as for templates.
      def validate_utf8!(string)
        return unless string.is_a?(String)
        return if string.b.force_encoding(Encoding::UTF_8).valid_encoding?

        raise Natsuzora::TypeError, 'String is not valid UTF-8'
      end

      # Validate that runtime data conforms to Natsuzora's value type system.
      #
      # Everything in the data is checked, whether or not a template reads it
      # (spec 3.2). The values are nil, true, false, Integer, Float, String, Array and
      # Hash; a Hash has String keys. Any other object (a date or time, a
      # Symbol, BigDecimal, Rational, a Proc, ...) is forbidden.
      #
      # Error message:
      # - Float NaN / Infinity     → "Invalid number: ..."
      # - Other (non-whole) Float  → "Floating point numbers are not supported: ..."
      # - Integer out of safe range → "Integer out of range: ..."
      def validate_data!(data)
        case data
        when Hash
          data.each do |k, v|
            raise Natsuzora::TypeError, "Object keys must be strings: #{k.class}" unless k.is_a?(String)

            validate_utf8!(k)
            validate_data!(v)
          end
        when Array
          data.each { |v| validate_data!(v) }
        when String
          validate_utf8!(data)
        when Integer
          return if data.between?(Value::INTEGER_MIN, Value::INTEGER_MAX)

          raise Natsuzora::TypeError, "Integer out of range: #{data}"
        when Float
          raise Natsuzora::TypeError, "Invalid number: #{data}" unless data.finite?

          raise Natsuzora::TypeError, "Floating point numbers are not supported: #{data}"
        when nil, true, false
          nil
        else
          raise Natsuzora::TypeError, "Unsupported value type: #{data.class}"
        end
      end
    end
  end
end
