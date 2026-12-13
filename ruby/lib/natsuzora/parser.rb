# frozen_string_literal: true

module Natsuzora
  class Parser
    # A block that is open: its header is read, its body is being read. The open
    # blocks are kept on a stack of the parser's own, not on the Ruby stack, so
    # that how deep a template is nested does not matter (a few thousand levels
    # were a SystemStackError).
    # `subject` is the path the block is about: the condition of an `if` or an
    # `unless`, the collection of an `each`.
    Open = Struct.new(:keyword, :token, :subject, :item_name, :outer, :then_nodes, :in_else)

    def initialize(tokens)
      @tokens = tokens
      @pos = 0
    end

    def parse
      nodes = parse_nodes
      AST::Template.new(nodes, line: 1, column: 1)
    end

    private

    def parse_nodes
      stack = []
      nodes = []
      nodes = step(stack, nodes) until stack.empty? && current_type == :EOF
      nodes
    end

    # Reads what is next, in the list `nodes` of the innermost open block (or
    # of the template, if no block is open); gives the list to go on with.
    def step(stack, nodes)
      open = stack.last
      return read_node(stack, nodes) unless open

      if open.keyword == :KW_IF && else_open?
        return read_else(open, nodes) unless open.in_else

        # A second `{[#else]}`: `consume_block_close` does not take it.
        consume_block_close(:KW_IF)
      end
      return read_node(stack, nodes) unless block_close?(open.keyword)

      consume_block_close(open.keyword)
      stack.pop
      open.outer << close_block(open, nodes)
      open.outer
    end

    # `{[#else]}`: what has been read is the `then` part.
    def read_else(open, nodes)
      consume_else
      open.then_nodes = nodes
      open.in_else = true
      []
    end

    # One node, or the opening tag of a block, which is put on the stack.
    def read_node(stack, nodes)
      node = parse_node
      return nodes.push(node) unless node.is_a?(Open)

      node.outer = nodes
      stack.push(node)
      []
    end

    def close_block(open, nodes)
      case open.keyword
      when :KW_IF
        AST::IfBlock.new(
          condition: open.subject,
          then_nodes: open.in_else ? open.then_nodes : nodes,
          else_nodes: open.in_else ? nodes : nil,
          at: open.token
        )
      when :KW_UNLESS
        AST::UnlessBlock.new(condition: open.subject, body_nodes: nodes, at: open.token)
      else
        AST::EachBlock.new(collection: open.subject, item_name: open.item_name, body_nodes: nodes, at: open.token)
      end
    end

    # One node; or, for the opening tag of a block, the `Open` block (its body
    # is read by `parse_nodes`).
    def parse_node
      case current_type
      when :TEXT
        parse_text
      when :HASH, :SLASH, :BANG_UNSECURE, :BANG_INCLUDE, :IDENT, :KW_IF, :KW_UNLESS, :KW_ELSE, :KW_EACH, :KW_AS,
           :WHITESPACE, :QUESTION, :EXCLAMATION, :DOT, :EQUAL, :COMMA
        parse_tag_content
      else
        unexpected_token!
      end
    end

    def parse_text
      token = consume(:TEXT)
      AST::Text.new(token.value, at: token)
    end

    def parse_tag_content
      first_token = current_token

      check_no_whitespace_before_special(first_token) if current_type == :WHITESPACE

      skip_whitespace

      case current_type
      when :HASH
        parse_block_open
      when :SLASH
        unexpected_token!('Unexpected block close')
      when :BANG_UNSECURE
        parse_unsecure_output
      when :BANG_INCLUDE
        parse_include
      else
        parse_variable_node
      end
    end

    def check_no_whitespace_before_special(ws_token)
      saved_pos = @pos
      skip_whitespace
      if %i[HASH SLASH BANG_UNSECURE BANG_INCLUDE].include?(current_type)
        raise ParseError.new(
          "Whitespace not allowed before '#{current_token.value}' after tag open",
          line: ws_token.line,
          column: ws_token.column
        )
      end
      @pos = saved_pos
    end

    def parse_block_open
      consume(:HASH)
      skip_whitespace

      case current_type
      when :KW_IF
        parse_if_header
      when :KW_UNLESS
        parse_unless_header
      when :KW_EACH
        parse_each_header
      when :KW_ELSE
        unexpected_token!("Unexpected 'else' without 'if'")
      else
        unexpected_token!
      end
    end

    def parse_if_header
      token = consume(:KW_IF)

      consume_required_whitespace
      condition = parse_path
      skip_whitespace
      consume(:CLOSE)

      Open.new(:KW_IF, token, condition)
    end

    def parse_unless_header
      token = consume(:KW_UNLESS)

      consume_required_whitespace
      condition = parse_path
      skip_whitespace
      consume(:CLOSE)

      Open.new(:KW_UNLESS, token, condition)
    end

    def else_open?
      return false unless current_type == :HASH

      saved_pos = @pos
      advance_token # hash
      skip_whitespace
      result = current_type == :KW_ELSE
      @pos = saved_pos
      result
    end

    def consume_else
      consume(:HASH)
      skip_whitespace
      consume(:KW_ELSE)
      skip_whitespace
      consume(:CLOSE)
    end

    def parse_each_header
      token = consume(:KW_EACH)

      consume_required_whitespace
      collection = parse_path
      consume_required_whitespace
      consume(:KW_AS)
      consume_required_whitespace
      item_name = parse_identifier_with_validation

      skip_whitespace
      consume(:CLOSE)

      Open.new(:KW_EACH, token, collection, item_name)
    end

    def parse_unsecure_output
      token = consume(:BANG_UNSECURE)

      consume_required_whitespace
      path = parse_path
      skip_whitespace
      consume(:CLOSE)

      AST::UnsecureOutput.new(path: path, at: token)
    end

    def parse_include
      token = consume(:BANG_INCLUDE)

      consume_required_whitespace
      name = parse_include_name
      args = parse_include_args
      skip_whitespace
      consume(:CLOSE)

      AST::Include.new(name: name, args: args, at: token)
    end

    def parse_include_name
      first_token = current_token
      unless current_type == :SLASH
        raise ParseError.new("Include name must start with '/'", line: first_token.line, column: first_token.column)
      end

      segments = [parse_include_segment]
      segments << parse_include_segment while current_type == :SLASH

      path = segments.join
      Validator.validate_include_name_syntax!(path, first_token)
      path
    end

    def parse_include_segment
      consume(:SLASH)

      token = current_token
      if current_type == :INVALID
        raise ParseError.new("Invalid character in include path: '#{token.value}'",
                             line: token.line, column: token.column)
      end
      # A segment is a NAME_SEGMENT: an identifier that may be a reserved word (bnf.md).
      unless current_type == :IDENT || keyword_token?(token)
        raise ParseError.new('Expected identifier after /', line: token.line, column: token.column)
      end

      ident_token = token
      advance_token
      if ident_token.value.start_with?('_')
        raise ParseError.new("Include segment cannot start with underscore: #{ident_token.value}",
                             line: ident_token.line, column: ident_token.column)
      end

      "/#{ident_token.value}"
    end

    def parse_include_args
      args = {}

      while current_type == :WHITESPACE
        skip_whitespace
        break unless current_type == :IDENT

        key, value, key_token = parse_include_arg
        if args.key?(key)
          raise ParseError.new("Duplicate include argument: #{key}", line: key_token.line, column: key_token.column)
        end

        args[key] = value
      end

      args
    end

    def parse_include_arg
      key_token = consume(:IDENT)
      Validator.validate_identifier!(key_token.value, key_token)

      skip_whitespace
      consume(:EQUAL)
      skip_whitespace
      value = parse_path

      [key_token.value, value, key_token]
    end

    def parse_variable_node
      path = parse_path(allow_modifier: true)
      skip_whitespace
      consume(:CLOSE)
      path
    end

    def parse_path(allow_modifier: false)
      first_token = current_token
      segments = [parse_identifier_with_validation]

      while current_type == :DOT
        consume(:DOT)
        segments << parse_identifier_with_validation
      end

      modifier = nil
      modifier = parse_modifier if allow_modifier

      AST::Variable.new(segments, modifier: modifier, at: first_token)
    end

    def parse_modifier
      case current_type
      when :QUESTION
        advance_token
        :nullable
      when :EXCLAMATION
        advance_token
        :required
      end
    end

    def parse_identifier_with_validation
      token = current_token

      if keyword_token?(token)
        advance_token
        raise ReservedWordError.new("'#{token.value}' is a reserved word", line: token.line, column: token.column)
      end

      token = consume(:IDENT)

      if Token::RESERVED_WORDS.include?(token.value)
        raise ReservedWordError.new("'#{token.value}' is a reserved word", line: token.line, column: token.column)
      end

      Validator.validate_identifier!(token.value, token)
      token.value
    end

    def keyword_token?(token)
      return false if token.nil?

      %i[KW_IF KW_UNLESS KW_ELSE KW_EACH KW_AS].include?(token.type)
    end

    def block_close?(keyword = nil)
      return false unless current_type == :SLASH

      return true unless keyword

      saved_pos = @pos
      advance_token # slash
      skip_whitespace
      result = current_type == keyword
      @pos = saved_pos
      result
    end

    def consume_block_close(keyword)
      consume(:SLASH)
      skip_whitespace
      consume(keyword)
      skip_whitespace
      consume(:CLOSE)
    end

    def current_token
      @tokens[@pos]
    end

    def current_type
      current_token&.type
    end

    def advance_token
      @pos += 1
    end

    def consume(type)
      token = current_token
      unexpected_token!("Expected #{type}") if token.nil? || token.type != type
      advance_token
      token
    end

    def consume_required_whitespace
      unexpected_token!('Expected whitespace') unless current_type == :WHITESPACE
      skip_whitespace
    end

    def skip_whitespace
      advance_token while current_type == :WHITESPACE
    end

    def unexpected_token!(message = nil)
      token = current_token
      msg = message || 'Unexpected token'
      msg = "#{msg}: #{token.type}" if token
      raise ParseError.new(msg, line: token&.line, column: token&.column)
    end
  end
end
