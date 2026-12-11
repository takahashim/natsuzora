# frozen_string_literal: true

require_relative 'lexer/compiled_lexer'
require_relative 'lexer/token_processor'
require_relative 'token'
require_relative 'source_map'
require_relative 'errors'

module Natsuzora
  # Lexer for Natsuzora template language using LexerKit
  #
  # Responsibilities:
  # - Escape sequence processing ({[{]} -> {[)
  # - Whitespace control via TokenProcessor ({[- and -]})
  # - Error handling for invalid characters
  # - EOF token addition
  class Lexer
    ESCAPE_SEQUENCE = '{[{]}'
    ESCAPED_VALUE = '{['

    # The text of every token kind whose text never varies: such a token takes this
    # String instead of a slice of the source.
    FIXED_TEXT = {
      DASH: '-', CLOSE: ']}', HASH: '#', SLASH: '/',
      BANG_UNSECURE: '!unsecure', BANG_INCLUDE: '!include', EXCLAMATION: '!',
      KW_IF: 'if', KW_UNLESS: 'unless', KW_ELSE: 'else', KW_EACH: 'each', KW_AS: 'as',
      DOT: '.', COMMA: ',', EQUAL: '=', QUESTION: '?'
    }.freeze

    def initialize(source)
      @source = source
    end

    def tokenize
      # The source is bytes that must be valid UTF-8 (spec section 2.0). The
      # check comes before any lexing and covers the whole source.
      @source = utf8_source(@source)

      # `{[` with nothing after it leaves no token behind: the tag is
      # unclosed (spec section 6). Every `{[` that ends the source opens
      # a tag, since a closed tag ends with `]}`.
      raise LexerError.new('Unclosed tag', line: 1, column: 1) if @source.end_with?('{[')

      # Tokens keep their byte offset; the line and column (spec section 6.1) are found
      # only when an error asks for them.
      @source_map = SourceMap.new(@source)
      mapped_tokens = map_tokens(CompiledLexer.instance.lowlevel_all(@source))
      processed_tokens = TokenProcessor.new(mapped_tokens).process
      processed_tokens << Token.new(:EOF, nil, @source.bytesize, @source_map)
      processed_tokens
    end

    private

    # +flat+ is lexer_kit's `[token_id, start, length, ...]`.
    def map_tokens(flat)
      names = CompiledLexer.instance.token_names
      map = @source_map
      result = []
      i = 0
      n = flat.size
      while i < n
        name = names[flat[i]]
        start = flat[i + 1]

        if (fixed = FIXED_TEXT[name])
          result << Token.new(name, fixed, start, map)
        else
          text = @source.byteslice(start, flat[i + 2])
          case name
          when :TEXT
            text = text.gsub(ESCAPE_SEQUENCE, ESCAPED_VALUE) if text.include?(ESCAPE_SEQUENCE)
            result << Token.new(:TEXT, text, start, map) unless text.empty?
          when :INVALID
            line, column = map.line_col(start)
            raise LexerError.new("Unexpected character: '#{first_char(start)}'", line: line, column: column)
          when :COMMENT_BODY
            comment_tokens(result, text, start)
          when :COMMENT_UNCLOSED
            # No `]}` before EOF: emit PERCENT only; the TokenProcessor
            # reports the unclosed comment at this location.
            result << Token.new(:PERCENT, '%', start, map)
          else
            result << Token.new(name, text, start, map)
          end
        end
        i += 3
      end

      result
    end

    # Expands a raw comment-body match ("%...]}") into the token stream
    # the TokenProcessor expects: PERCENT [DASH] CLOSE. A `-` immediately
    # before `]}` is the right-trim flag, never content (spec 4.5.4).
    def comment_tokens(result, text, start)
      close = start + text.bytesize - 2
      result << Token.new(:PERCENT, '%', start, @source_map)
      result << Token.new(:DASH, '-', close - 1, @source_map) if text.end_with?('-]}')
      result << Token.new(:CLOSE, ']}', close, @source_map)
    end

    # The whole character an INVALID token (one byte) starts.
    def first_char(start)
      @source.byteslice(start, 4).scrub[0]
    end

    # Reinterpret the bytes as UTF-8, whatever encoding the string carries.
    def utf8_source(source)
      utf8 = source.b.force_encoding(Encoding::UTF_8)
      raise LexerError.new('Invalid UTF-8', line: 1, column: 1) unless utf8.valid_encoding?

      utf8
    end
  end
end
