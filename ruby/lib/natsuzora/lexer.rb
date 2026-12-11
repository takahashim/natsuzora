# frozen_string_literal: true

require_relative 'lexer/compiled_lexer'
require_relative 'lexer/token_processor'
require_relative 'token'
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

      # Columns count characters (spec section 6.1).
      stream = CompiledLexer.instance.stream(@source, column: :char)
      mapped_tokens = map_tokens_from_stream(stream)
      processed_tokens = TokenProcessor.new(mapped_tokens).process
      line, column = stream.line_col_at(@source.bytesize)
      processed_tokens << Token.new(:EOF, nil, line: line, column: column)
      processed_tokens
    end

    private

    def map_tokens_from_stream(stream)
      result = []

      until stream.eof?
        name = stream.token_name
        text = stream.text

        case name
        when :TEXT
          text_value = process_text_value(text)
          unless text_value.empty?
            line, col = stream.line_col
            result << Token.new(:TEXT, text_value, line: line, column: col)
          end

        when :INVALID
          line, col = stream.line_col
          raise LexerError.new("Unexpected character: '#{first_char(stream)}'", line: line, column: col)

        when :COMMENT_BODY
          result.concat(comment_tokens(stream, text))

        when :COMMENT_UNCLOSED
          # No `]}` before EOF: emit PERCENT only; the TokenProcessor
          # reports the unclosed comment at this location.
          line, col = stream.line_col
          result << Token.new(:PERCENT, '%', line: line, column: col)

        else
          line, col = stream.line_col
          result << Token.new(name, text, line: line, column: col)
        end

        stream.advance
      end

      result
    end

    def process_text_value(text)
      text.gsub(ESCAPE_SEQUENCE, ESCAPED_VALUE)
    end

    # Expands a raw comment-body match ("%...]}") into the token stream
    # the TokenProcessor expects: PERCENT [DASH] CLOSE. A `-` immediately
    # before `]}` is the right-trim flag, never content (spec 4.5.4).
    def comment_tokens(stream, text)
      tokens = [token_at(stream, :PERCENT, '%', stream.start)]
      close = stream.start + stream.len - 2
      tokens << token_at(stream, :DASH, '-', close - 1) if text.end_with?('-]}')
      tokens << token_at(stream, :CLOSE, ']}', close)
      tokens
    end

    # The whole character an INVALID token (one byte) starts.
    def first_char(stream)
      stream.input.byteslice(stream.start, 4).force_encoding(Encoding::UTF_8).scrub[0]
    end

    def token_at(stream, type, value, byte_offset)
      line, column = stream.line_col_at(byte_offset)
      Token.new(type, value, line: line, column: column)
    end

    # Reinterpret the bytes as UTF-8, whatever encoding the string carries.
    def utf8_source(source)
      utf8 = source.b.force_encoding(Encoding::UTF_8)
      raise LexerError.new('Invalid UTF-8', line: 1, column: 1) unless utf8.valid_encoding?

      utf8
    end
  end
end
