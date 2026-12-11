# frozen_string_literal: true

module Natsuzora
  class Token
    attr_reader :type, :value, :offset

    RESERVED_WORDS = %w[if unless else each as in of unsecure true false null include].freeze

    # A token has its byte +offset+ in the source, and the +source_map+ that turns it into
    # a line and column (SourceMap#line_col) when asked.
    def initialize(type, value, offset = nil, source_map = nil)
      @type = type
      @value = value
      @offset = offset
      @source_map = source_map
    end

    def line
      locate unless @line
      @line
    end

    def column
      locate unless @column
      @column
    end

    # The same position with another value.
    def with_value(value)
      Token.new(@type, value, @offset, @source_map)
    end

    def inspect
      "#<Token #{type}:#{value.inspect} at #{line}:#{column}>"
    end

    private

    def locate
      @line, @column = @source_map.line_col(@offset) if @source_map
    end
  end
end
