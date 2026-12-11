# frozen_string_literal: true

module Natsuzora
  # The line and column of a byte offset in a template's source (spec section 6.1): lines
  # are separated by LF, and a column counts characters from the start of its line.
  #
  # Tokens keep only their byte offset; the line and column are found when an error asks
  # for them, so this counts from the start of the source each time.
  class SourceMap
    # @param source [String] the source, valid UTF-8
    def initialize(source)
      @source = source
    end

    # @return [Array(Integer, Integer)] line and column, both from 1
    def line_col(offset)
      head = @source.byteslice(0, offset)
      newline = head.rindex("\n")
      [head.count("\n") + 1, newline ? head.length - newline : head.length + 1]
    end
  end
end
