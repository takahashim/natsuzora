# frozen_string_literal: true

module Natsuzora
  # Output context (spec.md 4.7): reads the output one character at a time,
  # as a simplified HTML tokenizer, and decides where an interpolation may go.
  # The states and transitions follow formal/Natsuzora/Spec/Html.lean.
  class HtmlContext
    RAW_TAGS = %w[script style textarea title xmp iframe noembed noframes noscript].freeze
    FORBIDDEN_ATTRS = %w[srcdoc to from values by].freeze
    URL_ATTRS = %w[action background cite classid codebase data dynsrc formaction href icon longdesc lowsrc manifest
                   poster src xlink:href].freeze
    DANGEROUS_SCHEMES = %w[javascript: vbscript: data:].freeze
    URL_PREFIX_MAX = 11
    HTML_WS = ["\t", "\n", "\f", "\r", ' '].freeze

    # kind: :data, :tag_open, :end_tag_open, :tag, :markup, :bogus, :comment, :raw
    # In :tag, pos is one of :name, :before_attr, :attr_name, :after_attr_name,
    # :before_value, :quoted, :unquoted, :after_value, :self_closing.
    attr_reader :kind

    def initialize
      @kind = :data
      @name = +''
      @is_end = false
      @pos = nil
      @attr = +''
      @quote = nil
      @pre = +''
      @k = 0
      @dash = false
    end

    def feed(str)
      i = 0
      len = str.length
      while i < len
        case @kind
        when :data
          j = str.index('<', i)
          return unless j

          i = j
        when :tag
          if @pos == :quoted && @pre.length >= URL_PREFIX_MAX
            j = str.index(@quote, i)
            return unless j

            i = j
          end
        end
        step(str[i])
        i += 1
      end
    end

    # Whether the escaped text of an interpolation may be output here (spec.md 4.7.2).
    def var_ok?(escaped)
      case @kind
      when :data, :bogus, :comment, :raw
        true
      when :tag
        return false unless @pos == :quoted
        return false if forbidden_attr?(@attr)
        return true unless URL_ATTRS.include?(@attr)
        return true if dangerous_url?(@pre)

        pre = @pre.dup
        escaped.each_char do |c|
          pre = url_push(pre, c)
          break if pre.length >= URL_PREFIX_MAX
        end
        !dangerous_url?(pre)
      else
        false
      end
    end

    private

    def step(char)
      case @kind
      when :data then data_step(char)
      when :tag_open then tag_open_step(char)
      when :end_tag_open then end_tag_open_step(char)
      when :markup then markup_step(char)
      when :bogus then @kind = :data if char == '>'
      when :comment then comment_step(char)
      when :raw then raw_step(char)
      when :tag then tag_step(char)
      end
    end

    def data_step(char)
      @kind = :tag_open if char == '<'
    end

    def tag_open_step(char)
      if alpha?(char)
        enter_tag(lower(char), false)
      elsif char == '/'
        @kind = :end_tag_open
      elsif char == '!'
        @kind = :markup
        @dash = false
      elsif char == '?'
        @kind = :bogus
      elsif char != '<'
        @kind = :data
      end
    end

    def end_tag_open_step(char)
      if alpha?(char)
        enter_tag(lower(char), true)
      else
        @kind = char == '>' ? :data : :bogus
      end
    end

    def markup_step(char)
      if char == '-'
        if @dash
          @kind = :comment
          @k = 0
        else
          @dash = true
        end
      else
        @kind = char == '>' ? :data : :bogus
      end
    end

    # 0: just after `<!--`, 1: after `<!---`, 2: body, 3: after `-` in the body,
    # 4: after `--`, 5: after `--!`.
    def comment_step(char)
      @k = case @k
           when 0 then return comment_start(char, 1)
           when 1 then return comment_start(char, 4)
           when 3 then char == '-' ? 4 : 2
           when 4 then return comment_end(char)
           when 5 then return comment_bang(char)
           else char == '-' ? 3 : 2
           end
    end

    def comment_start(char, on_dash)
      if char == '-'
        @k = on_dash
      elsif char == '>'
        @kind = :data
      else
        @k = 2
      end
    end

    def comment_end(char)
      case char
      when '>' then @kind = :data
      when '!' then @k = 5
      when '-' then @k = 4
      else @k = 2
      end
    end

    def comment_bang(char)
      case char
      when '-' then @k = 3
      when '>' then @kind = :data
      else @k = 2
      end
    end

    def raw_step(char)
      pat_len = @name.length + 2
      if @k < pat_len
        expected = if @k.zero? then '<'
                   elsif @k == 1 then '/'
                   else @name[@k - 2]
                   end
        if lower(char) == expected
          @k += 1
        else
          raw_restart(char)
        end
      elsif HTML_WS.include?(char)
        enter_end_tag(:before_attr)
      elsif char == '/'
        enter_end_tag(:self_closing)
      elsif char == '>'
        @kind = :data
      else
        raw_restart(char)
      end
    end

    def raw_restart(char)
      @k = char == '<' ? 1 : 0
    end

    def enter_end_tag(pos)
      @kind = :tag
      @is_end = true
      @pos = pos
    end

    def enter_tag(first, is_end)
      @kind = :tag
      @name = +first
      @is_end = is_end
      @pos = :name
    end

    def close_tag
      if !@is_end && RAW_TAGS.include?(@name)
        @kind = :raw
        @k = 0
      else
        @kind = :data
      end
    end

    def tag_step(char)
      case @pos
      when :name then name_step(char)
      when :before_attr, :after_value, :self_closing then before_attr_step(char)
      when :attr_name then attr_name_step(char)
      when :after_attr_name then after_attr_name_step(char)
      when :before_value then before_value_step(char)
      when :quoted then quoted_step(char)
      when :unquoted then unquoted_step(char)
      end
    end

    def name_step(char)
      if HTML_WS.include?(char)
        @pos = :before_attr
      elsif char == '/'
        @pos = :self_closing
      elsif char == '>'
        close_tag
      else
        @name << lower(char)
      end
    end

    def before_attr_step(char)
      if HTML_WS.include?(char)
        @pos = :before_attr
      elsif char == '/'
        @pos = :self_closing
      elsif char == '>'
        close_tag
      else
        start_attr(char)
      end
    end

    def start_attr(char)
      @pos = :attr_name
      @attr = +lower(char)
    end

    def attr_name_step(char)
      if HTML_WS.include?(char)
        @pos = :after_attr_name
      elsif char == '/'
        @pos = :self_closing
      elsif char == '>'
        close_tag
      elsif char == '='
        @pos = :before_value
      else
        @attr << lower(char)
      end
    end

    def after_attr_name_step(char)
      if HTML_WS.include?(char)
        nil
      elsif char == '/'
        @pos = :self_closing
      elsif char == '>'
        close_tag
      elsif char == '='
        @pos = :before_value
      else
        start_attr(char)
      end
    end

    def before_value_step(char)
      if HTML_WS.include?(char)
        nil
      elsif ['"', "'"].include?(char)
        @pos = :quoted
        @quote = char
        @pre = +''
      elsif char == '>'
        close_tag
      else
        @pos = :unquoted
      end
    end

    def quoted_step(char)
      if char == @quote
        @pos = :after_value
      else
        @pre = url_push(@pre, char)
      end
    end

    def unquoted_step(char)
      if HTML_WS.include?(char)
        @pos = :before_attr
      elsif char == '>'
        close_tag
      end
    end

    # The value's prefix read as a URL: tab, LF and CR are dropped, leading
    # C0 controls and spaces are dropped, ASCII letters are lowercased, and at
    # most URL_PREFIX_MAX characters are kept.
    def url_push(pre, char)
      return pre if ["\t", "\n", "\r"].include?(char)
      return pre if pre.empty? && char.ord <= 0x20
      return pre if pre.length >= URL_PREFIX_MAX

      pre + lower(char)
    end

    def forbidden_attr?(name)
      name.start_with?('on') || FORBIDDEN_ATTRS.include?(name)
    end

    def dangerous_url?(pre)
      DANGEROUS_SCHEMES.any? { |s| pre.start_with?(s) }
    end

    def alpha?(char)
      char.match?(/\A[A-Za-z]\z/)
    end

    def lower(char)
      char.match?(/\A[A-Z]\z/) ? char.downcase : char
    end
  end
end
