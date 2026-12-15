# frozen_string_literal: true

module Natsuzora
  # The reasons of context errors (spec.md 4.7), for messages. Not part of the
  # rules: a wrong message cannot let a value through. It prints at most the
  # scheme (16 characters) or one rejected character of the data.
  module ContextReason
    EACH = 'the body of this `each` must end in the same place in the HTML where it starts, so that it can repeat; ' \
           'close every tag and attribute value that the body opens'
    BRANCHES = 'the branches of this block end in different places in the HTML (for example one inside an attribute ' \
               'value and one outside it); close every tag and attribute value that a branch opens'

    module_function

    # The reason for an interpolation in a script attribute, +what+ being the start of the message.
    def js_hint(what, attr)
      if attr.start_with?('data-')
        "#{what} (its name makes it a script attribute; if it holds only data, allow it with the policy)"
      else
        "#{what} (its value runs as script or names a script; put the data in a data- attribute and read it from the script)"
      end
    end

    # Where a state is, in words that follow "is not allowed" (for messages).
    def place(state)
      case state[0]
      when :data then 'in text'
      when :tag_open then 'right after `<` (it cannot make a tag name)'
      when :end_tag_open then 'right after `</` (it cannot make a tag name)'
      when :markup then 'in a `<!` declaration'
      when :bogus then 'in a bogus comment'
      when :comment then 'inside an HTML comment (a value could end it)'
      when :plaintext then 'inside <plaintext>'
      when :raw then raw_place(state)
      when :tag then tag_place(state)
      end
    end

    def raw_place(state)
      if state[2].positive?
        "in the middle of the end tag </#{state[1]}>"
      else
        "inside <#{state[1]}> (its content is script or style; put the data in a data- attribute instead)"
      end
    end

    def tag_place(state)
      elem = state[1]
      pos = state[3]
      case pos[0]
      when :name then "inside the name of <#{elem}>"
      when :quoted then "in the \"#{pos[1]}\" attribute of <#{elem}>"
      when :unquoted then "in an unquoted attribute value of <#{elem}> (quote the value)"
      else "inside the tag <#{elem}> but outside a quoted attribute value (write name=\"{[ x ]}\")"
      end
    end

    # Why the value of an interpolation fails its check (spec.md 4.7.4, 4.7.5).
    # +where+ is [element, attribute]. Prints at most the scheme (16
    # characters) or one rejected character of the value.
    def value_reason(check, where, str)
      elem, attr = where
      base = "the value is not allowed in the \"#{attr}\" attribute of <#{elem}>"
      return "#{base}#{css_detail(str)}" if check == :css

      base = "the value is not allowed at the start of the \"#{attr}\" attribute of <#{elem}>"
      scheme = check[1] && scheme_of(check[1], str)
      if scheme
        "#{base}: it has the scheme \"#{scheme}\" (allowed: http, https, mailto, tel, or a relative URL)"
      else
        "#{base}: it has a scheme, and an interpolation comes before it in the value, so the scheme cannot be checked"
      end
    end

    def css_detail(str)
      bad = str[/[^A-Za-z0-9 #%.,_-]/]
      return '' unless bad

      " (it contains #{bad.inspect}; allowed: ASCII letters and digits, space and # % . , - _)"
    end

    def scheme_of(prefix, str)
      v = OutputContext.lower(str.delete("\t\n\r"))
      t = prefix.empty? ? v.sub(/\A[\x00-\x20]+/, '') : prefix + v
      i = t.index(%r{[:/\\?#]})
      return nil unless i && t[i] == ':' && i.positive? && i <= 16

      word = t[0, i]
      word.match?(/\A[a-z0-9+.-]+\z/) ? word : nil
    end
  end
end
