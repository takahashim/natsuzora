# frozen_string_literal: true

module Natsuzora
  # Output contexts (spec.md 4.7). Before evaluation, the template text is
  # read as HTML (a simplified tokenizer) to decide the context of each
  # interpolation. Interpolations cannot change the context, so the context
  # depends on the template text only. Each Variable node is annotated with
  # the check its value needs at render time (a URL at the head of a value,
  # or a CSS value), so rendering needs no state machine.
  #
  # The states and transitions follow formal/Natsuzora/Spec/Html.lean.
  # A state is a frozen Array:
  #   [:data] [:tag_open] [:end_tag_open] [:markup, dash] [:bogus]
  #   [:comment, k] [:raw, name, k] [:plaintext] [:tag, name, is_end, pos]
  # and pos is one of
  #   [:name] [:between] [:attr_name, n] [:after_attr_name, n]
  #   [:before_value, n] [:quoted, n, quote, kind, url_pos] [:unquoted]
  # with url_pos one of [:head, prefix] [:after_data] [:done].
  module OutputContext
    DATA = [:data].freeze
    BETWEEN = [:between].freeze
    NAME = [:name].freeze
    UNQUOTED = [:unquoted].freeze
    AFTER_DATA = [:after_data].freeze
    DONE = [:done].freeze
    HEAD = [:head, ''].freeze
    # Not `noscript`: its contents are ordinary HTML where scripting is off, which
    # is also how DOMParser reads them (spec.md 4.7.7, design notes).
    RAW_TAGS = %w[script style textarea title xmp iframe noembed noframes].freeze
    HTML_WS = "\t\n\f\r "
    URL_TERMS = '/\\?#'
    # Kinds of attributes whose value place is followed (spec.md 4.7.4).
    TRACKED_KINDS = %i[url].freeze
    # The characters data may have in a style value (spec.md 4.7.5).
    CSS_VALUE = /\A[A-Za-z0-9 #%.,\-_]*\z/
    SCHEMES = %w[http https mailto tel].freeze
    # The fixed classification of attributes (spec.md 4.7.7).
    JS_ATTRS = %w[srcdoc to from values by].freeze
    JS_ELEMENT_ATTRS = [%w[script src], %w[script href], %w[base href]].freeze
    URL_ATTRS = %w[action background cite classid codebase data dynsrc formaction href icon longdesc lowsrc
                   manifest poster src].freeze
    URL_PARTS = %w[src uri url].freeze

    module_function

    def lower(str)
      str.tr('A-Z', 'a-z')
    end

    # Checks a template (or a partial, which must also end in text) and
    # annotates its Variable nodes. Raises ContextError.
    def analyze!(nodes, policy, partial: false)
      final = Analyzer.new(policy).nodes(DATA, nodes)
      return unless partial && final != DATA

      raise ContextError, 'a partial must start and end in text, with every interpolation allowed where it stands (spec.md 4.7.6)'
    end

    # The render-time check of an interpolated value (spec.md 4.7.4, 4.7.5),
    # on the stringified value before escaping. +check+ is the annotation.
    def value_ok?(check, str)
      return true if check.nil?
      return css_ok?(str) if check == :css

      url_ok?(check[1], str)
    end

    def url_ok?(prefix, str)
      v = lower(str.delete("\t\n\r"))
      t = if prefix.nil? then v
          elsif prefix.empty? then v.sub(/\A[\x00-\x20]+/, '')
          else prefix + v
          end
      i = t.index(%r{[:/\\?#]})
      return true if i.nil? || t[i] != ':'
      return false if prefix.nil?

      SCHEMES.include?(t[0, i])
    end

    def css_ok?(str)
      str.match?(CSS_VALUE)
    end

    COMMENT = Array.new(6) { |stage| [:comment, stage].freeze }.freeze

    # The static analysis (spec.md 4.7.1 - 4.7.3, 4.7.6).
    class Analyzer
      def initialize(policy)
        @policy = policy
      end

      # Reads a list of nodes from +state+ and returns the state after it.
      # Blocks are kept on an explicit stack (frames), not on the Ruby stack,
      # so the depth of a template is not limited by the Ruby stack. A frame
      # is [:list, nodes, index] or a block frame below the list of its body:
      # [:if, node, start, then_end], [:unless, node, start],
      # [:each, node, start, s1] (s1 is nil in the first pass).
      def nodes(state, list)
        stack = [[:list, list, 0]]
        until stack.empty?
          frame = stack.last
          if frame[0] == :list
            if frame[2] < frame[1].size
              node = frame[1][frame[2]]
              frame[2] += 1
              state = enter(state, node, stack)
            else
              stack.pop
              state = leave(state, stack) unless stack.empty?
            end
          end
        end
        state
      end

      private

      # Starts a node. A block pushes its frame and the list of its first body.
      def enter(state, node, stack)
        case node
        when AST::Text then feed(state, node.content, node)
        when AST::Variable then variable(state, node)
        when AST::UnsecureOutput, AST::Include then text_only(state, node)
        when AST::IfBlock then push(stack, [:if, node, state, nil], node.then_nodes, state)
        when AST::UnlessBlock then push(stack, [:unless, node, state], node.body_nodes, state)
        when AST::EachBlock then push(stack, [:each, node, state, nil], node.body_nodes, state)
        else raise RenderError, "Unknown node type: #{node.class}"
        end
      end

      def push(stack, frame, body, state)
        stack.push(frame, [:list, body, 0])
        state
      end

      # A body ended in +state+: continues or finishes the block below it
      # (spec.md 4.7.1, 4.7.3).
      def leave(state, stack)
        frame = stack.last
        node = frame[1]
        case frame[0]
        when :if
          if frame[3].nil? && node.else_nodes
            frame[3] = state
            stack.push([:list, node.else_nodes, 0])
            return frame[2]
          end
          stack.pop
          frame[3].nil? ? join(state, frame[2], node) : join(frame[3], state, node)
        when :unless
          stack.pop
          join(state, frame[2], node)
        when :each then leave_each(state, stack, frame, node)
        end
      end

      # The body is read from the start state, and again from S1 (the join
      # of the two), which must not change. When S1 is the start state, the
      # second reading is the same as the first and is skipped.
      def leave_each(state, stack, frame, node)
        if frame[3].nil?
          s1 = join(frame[2], state, node)
          unless s1 == frame[2]
            frame[3] = s1
            stack.push([:list, node.body_nodes, 0])
            return s1
          end
          stack.pop
          return s1
        end
        stack.pop
        s1 = frame[3]
        fail_at(node, ContextReason::EACH) unless join(s1, state, node) == s1
        s1
      end

      def variable(state, node)
        fail_at(node, var_reason(state)) unless var_pos?(state) && !js_blocked?(state)
        fail_at(node, var_reason(state, forbidden_by_policy: true)) if extra_forbidden?(state)
        node.check = check_of(state)
        node.place = [state[1], state[3][1]].freeze if node.check
        url_value?(state) && state[3][4][0] == :head ? url_after_data(state) : state
      end

      def text_only(state, node)
        unless state == DATA
          what = node.is_a?(AST::Include) ? '`include`' : '`unsecure`'
          fail_at(node, "#{what} is only allowed in text, not #{ContextReason.place(state)}")
        end
        DATA
      end

      def var_reason(state, forbidden_by_policy: false)
        if state[0] == :tag && state[3][0] == :quoted
          what = "an interpolation is not allowed in the \"#{state[3][1]}\" attribute of <#{state[1]}>"
          return "#{what} (forbidden by the policy)" if forbidden_by_policy

          ContextReason.js_hint(what, state[3][1])
        else
          "an interpolation is not allowed #{ContextReason.place(state)}"
        end
      end

      def var_pos?(state)
        case state[0]
        when :data, :bogus, :plaintext then true
        when :raw then state[2].zero? && !%w[script style].include?(state[1])
        when :tag then state[3][0] == :quoted
        else false
        end
      end

      # In the value of a script attribute (spec.md 4.7.7). A `data-`
      # attribute the policy allows is not one (attr_kind).
      def js_blocked?(state)
        state[0] == :tag && state[3][0] == :quoted && state[3][3] == :js
      end

      # An attribute the user forbids (spec.md 4.7.7). It does not change the
      # classification of the attribute.
      def extra_forbidden?(state)
        return false unless state[0] == :tag && state[3][0] == :quoted

        names = [state[3][1], compare_name(state[3][1])]
        names.any? do |n|
          @policy.forbidden_attrs.include?(n) || @policy.forbidden_prefixes.any? { |a| n.start_with?(a) }
        end
      end

      def check_of(state)
        return nil unless state[0] == :tag && state[3][0] == :quoted

        case state[3][3]
        when :css then :css
        when :url
          u = state[3][4]
          case u[0]
          when :head then [:url, u[1]].freeze
          when :after_data then [:url, nil].freeze
          end
        end
      end

      # Two states join if they are equal, or are in the same URL value at
      # different places (then the join is after data, spec.md 4.7.3).
      def join(left, right, node)
        return left if left == right
        return url_after_data(left) if same_url_value?(left, right)

        if node.is_a?(AST::EachBlock)
          fail_at(node, ContextReason::EACH)
        end
        fail_at(node, ContextReason::BRANCHES)
      end

      # A quoted value whose place is followed: a URL attribute, or a
      # forbidden URL attribute (spec.md 4.7.7).
      def url_value?(state)
        state[0] == :tag && state[3][0] == :quoted && TRACKED_KINDS.include?(state[3][3])
      end

      def same_url_value?(left, right)
        url_value?(left) && url_value?(right) && left[1..2] == right[1..2] && left[3][1..3] == right[3][1..3]
      end

      def url_after_data(state)
        pos = state[3]
        [:tag, state[1], state[2], [:quoted, pos[1], pos[2], pos[3], AFTER_DATA].freeze].freeze
      end

      # The template text after an interpolation at the start of a URL value
      # may not write a scheme (spec.md 4.7.4).
      def text_reason(state)
        attr = state[3][1]
        if state[3][4][0] == :after_data
          "after an interpolation at the start of the \"#{attr}\" attribute, the template text must not contain `:` or `&`: " \
            'the scheme of the URL could not be checked'
        else
          "the template text at the start of the \"#{attr}\" attribute must not contain `&`: " \
            'it could write a scheme as a character reference'
        end
      end

      def fail_at(node, message)
        raise ContextError.new(message, line: node.line, column: node.column)
      end

      # Reads text. Skips runs of characters that cannot change the state.
      def feed(state, str, node)
        i = 0
        len = str.length
        while i < len
          return state if state[0] == :plaintext

          stop = stop_char(state)
          if stop
            i = str.index(stop, i)
            return state unless i
          end
          following = step(state, str[i])
          fail_at(node, text_reason(state)) if following.nil?
          state = following
          i += 1
        end
        state
      end

      # The only character that can change the state, when there is one.
      def stop_char(state)
        case state[0]
        when :data then '<'
        when :bogus then '>'
        when :raw then state[2].zero? ? '<' : nil
        when :comment then state[1] == 2 ? '-' : nil
        when :tag then state[3][0] == :quoted && !TRACKED_KINDS.include?(state[3][3]) ? state[3][2] : nil
        end
      end

      def step(state, char)
        case state[0]
        when :data then char == '<' ? [:tag_open].freeze : DATA
        when :tag_open then tag_open(char)
        when :end_tag_open then end_tag_open(char)
        when :markup then markup(state[1], char)
        when :bogus then char == '>' ? DATA : state
        when :comment then comment(state[1], char)
        when :raw then raw(state[1], state[2], char)
        when :plaintext then state
        when :tag then tag_step(state[1], state[2], state[3], char)
        end
      end

      def tag_open(char)
        if alpha?(char) then tag(OutputContext.lower(char), false, NAME)
        elsif char == '/' then [:end_tag_open].freeze
        elsif char == '!' then [:markup, false].freeze
        elsif char == '?' then [:bogus].freeze
        elsif char == '<' then [:tag_open].freeze
        else DATA
        end
      end

      def end_tag_open(char)
        if alpha?(char) then tag(OutputContext.lower(char), true, NAME)
        elsif char == '>' then DATA
        else [:bogus].freeze
        end
      end

      def markup(dash, char)
        if char == '-' then dash ? COMMENT[0] : [:markup, true].freeze
        elsif char == '>' then DATA
        else [:bogus].freeze
        end
      end

      # stage: 0 just after `<!--`, 1 after `<!---`, 2 body, 3 after `-` in
      # the body, 4 after `--`, 5 after `--!`.
      def comment(stage, char)
        return DATA if char == '>' && [0, 1, 4, 5].include?(stage)

        next_stage =
          case stage
          when 0 then char == '-' ? 1 : 2
          when 1, 3 then char == '-' ? 4 : 2
          when 4 then { '!' => 5, '-' => 4 }.fetch(char, 2)
          else char == '-' ? 3 : 2
          end
        COMMENT[next_stage]
      end

      # +matched+ is how much of the end tag `</name` has been read.
      def raw(name, matched, char)
        pat = "</#{name}"
        restart = [:raw, name, char == '<' ? 1 : 0].freeze
        if matched < pat.length
          OutputContext.lower(char) == pat[matched] ? [:raw, name, matched + 1].freeze : restart
        elsif ws?(char) || char == '/' then tag(name, true, BETWEEN)
        elsif char == '>' then DATA
        else restart
        end
      end

      def tag(name, is_end, pos)
        [:tag, name, is_end, pos].freeze
      end

      def close_tag(name, is_end)
        return DATA if is_end
        return [:plaintext].freeze if name == 'plaintext'

        RAW_TAGS.include?(name) ? [:raw, name, 0].freeze : DATA
      end

      def tag_step(name, is_end, pos, char)
        case pos[0]
        when :name, :between then name_or_between(name, is_end, pos, char)
        when :attr_name, :after_attr_name then attr_name_step(name, is_end, pos, char)
        when :before_value then before_value(name, is_end, pos[1], char)
        when :quoted then quoted(name, is_end, pos, char)
        when :unquoted
          if ws?(char) then tag(name, is_end, BETWEEN)
          elsif char == '>' then close_tag(name, is_end)
          else tag(name, is_end, UNQUOTED)
          end
        end
      end

      def name_or_between(name, is_end, pos, char)
        if ws?(char) || char == '/' then tag(name, is_end, BETWEEN)
        elsif char == '>' then close_tag(name, is_end)
        elsif pos[0] == :name then tag(name + OutputContext.lower(char), is_end, NAME)
        else tag(name, is_end, [:attr_name, OutputContext.lower(char)].freeze)
        end
      end

      def attr_name_step(name, is_end, pos, char)
        n = pos[1]
        if ws?(char) then tag(name, is_end, [:after_attr_name, n].freeze)
        elsif char == '/' then tag(name, is_end, BETWEEN)
        elsif char == '>' then close_tag(name, is_end)
        elsif char == '=' then tag(name, is_end, [:before_value, n].freeze)
        elsif pos[0] == :attr_name then tag(name, is_end, [:attr_name, n + OutputContext.lower(char)].freeze)
        else tag(name, is_end, [:attr_name, OutputContext.lower(char)].freeze)
        end
      end

      def before_value(name, is_end, attr, char)
        if ws?(char) then tag(name, is_end, [:before_value, attr].freeze)
        elsif ['"', "'"].include?(char)
          tag(name, is_end, [:quoted, attr, char, attr_kind(name, attr), HEAD].freeze)
        elsif char == '>' then close_tag(name, is_end)
        else tag(name, is_end, UNQUOTED)
        end
      end

      def quoted(name, is_end, pos, char)
        return tag(name, is_end, BETWEEN) if char == pos[2]
        return tag(name, is_end, pos) unless TRACKED_KINDS.include?(pos[3])

        u = url_step(pos[4], char) or return nil
        tag(name, is_end, [:quoted, pos[1], pos[2], pos[3], u].freeze)
      end

      # The place in a URL value after a character of the template (spec.md
      # 4.7.4), or +nil+ for a context error.
      def url_step(url_pos, char)
        return url_pos if "\t\n\r".include?(char)

        case url_pos[0]
        when :head then url_head_step(url_pos[1], char)
        when :after_data
          if URL_TERMS.include?(char) then DONE
          elsif char != ':' && char != '&' then url_pos
          end
        else url_pos
        end
      end

      def url_head_step(prefix, char)
        if prefix.empty? && char.ord <= 0x20 then HEAD
        elsif URL_TERMS.include?(char) || char == ':' then DONE
        elsif char != '&' then [:head, prefix + OutputContext.lower(char)].freeze
        end
      end

      # The kind of an attribute (spec.md 4.7.7): :js, :url, :css or :plain.
      # A `data-` attribute the policy allows skips the script rule and takes
      # the remaining ones.
      def attr_kind(element, name)
        names = [name, compare_name(name)]
        return :js if js?(element, names) && !data_allowed?(name)
        return :url if url?(names)
        return :css if names.include?('style')

        :plain
      end

      def data_allowed?(name)
        name.start_with?('data-') && @policy.allowed_data.include?(name)
      end

      def js?(element, names)
        names.any? { |n| n.start_with?('on') || JS_ATTRS.include?(n) } ||
          JS_ELEMENT_ATTRS.any? { |e, a| e == element && names.include?(a) }
      end

      def url?(names)
        name, compared = names
        names.any? { |n| URL_ATTRS.include?(n) } || URL_PARTS.any? { |a| compared.include?(a) } ||
          name.start_with?('xmlns:')
      end

      def compare_name(name)
        if name.start_with?('data-') then name[5..]
        elsif name.include?(':') then name[(name.index(':') + 1)..]
        else name
        end
      end

      def alpha?(char)
        char.match?(/\A[A-Za-z]\z/)
      end

      def ws?(char)
        HTML_WS.include?(char)
      end
    end
  end
end
