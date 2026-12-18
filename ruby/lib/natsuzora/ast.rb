# frozen_string_literal: true

module Natsuzora
  module AST
    # A node's position is that of the token it starts with (+at+), found only when an error
    # asks for it, or a line and column given outright.
    class Node
      def initialize(line: nil, column: nil, at: nil)
        @line = line
        @column = column
        @at = at
      end

      def line = @line || @at&.line
      def column = @column || @at&.column
    end

    class Template < Node
      attr_reader :nodes

      def initialize(nodes, **)
        super(**)
        @nodes = nodes
      end
    end

    class Text < Node
      attr_reader :content

      def initialize(content, **)
        super(**)
        @content = content
      end
    end

    class Variable < Node
      attr_reader :path, :modifier
      # The render-time check of the value, set by OutputContext (spec.md 4.7):
      # nil, :css, or [:url, prefix] (prefix is nil after another interpolation).
      attr_accessor :check
      # [element, attribute] of the value, when it has a check (for messages).
      attr_accessor :place

      # modifier: nil (default), :nullable (?), :required (!)
      def initialize(path, modifier: nil, **)
        super(**)
        @path = path
        @modifier = modifier
      end
    end

    class IfBlock < Node
      attr_reader :condition, :then_nodes, :else_nodes

      def initialize(condition:, then_nodes:, else_nodes: nil, **)
        super(**)
        @condition = condition
        @then_nodes = then_nodes
        @else_nodes = else_nodes
      end
    end

    class UnlessBlock < Node
      attr_reader :condition, :body_nodes

      def initialize(condition:, body_nodes:, **)
        super(**)
        @condition = condition
        @body_nodes = body_nodes
      end
    end

    class EachBlock < Node
      attr_reader :collection, :item_name, :body_nodes

      def initialize(collection:, item_name:, body_nodes:, **)
        super(**)
        @collection = collection
        @item_name = item_name
        @body_nodes = body_nodes
      end
    end

    class UnsecureOutput < Node
      attr_reader :path

      def initialize(path:, **)
        super(**)
        @path = path
      end
    end

    class Include < Node
      attr_reader :name, :args

      def initialize(name:, args:, **)
        super(**)
        @name = name
        @args = args
      end
    end
  end
end
