# frozen_string_literal: true

module Natsuzora
  class Renderer
    MAX_RENDER_DEPTH = 1024
    MAX_OUTPUT_BYTES = 50 * 1024 * 1024 # 50 MB

    def initialize(ast, template_loader: nil)
      @ast = ast
      @template_loader = template_loader
    end

    def render(data)
      @context = Context.new(data)
      @html = HtmlContext.new
      @depth = 0
      output = render_nodes(@ast.nodes)
      raise RenderError, "output exceeded #{MAX_OUTPUT_BYTES} bytes" if output.bytesize > MAX_OUTPUT_BYTES

      output
    end

    private

    def render_nodes(nodes)
      @depth += 1
      raise RenderError, "render depth exceeded #{MAX_RENDER_DEPTH}" if @depth > MAX_RENDER_DEPTH

      begin
        nodes.map { |node| render_node(node) }.join
      ensure
        @depth -= 1
      end
    end

    def render_node(node)
      case node
      when AST::Text
        render_text(node)
      when AST::Variable
        render_variable(node)
      when AST::IfBlock
        render_if(node)
      when AST::UnlessBlock
        render_unless(node)
      when AST::EachBlock
        render_each(node)
      when AST::UnsecureOutput
        render_unsecure_output(node)
      when AST::Include
        render_include(node)
      else
        raise RenderError, "Unknown node type: #{node.class}"
      end
    end

    def render_text(node)
      @html.feed(node.content)
      node.content
    end

    def render_variable(node)
      value = @context.resolve(node)
      str = stringify_with_modifier(value, node.modifier)
      escaped = HtmlEscape.escape(str)
      raise ContextError.new('Interpolation is not allowed in this output context', line: node.line, column: node.column) unless @html.var_ok?(escaped)

      @html.feed(escaped)
      escaped
    end

    def stringify_with_modifier(value, modifier)
      case modifier
      when :nullable
        Value.stringify_nullable(value)
      when :required
        Value.stringify_required(value)
      else
        Value.stringify(value)
      end
    end

    def render_if(node)
      value = @context.resolve(node.condition)
      if Value.truthy?(value)
        render_nodes(node.then_nodes)
      elsif node.else_nodes
        render_nodes(node.else_nodes)
      else
        ''
      end
    end

    def render_unless(node)
      value = @context.resolve(node.condition)
      if Value.truthy?(value)
        ''
      else
        render_nodes(node.body_nodes)
      end
    end

    def render_each(node)
      collection = @context.resolve(node.collection)
      Value.ensure_array!(collection)

      buffer = +''
      collection.each do |item|
        bindings = { node.item_name => item }
        buffer << @context.with_scope(bindings) { render_nodes(node.body_nodes) }
        raise RenderError, "output exceeded #{MAX_OUTPUT_BYTES} bytes" if buffer.bytesize > MAX_OUTPUT_BYTES
      end
      buffer
    end

    def render_unsecure_output(node)
      value = @context.resolve(node.path)
      str = Value.stringify(value) # No escaping
      @html.feed(str)
      str
    end

    def render_include(node)
      raise IncludeError, 'Template loader not configured for include' unless @template_loader

      partial_ast = @template_loader.load(node.name)

      bindings = {}
      node.args.each do |key, var|
        bindings[key] = @context.resolve(var)
      end

      @template_loader.with_include(node.name) do
        @context.with_scope(bindings, include_scope: true) do
          render_nodes(partial_ast.nodes)
        end
      end
    end
  end
end
