# frozen_string_literal: true

module Natsuzora
  # The policy of output contexts (spec.md 4.7.7): which attributes are
  # forbidden, which are read as URLs or CSS values, and which URL schemes
  # are allowed. Names are compared with ASCII letters lowercased.
  #
  #   policy = Natsuzora::Policy.default
  #     .add(:forbidden_prefixes, 'x-on:')
  #     .remove(:css_attrs, 'style')
  #   Natsuzora.render(source, data, policy: policy)
  #
  # Loosening the default (removing a forbidden attribute, adding a scheme)
  # gives up the safety of spec.md 4.7 for what was loosened. The schemes
  # `javascript` and `vbscript` are never allowed, and interpolation in the
  # contents of `script` and `style` elements is never allowed.
  class Policy
    ITEMS = %i[forbidden_attrs forbidden_prefixes forbidden_element_attrs css_attrs url_attrs url_parts schemes].freeze

    DEFAULTS = {
      forbidden_attrs: %w[srcdoc to from values by],
      forbidden_prefixes: %w[on],
      forbidden_element_attrs: [%w[script src], %w[script href], %w[base href]],
      css_attrs: %w[style],
      url_attrs: %w[action background cite classid codebase data dynsrc formaction href icon longdesc lowsrc
                    manifest poster src],
      url_parts: %w[src uri url],
      schemes: %w[http https mailto tel]
    }.freeze

    ITEMS.each { |item| attr_reader item }

    def self.default
      @default ||= new(**DEFAULTS)
    end

    # Builds a policy from the default and a Hash of edits, as in the
    # `policy` field of the shared tests (tests/README.md):
    # `{ "css_attrs" => { "remove" => ["style"] } }`.
    def self.from_edits(edits)
      edits.reduce(default) do |policy, (item, edit)|
        policy.remove(item, *Array(edit['remove'] || edit[:remove]))
              .add(item, *Array(edit['add'] || edit[:add]))
      end
    end

    def initialize(**items)
      unknown = items.keys - ITEMS
      raise ArgumentError, "unknown policy items: #{unknown.join(', ')}" unless unknown.empty?

      ITEMS.each do |item|
        names = items.fetch(item, DEFAULTS[item]).map { |n| normalize(item, n) }.uniq.freeze
        instance_variable_set(:"@#{item}", names)
      end
      freeze
    end

    # A policy with +names+ added to +item+.
    def add(item, *names)
      edit(item) { |list| list + names.map { |n| normalize(item, n) } }
    end

    # A policy with +names+ removed from +item+.
    def remove(item, *names)
      edit(item) { |list| list - names.map { |n| normalize(item, n) } }
    end

    def ==(other)
      other.is_a?(Policy) && ITEMS.all? { |item| send(item) == other.send(item) }
    end
    alias eql? ==

    def hash
      ITEMS.map { |item| send(item) }.hash
    end

    private

    def edit(item)
      item = item.to_sym
      raise ArgumentError, "unknown policy item: #{item}" unless ITEMS.include?(item)

      Policy.new(**ITEMS.to_h { |i| [i, i == item ? yield(send(i)) : send(i)] })
    end

    def normalize(item, name)
      if item.to_sym == :forbidden_element_attrs
        element, attribute = name
        [OutputContext.lower(element.to_s), OutputContext.lower(attribute.to_s)].freeze
      else
        OutputContext.lower(name.to_s)
      end
    end
  end
end
