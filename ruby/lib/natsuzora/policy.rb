# frozen_string_literal: true

module Natsuzora
  # The attributes the user forbids interpolation in, in addition to the fixed
  # rules of spec.md 4.7.7: a list of names and a list of prefixes. Names are
  # compared with ASCII letters lowercased, with the attribute's name and with
  # its compared name (without `data-`, or after the first `:`). Forbidding an
  # attribute does not change how its value is read (a URL attribute still has
  # its template text read as a URL), and it can only forbid more.
  #
  #   policy = Natsuzora::Policy.new(forbidden_prefixes: %w[x-on: hx-on])
  #   Natsuzora.render(source, data, policy: policy)
  class Policy
    attr_reader :forbidden_attrs, :forbidden_prefixes

    def self.default
      @default ||= new
    end

    # Builds a policy from the `forbid` field of the shared tests
    # (tests/README.md): `{ "attrs" => [...], "prefixes" => [...] }`.
    def self.from_forbid(forbid)
      forbid ||= {}
      new(forbidden_attrs: forbid['attrs'] || forbid[:attrs] || [],
          forbidden_prefixes: forbid['prefixes'] || forbid[:prefixes] || [])
    end

    def initialize(forbidden_attrs: [], forbidden_prefixes: [])
      @forbidden_attrs = forbidden_attrs.map { |n| OutputContext.lower(n.to_s) }.uniq.freeze
      @forbidden_prefixes = forbidden_prefixes.map { |n| OutputContext.lower(n.to_s) }.uniq.freeze
      freeze
    end

    def ==(other)
      other.is_a?(Policy) && forbidden_attrs == other.forbidden_attrs &&
        forbidden_prefixes == other.forbidden_prefixes
    end
    alias eql? ==

    def hash
      [forbidden_attrs, forbidden_prefixes].hash
    end
  end
end
