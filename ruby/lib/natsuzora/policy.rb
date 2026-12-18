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
  #
  # +allowed_data+ names `data-` attributes that are not read as script
  # attributes (spec.md 4.7.7): `data-to`, `data-from`, `data-by`,
  # `data-values` and `data-on...` are, unless they are named here. A name that
  # does not start with `data-` has no effect.
  #
  #   Natsuzora::Policy.new(allowed_data: %w[data-to])
  class Policy
    attr_reader :forbidden_attrs, :forbidden_prefixes, :allowed_data

    def self.default
      @default ||= new
    end

    # Builds a policy from the `forbid` and `allow` fields of the shared tests
    # (tests/README.md): `{ "attrs" => [...], "prefixes" => [...] }` and
    # `{ "data" => [...] }`.
    def self.from_forbid(forbid, allow = nil)
      forbid ||= {}
      allow ||= {}
      new(forbidden_attrs: forbid['attrs'] || forbid[:attrs] || [],
          forbidden_prefixes: forbid['prefixes'] || forbid[:prefixes] || [],
          allowed_data: allow['data'] || allow[:data] || [])
    end

    def initialize(forbidden_attrs: [], forbidden_prefixes: [], allowed_data: [])
      @forbidden_attrs = forbidden_attrs.map { |n| OutputContext.lower(n.to_s) }.uniq.freeze
      @forbidden_prefixes = forbidden_prefixes.map { |n| OutputContext.lower(n.to_s) }.uniq.freeze
      @allowed_data = allowed_data.map { |n| OutputContext.lower(n.to_s) }.uniq.freeze
      freeze
    end

    def ==(other)
      other.is_a?(Policy) && forbidden_attrs == other.forbidden_attrs &&
        forbidden_prefixes == other.forbidden_prefixes && allowed_data == other.allowed_data
    end
    alias eql? ==

    def hash
      [forbidden_attrs, forbidden_prefixes, allowed_data].hash
    end
  end
end
