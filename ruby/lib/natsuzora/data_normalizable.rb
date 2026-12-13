# frozen_string_literal: true

module Natsuzora
  # Mixin that gives the including class a `normalize_data(data)` method.
  module DataNormalizable
    # performs only pure transformations:
    # - Symbol Hash keys are converted to Strings (recursively); a key of any
    #   other type is left for the validator to refuse. A Symbol key and a
    #   String key that are the same key (`{ a: 1, 'a' => 2 }`) are ambiguous,
    #   and are a TypeError, not one of them dropped.
    # - Whole-number Float values are converted to Integers.
    def normalize_data(data)
      case data
      when Hash
        normalize_hash(data)
      when Array
        data.map { |v| normalize_data(v) }
      when Float
        normalize_float(data)
      else
        data
      end
    end

    private

    def normalize_hash(hash)
      hash.each_with_object({}) do |(key, value), out|
        name = key.is_a?(Symbol) ? key.to_s : key
        raise Natsuzora::TypeError, "Duplicate key (a Symbol and a String): #{name}" if out.key?(name)

        out[name] = normalize_data(value)
      end
    end

    # Convert finite whole-number Float to Integer; pass through anything else.
    def normalize_float(value)
      return value.to_i if value.finite? && value == value.to_i

      value
    end
  end
end
