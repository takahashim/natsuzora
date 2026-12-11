# frozen_string_literal: true

require 'json'
require_relative 'type_ref_resolver'
require_relative 'validation_target'
require_relative 'ast/any'
require_relative 'ast/scalar'
require_relative 'ast/record'
require_relative 'ast/list'
require_relative 'ast/ref'

module Natsuzora
  module Contract
    # Error that can occur during validation.
    class ValidationError < StandardError
      attr_reader :path, :error_message

      def initialize(message, path = '$')
        @path = path
        @error_message = message
        super("#{message} at #{path}")
      end
    end

    # Validator for JSON data against contracts.
    class Validator
      MAX_VALIDATE_DEPTH = 100
      # `-(2^53-1)` to `2^53-1` (`spec/contract.md`, "検証")
      SAFE_INTEGERS = (-9_007_199_254_740_991..9_007_199_254_740_991)

      # Validate JSON data against a contract.
      def self.validate(contract, data)
        new.validate_node(contract, data, [])
      end

      # Validate JSON data against a contract file with diff markers.
      # Type references stay unresolved: they are followed lazily while the data
      # is walked, so type definitions may be cyclic (`spec/contract.md`, "型の解決").
      def self.validate_with_target(document, data, target: ValidationTarget::CURRENT)
        contract, type_defs = build_contract_for_target(document, target)
        new(type_defs).validate_node(contract, data, [])
      end

      def initialize(type_defs = {})
        @type_defs = type_defs
      end

      def validate_node(contract, data, path)
        if (data.is_a?(Hash) || data.is_a?(Array)) && path.length >= MAX_VALIDATE_DEPTH
          raise ValidationError.new('validation depth exceeded', render_path(path))
        end

        case contract
        when AST::Any
          nil # any value is valid
        when AST::Scalar
          validate_scalar(contract, data, path)
        when AST::Record
          validate_object(contract, data, path)
        when AST::List
          validate_array(contract, data, path)
        when AST::Ref
          type_def = @type_defs[contract.name]
          raise ValidationError.new("unresolved type reference '#{contract.name}'", render_path(path)) unless type_def

          validate_node(type_def, data, path)
        else
          raise ArgumentError, "Unknown contract type: #{contract.class}"
        end
      end

      private

      def validate_scalar(contract, data, path)
        return validate_null(contract, path) if data.nil?
        return nil if scalar_value_valid?(contract, data, path)

        raise ValidationError.new("expected #{contract.scalar_type}", render_path(path))
      end

      def validate_null(contract, path)
        return nil if contract.nullable?

        raise ValidationError.new('null is not allowed', render_path(path))
      end

      def scalar_value_valid?(contract, data, path)
        return false unless contract.accepts?(data)
        return false if data.is_a?(Integer) && !SAFE_INTEGERS.cover?(data) && contract.scalar_type != :bool

        ensure_not_empty!(contract, data, path) if data.is_a?(String)
        true
      end

      def ensure_not_empty!(contract, data, path)
        return unless contract.required? && data.empty?

        raise ValidationError.new('empty string is not allowed', render_path(path))
      end

      def validate_object(contract, data, path)
        unless data.is_a?(Hash)
          raise ValidationError.new('expected object', render_path(path))
        end

        # Check required fields
        contract.required.each do |key|
          unless data.key?(key) || data.key?(key.to_sym)
            raise ValidationError.new('missing required property', render_path(path + [[:key, key]]))
          end
        end

        # Validate properties
        contract.properties.each do |key, child_contract|
          value = if data.key?(key)
                    data[key]
                  elsif data.key?(key.to_sym)
                    data[key.to_sym]
                  end
          next if value.nil? && !data.key?(key) && !data.key?(key.to_sym)

          validate_node(child_contract, value, path + [[:key, key]])
        end

        nil
      end

      def validate_array(contract, data, path)
        unless data.is_a?(Array)
          raise ValidationError.new('expected array', render_path(path))
        end

        data.each_with_index do |item, idx|
          validate_node(contract.items, item, path + [[:index, idx]])
        end

        nil
      end

      def render_path(path)
        result = '$'
        path.each do |(type, value)|
          case type
          when :key
            result += ".#{value}"
          when :index
            result += "[#{value}]"
          end
        end
        result
      end

      class << self
        private

        # The root contract and the available type definitions for the target.
        # Every type reference reachable from the root must name a type that is
        # available in the target generation; otherwise the contract is invalid
        # for that generation whatever the data is (position `$`).
        def build_contract_for_target(document, target)
          type_defs = {}
          document.types.each do |name, type_def|
            type_defs[name] = type_def.contract_for(target) if type_def.available?(target)
          end

          properties = {}
          required = []
          document.fields.each do |name, field|
            contract = field.for_target(target)
            next unless contract

            properties[name] = contract
            required << name
          end

          root = AST::Record.new(properties, required)
          check_refs(root, type_defs, Set.new, target)
          [root, type_defs]
        end

        def check_refs(contract, type_defs, visited, target)
          case contract
          when AST::Ref
            return unless visited.add?(contract.name)

            definition = type_defs[contract.name]
            raise ValidationError.new("type '#{contract.name}' is not available for #{target}", '$') unless definition

            check_refs(definition, type_defs, visited, target)
          when AST::Record
            contract.properties.each_value { |c| check_refs(c, type_defs, visited, target) }
          when AST::List
            check_refs(contract.items, type_defs, visited, target)
          end
        end
      end
    end

    # Validate JSON data against a contract.
    def self.validate(contract, data) # rubocop:disable Naming/PredicateMethod
      Validator.validate(contract, data)
      true
    end

    # Validate JSON data against a contract file with diff markers.
    def self.validate_with_target(document, data, target: ValidationTarget::CURRENT) # rubocop:disable Naming/PredicateMethod
      Validator.validate_with_target(document, data, target: target)
      true
    end
  end
end
