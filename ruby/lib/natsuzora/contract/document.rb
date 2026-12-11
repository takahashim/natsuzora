# frozen_string_literal: true

require_relative 'parse_error'
require_relative 'validation_target'
require_relative 'type_ref_resolver'
require_relative 'ast/any'
require_relative 'ast/record'

module Natsuzora
  module Contract
    # Parsed contract document with type definitions and root fields.
    class Document
      attr_reader :types, :fields

      def initialize(types: {}, fields: {})
        @types = types   # Hash<String, TypeDef>
        @fields = fields # Hash<String, Field>
      end

      # A reference to a type that is not defined is a parse error, whatever its
      # marker (`spec/contract-bnf.md`, "エラー処理").
      def check_types_defined!
        contracts = @types.values.flat_map { |t| [t.contract, t.next_contract].compact } +
                    @fields.values.flat_map { |f| [f.current_type, f.next_type].compact }
        contracts.each { |c| check_defined(c) }
        self
      end

      # Build the resolved root AST::Record for the specified target.
      def to_contract(target = ValidationTarget::CURRENT)
        resolver = TypeRefResolver.new(
          @types,
          target: target,
          on_missing: ->(name) { raise ParseError.new("undefined type '#{name}'", 0, 0) },
          on_unavailable: ->(_) { AST::Any.new },
          on_cyclic: ->(name) { raise ParseError.new("cyclic type reference '#{name}'", 0, 0) }
        )

        properties = {}
        required = []

        @fields.each do |name, field|
          contract = field.for_target(target)
          next unless contract

          properties[name] = resolver.resolve(contract)
          required << name
        end

        AST::Record.new(properties, required)
      end

      private

      def check_defined(contract)
        case contract
        when AST::Ref
          raise ParseError.new("undefined type '#{contract.name}'", 0, 0) unless @types.key?(contract.name)
        when AST::Record
          contract.properties.each_value { |c| check_defined(c) }
        when AST::List
          check_defined(contract.items)
        end
      end
    end
  end
end
