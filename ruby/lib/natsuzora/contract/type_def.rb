# frozen_string_literal: true

require_relative 'diff_marker'
require_relative 'validation_target'

module Natsuzora
  module Contract
    # A type definition with optional diff marker.
    class TypeDef
      attr_reader :marker, :contract, :next_contract

      # +contract+ is the current generation's contract (the next generation's for
      # an added type); +next_contract+ is the next generation's when a block
      # inside carries markers of its own (only for a type without a marker).
      def initialize(contract, marker: nil, next_contract: nil)
        @marker = marker
        @contract = contract
        @next_contract = next_contract
      end

      # The contract for the specified target generation.
      def contract_for(target)
        return @next_contract || @contract if @marker.nil? && target == ValidationTarget::NEXT

        @contract
      end

      # Check if this type is available for the specified target.
      # NOTE: Diff resolution table here mirrors Field#for_target — keep in sync.
      def available?(target)
        # rubocop:disable Lint/DuplicateBranch
        case [@marker, target]
        in [nil, _]
          true
        in [DiffMarker::ADDED, ValidationTarget::CURRENT]
          false
        in [DiffMarker::ADDED, ValidationTarget::NEXT]
          true
        in [DiffMarker::REMOVED, ValidationTarget::CURRENT]
          true
        in [DiffMarker::REMOVED, ValidationTarget::NEXT]
          false
        in [DiffMarker::CHANGED, _]
          false # Changed not allowed for type defs
        end
        # rubocop:enable Lint/DuplicateBranch
      end
    end
  end
end
