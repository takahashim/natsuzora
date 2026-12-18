# frozen_string_literal: true

require_relative 'natsuzora/version'
require_relative 'natsuzora/errors'
require_relative 'natsuzora/token'
require_relative 'natsuzora/validator'
require_relative 'natsuzora/html_escape'
require_relative 'natsuzora/context_reason'
require_relative 'natsuzora/output_context'
require_relative 'natsuzora/policy'
require_relative 'natsuzora/value'
require_relative 'natsuzora/data_normalizable'
require_relative 'natsuzora/ast'
require_relative 'natsuzora/lexer'
require_relative 'natsuzora/parser'
require_relative 'natsuzora/context'
require_relative 'natsuzora/template_loader'
require_relative 'natsuzora/renderer'
require_relative 'natsuzora/payload'
require_relative 'natsuzora/template'
require_relative 'natsuzora/contract'

module Natsuzora
  class << self
    # +policy+ is the policy of output contexts (spec.md 4.7.7); see {Policy}.
    def render(source, data, include_root: nil, policy: Policy.default)
      Template.new(source, include_root: include_root, policy: policy).render(Payload.new(data))
    end

    def parse(source, include_root: nil, policy: Policy.default)
      Template.new(source, include_root: include_root, policy: policy)
    end
  end
end
