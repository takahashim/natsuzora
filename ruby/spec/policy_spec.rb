# frozen_string_literal: true

require 'spec_helper'

RSpec.describe Natsuzora::Policy do
  it 'forbids nothing by default' do
    expect(Natsuzora::Policy.default.forbidden_attrs).to eq([])
    expect(Natsuzora::Policy.default.forbidden_prefixes).to eq([])
  end

  it 'lowercases names and prefixes' do
    policy = Natsuzora::Policy.new(forbidden_attrs: ['HX-ON'], forbidden_prefixes: ['X-On:'])
    expect(policy.forbidden_attrs).to eq(['hx-on'])
    expect(policy.forbidden_prefixes).to eq(['x-on:'])
  end

  it 'builds a policy from the forbid field of the shared tests' do
    policy = Natsuzora::Policy.from_forbid('attrs' => ['href'], 'prefixes' => ['x-on:'])
    expect(policy).to eq(Natsuzora::Policy.new(forbidden_attrs: ['href'], forbidden_prefixes: ['x-on:']))
  end

  it 'forbids interpolation in the attributes it names' do
    policy = Natsuzora::Policy.new(forbidden_prefixes: ['x-on:'])
    expect { Natsuzora.render('<a x-on:click="{[ f ]}">', { 'f' => 'g' }, policy: policy) }
      .to raise_error(Natsuzora::ContextError)
    expect(Natsuzora.render('<a title="{[ f ]}">', { 'f' => 'g' }, policy: policy)).to eq('<a title="g">')
  end

  it 'keeps reading a forbidden URL attribute as a URL' do
    policy = Natsuzora::Policy.new(forbidden_attrs: ['href'])
    expect { Natsuzora.render('<a href="x&amp;y">', {}, policy: policy) }.to raise_error(Natsuzora::ContextError)
  end

  it 'names data- attributes that are not script attributes' do
    policy = Natsuzora::Policy.new(allowed_data: %w[Data-To onclick])
    expect(policy.allowed_data).to eq(%w[data-to onclick])
    expect(Natsuzora.render('<a data-to="{[ f ]}">', { 'f' => 'g' }, policy: policy)).to eq('<a data-to="g">')
    expect { Natsuzora.render('<a data-to="{[ f ]}">', { 'f' => 'g' }) }.to raise_error(Natsuzora::ContextError)
    expect { Natsuzora.render('<a onclick="{[ f ]}">', { 'f' => 'g' }, policy: policy) }
      .to raise_error(Natsuzora::ContextError)
  end
end
