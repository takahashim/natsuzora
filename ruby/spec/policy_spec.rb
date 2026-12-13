# frozen_string_literal: true

require 'spec_helper'

RSpec.describe Natsuzora::Policy do
  let(:default) { Natsuzora::Policy.default }

  it 'has the defaults of spec.md 4.7.7' do
    expect(default.css_attrs).to eq(%w[style])
    expect(default.schemes).to eq(%w[http https mailto tel])
    expect(default.forbidden_element_attrs).to include(%w[script src], %w[base href])
  end

  it 'adds and removes names, lowercased' do
    policy = default.add(:forbidden_prefixes, 'X-On:').remove(:css_attrs, 'STYLE')
    expect(policy.forbidden_prefixes).to eq(%w[on x-on:])
    expect(policy.css_attrs).to eq([])
    expect(default.css_attrs).to eq(%w[style])
  end

  it 'builds a policy from the edits of the shared tests' do
    policy = Natsuzora::Policy.from_edits('schemes' => { 'add' => ['data'], 'remove' => ['http'] })
    expect(policy.schemes).to eq(%w[https mailto tel data])
  end

  it 'refuses an unknown item' do
    expect { default.add(:attrs, 'x') }.to raise_error(ArgumentError)
    expect { Natsuzora::Policy.new(attrs: []) }.to raise_error(ArgumentError)
  end

  it 'is used by render' do
    source = '<a x-on:click="{[ f ]}">'
    expect(Natsuzora.render(source, { 'f' => 'g' })).to eq('<a x-on:click="g">')
    policy = default.add(:forbidden_prefixes, 'x-on:')
    expect { Natsuzora.render(source, { 'f' => 'g' }, policy: policy) }.to raise_error(Natsuzora::ContextError)
  end

  it 'never allows the javascript scheme' do
    policy = default.add(:schemes, 'javascript')
    expect do
      Natsuzora.render('<a href="{[ u ]}">', { 'u' => 'javascript:alert(1)' }, policy: policy)
    end.to raise_error(Natsuzora::ContextError)
  end

  it 'decides the context before the data is checked' do
    expect { Natsuzora.render('<a onclick="{[ f ]}">', 1) }.to raise_error(Natsuzora::ContextError)
  end

  it 'analyzes deeply nested blocks without the Ruby stack' do
    n = 20_000
    source = "<p>#{'{[#each xs as x]}{[#if c]}' * n}<b>{[ y ]}</b>#{'{[/if]}{[/each]}' * n}</p>"
    expect { Natsuzora.parse(source) }.not_to raise_error
  end
end
