# frozen_string_literal: true

require 'spec_helper'

RSpec.describe Natsuzora::ContextReason do
  def message(template, data = {})
    Natsuzora.render(template, data)
    raise 'expected a ContextError'
  rescue Natsuzora::ContextError => e
    e.message
  end

  it 'names a script attribute' do
    m = message('<a onclick="{[ x ]}">', 'x' => 'f()')
    expect(m).to include('"onclick" attribute of <a>', 'data- attribute')
  end

  it 'names the place outside a value' do
    expect(message('<a title=v{[ x ]}>', 'x' => 't')).to include('unquoted attribute value')
    expect(message('<script>{[ x ]}</script>', 'x' => 't')).to include('inside <script>')
    expect(message('<!-- {[ x ]} -->', 'x' => 't')).to include('HTML comment')
    expect(message('<a title="{[ x ]}"{[!unsecure x ]}>', 'x' => 't')).to include('only allowed in text')
  end

  it 'says what blocks must match' do
    expect(message('<a {[#if c]}title="{[#else]}href="{[/if]}x">', 'c' => true)).to include('branches')
    expect(message('{[#each xs as v]}<a {[/each]}', 'xs' => [])).to include('`each`')
  end

  it 'prints only the scheme of a refused URL' do
    m = message('<a href="{[ x ]}">', 'x' => 'javascript:alert(document.cookie)')
    expect(m).to include('"javascript"')
    expect(m).not_to include('cookie')
  end

  it 'prints one rejected character of a style value' do
    m = message('<div style="color: {[ c ]}">', 'c' => 'red; secret')
    expect(m).to include('";"')
    expect(m).not_to include('secret')
  end
end
