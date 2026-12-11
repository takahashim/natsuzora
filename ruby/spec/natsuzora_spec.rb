# frozen_string_literal: true

RSpec.describe Natsuzora do
  describe '.render' do
    it 'raises TypeError when root data is an array' do
      expect { Natsuzora.render('Hello', []) }.to raise_error(Natsuzora::TypeError)
    end

    it 'raises TypeError when root data is a string' do
      expect { Natsuzora.render('Hello', 'not an object') }.to raise_error(Natsuzora::TypeError)
    end

    it 'renders unsecure output as raw html' do
      result = Natsuzora.render('{[!unsecure html ]}', { html: '<b>' })
      expect(result).to eq('<b>')
    end
  end

  describe '.parse' do
    it 'returns a template object' do
      template = Natsuzora.parse('{[ name ]}')
      expect(template).to be_a(Natsuzora::Template)
    end

    it 'allows reusing parsed template' do
      template = Natsuzora.parse('Hello, {[ name ]}!')
      expect(template.render(Natsuzora::Payload.new({ name: 'Alice' }))).to eq('Hello, Alice!')
      expect(template.render(Natsuzora::Payload.new({ name: 'Bob' }))).to eq('Hello, Bob!')
    end
  end

  # Positions are found only for an error (spec section 6.1). Finding one counts from the
  # start of the source, so one found per token would make parsing quadratic.
  describe 'positions' do
    let(:source) do
      "{[-% c -]}\n<p>{[ a.b ]}</p>{[#each xs as x]}{[ x? ]}{[/each]}" \
        '{[#if a]}{[!unsecure a.b]}{[#else]}no{[/if]}{[#unless c]}u{[/unless]}{[{]}'
    end

    it 'are not found when parsing and rendering succeed' do
      expect_any_instance_of(Natsuzora::SourceMap).not_to receive(:line_col) # rubocop:disable RSpec/AnyInstance
      output = Natsuzora.render(source, { 'a' => { 'b' => '<i>' }, 'xs' => ['1', nil], 'c' => 0 })
      expect(output).to eq('<p>&lt;i&gt;</p>1<i>u{[')
    end

    it 'are found for an error' do
      expect { Natsuzora.render("あ\n い{[ x ]}", {}) }.to raise_error(
        Natsuzora::UndefinedVariableError, 'Undefined variable: x at line 2, column 6'
      )
    end
  end

  describe 'VERSION' do
    it 'is defined' do
      expect(Natsuzora::VERSION).to match(/\d+\.\d+\.\d+/)
    end
  end
end
