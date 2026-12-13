# frozen_string_literal: true

require 'date'

# Spec 3.2: a value that is not one of the types of 3.1 is forbidden, wherever
# it is in the data and whether or not a template reads it.
RSpec.describe Natsuzora::Payload do
  def build(data)
    described_class.new(data)
  end

  it 'takes nil, booleans, integers, whole floats, strings, arrays and hashes' do
    data = { 'a' => nil, 'b' => true, 'c' => false, 'd' => 1, 'e' => 3.0, 'f' => 's', 'g' => [1, { 'h' => [] }] }
    expect { build(data) }.not_to raise_error
    expect(build(data).data['e']).to eq(3)
  end

  it 'takes Symbol keys, as Strings' do
    expect(build({ a: { b: 1 } }).data).to eq({ 'a' => { 'b' => 1 } })
  end

  {
    'a Symbol' => :sym,
    'a Date' => Date.new(2026, 1, 1),
    'a Time' => Time.at(0),
    'a Rational' => Rational(3, 1),
    'a Proc' => proc { 1 },
    'an Object' => Object.new
  }.each do |name, value|
    it "refuses #{name}, even if no template reads it" do
      expect { build({ 'x' => value }) }.to raise_error(Natsuzora::TypeError, /Unsupported value type/)
      expect { build({ 'x' => [{ 'y' => value }] }) }.to raise_error(Natsuzora::TypeError)
    end
  end

  it 'refuses a key that is not a String or a Symbol' do
    expect { build({ 1 => 2 }) }.to raise_error(Natsuzora::TypeError, /keys must be strings/)
    expect { build({ 'x' => { nil => 2 } }) }.to raise_error(Natsuzora::TypeError)
  end

  describe 'keys that are the same key' do
    it 'refuses a Symbol key and a String key of one name, in either order' do
      expect { Natsuzora::Payload.new({ a: 1, 'a' => 2 }) }.to raise_error(Natsuzora::TypeError, /Duplicate key/)
      expect { Natsuzora::Payload.new({ 'a' => 2, a: 1 }) }.to raise_error(Natsuzora::TypeError, /Duplicate key/)
      expect { Natsuzora::Payload.new({ 'x' => [{ a: 1, 'a' => 2 }] }) }.to raise_error(Natsuzora::TypeError)
    end

    it 'takes different keys, Symbol or String' do
      expect(Natsuzora::Payload.new({ a: 1, 'b' => 2 }).data).to eq({ 'a' => 1, 'b' => 2 })
    end
  end
end
