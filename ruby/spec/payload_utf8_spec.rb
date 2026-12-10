# frozen_string_literal: true

require 'spec_helper'

# spec 2.0 / 3.2: strings in the input data must be valid UTF-8; otherwise a type error.
RSpec.describe Natsuzora::Payload do
  let(:invalid) { "a\xFFb".dup.force_encoding(Encoding::UTF_8) }

  it 'rejects an invalid UTF-8 string value' do
    expect { Natsuzora::Payload.new({ 'x' => invalid }) }.to raise_error(Natsuzora::TypeError)
  end

  it 'rejects an invalid UTF-8 string inside nested arrays and objects' do
    expect { Natsuzora::Payload.new({ 'x' => [{ 'y' => [invalid] }] }) }.to raise_error(Natsuzora::TypeError)
  end

  it 'rejects an invalid UTF-8 object key' do
    expect { Natsuzora::Payload.new({ invalid => 1 }) }.to raise_error(Natsuzora::TypeError)
  end

  it 'rejects a surrogate encoded as UTF-8' do
    surrogate = "\xED\xA0\x80".dup.force_encoding(Encoding::UTF_8)
    expect { Natsuzora::Payload.new({ 'x' => surrogate }) }.to raise_error(Natsuzora::TypeError)
  end

  it 'reads the bytes as UTF-8 whatever the declared encoding' do
    binary = 'あ'.b
    expect { Natsuzora::Payload.new({ 'x' => binary }) }.not_to raise_error
    expect { Natsuzora::Payload.new({ 'x' => "\xFF".b }) }.to raise_error(Natsuzora::TypeError)
  end

  it 'accepts valid multibyte strings' do
    expect { Natsuzora::Payload.new({ 'x' => "あ\u{1F600}\u{10FFFF}" }) }.not_to raise_error
  end

  it 'reports the template error before the data error' do
    bad_template = "\xFF".dup.force_encoding(Encoding::UTF_8)
    expect { Natsuzora.render(bad_template, { 'x' => invalid }) }.to raise_error(Natsuzora::ParseError)
  end
end
