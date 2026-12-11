# frozen_string_literal: true

require 'spec_helper'
require 'json'

# Ruby 側で `natsuzora/tests/contract/*.json` の共有テストを消費する。
# Rust 側 (`natsuzora-contract/tests/shared_tests.rs`) と同じ JSON ファイルを読み、
# 両言語で同じ結果になることで実装間ドリフトを検知する。
RSpec.describe Natsuzora::Contract do
  describe 'Shared Natsuzora::Contract Tests' do
    shared_dir = File.expand_path('../../../tests/contract', __dir__)

    describe 'parser_basic.json' do
      suite = JSON.parse(File.read(File.join(shared_dir, 'parser_basic.json')))

      suite['tests'].each do |tc|
        it tc['name'] do
          if tc['should_parse']
            expect { Natsuzora::Contract.parse(tc['schema']) }.not_to raise_error
          else
            expect { Natsuzora::Contract.parse(tc['schema']) }.to raise_error(StandardError)
          end
        end
      end
    end

    describe 'validator_basic.json' do
      suite = JSON.parse(File.read(File.join(shared_dir, 'validator_basic.json')))

      suite['tests'].each do |tc|
        it tc['name'] do
          contract = Natsuzora::Contract.parse(tc['schema'])
          if tc['valid']
            expect { Natsuzora::Contract.validate(contract, tc['data']) }.not_to raise_error
          else
            expect { Natsuzora::Contract.validate(contract, tc['data']) }.to raise_error(Natsuzora::Contract::ValidationError)
          end
        end
      end
    end

    # semantics.json: type resolution, validation paths, integer bounds and diff
    # markers, through the diff-aware API.
    describe 'semantics.json' do
      suite = JSON.parse(File.read(File.join(shared_dir, 'semantics.json')))

      suite['tests'].each do |tc|
        it tc['name'] do
          schema = tc['schema_hex'] ? [tc['schema_hex']].pack('H*').force_encoding(Encoding::UTF_8) : tc['schema']
          parse = -> { Natsuzora::Contract::Parser.new(schema).parse_file_with_diff }
          if tc.key?('should_parse')
            if tc['should_parse']
              expect { parse.call }.not_to raise_error
            else
              expect { parse.call }.to raise_error(Natsuzora::Contract::ParseError)
            end
          else
            document = parse.call
            target = tc['target'] == 'next' ? Natsuzora::Contract::ValidationTarget::NEXT : Natsuzora::Contract::ValidationTarget::CURRENT
            run = -> { Natsuzora::Contract.validate_with_target(document, tc['data'], target: target) }
            if tc['valid']
              expect { run.call }.not_to raise_error
            else
              expect { run.call }.to raise_error(Natsuzora::Contract::ValidationError) { |e| expect(e.path).to eq(tc['error_path']) if tc['error_path'] }
            end
          end
        end
      end
    end
  end
end
