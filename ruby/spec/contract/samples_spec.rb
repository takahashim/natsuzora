# frozen_string_literal: true

require 'json'
require 'natsuzora/contract'

# サンプル（samples/blog）のコントラクトが、パースでき、サンプルのデータが検証を通る
RSpec.describe Natsuzora::Contract, 'blog sample contracts' do
  # rubocop:disable RSpec/LeakyLocalVariable
  dir = File.expand_path('../../../samples/blog', __dir__)
  data_files = {
    'index' => %w[data.json],
    'post' => Dir[File.join(dir, 'post-*.json')].map { |f| File.basename(f) },
    'category' => %w[category-engineering.json],
    'profile' => %w[data.json]
  }

  Dir[File.join(dir, 'contracts/*.ntzc')].each do |path|
    name = File.basename(path, '.ntzc')

    it "parses #{name}.ntzc" do
      expect { Natsuzora::Contract.parse_file_with_diff(File.read(path)) }.not_to raise_error
    end

    (data_files[name] || []).each do |data_file|
      it "validates #{data_file} against #{name}.ntzc" do
        document = Natsuzora::Contract.parse_file_with_diff(File.read(path))
        data = JSON.parse(File.read(File.join(dir, data_file)))
        expect { Natsuzora::Contract.validate_with_target(document, data) }.not_to raise_error
      end
    end
  end
  # rubocop:enable RSpec/LeakyLocalVariable
end
