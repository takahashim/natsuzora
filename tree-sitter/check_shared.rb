#!/usr/bin/env ruby
# frozen_string_literal: true

# 共有テスト（../tests/*.json）の全テンプレートを tree-sitter で解析し、仕様の判定と比べる。
#
# この文法は構文ハイライト用で、仕様より緩く作ってある（grammar.js の冒頭）。そのため、次の 2 つだけを確かめる。
#   1. 仕様で成功するテンプレートは、すべて ERROR なしで解析できる（誤って色が崩れない）。
#   2. 仕様で構文エラーになるテンプレートは、緩くしてある分類（下の LENIENT）を除いて、ERROR になる。
#
# 使い方:
#   cd tree-sitter && npm install && npx tree-sitter generate && ruby check_shared.rb

require 'json'
require 'tmpdir'
require 'open3'

ROOT = File.expand_path('..', __dir__)
CLI = File.join(__dir__, 'node_modules/.bin/tree-sitter')

# 文法が、意図して検査しない分類。[分類, 判定する条件]
LENIENT = [
  ['予約語（変数、include の引数名）', ->(_, t) { t['error'] == 'ReservedWordError' || t['name'] == 'include argument name cannot be a reserved word' }],
  ['同じ include 引数名の重複', ->(f, t) { t['name'].start_with?('duplicate include arguments') }],
  ['無効な UTF-8（バイト列の検査はしない）', ->(f, _) { f == 'invalid_utf8' }],
  ['パーシャルの中の構文エラー（テンプレート自体は正しい）', ->(_, t) { t['name'] == 'syntax error inside partial is a syntax error' }]
].freeze

SYNTAX_ERRORS = %w[SyntaxError ParseError ReservedWordError].freeze

failures = []
lenient = Hash.new(0)
total = 0
Dir.mktmpdir('ts_shared') do |dir|
  Dir[File.join(ROOT, 'tests/*.json')].sort.each do |path|
    file = File.basename(path, '.json')
    data = JSON.parse(File.read(path))
    (data.is_a?(Hash) ? data['tests'] : data).each_with_index do |t, i|
      bytes = t.key?('template_hex') ? [t['template_hex']].pack('H*') : t['template'].b
      src = File.join(dir, "#{file}_#{i}.ntzr")
      File.binwrite(src, bytes)
      out, = Open3.capture3(CLI, 'parse', src, chdir: __dir__)
      total += 1
      rejected = out.include?('ERROR') || out.include?('MISSING')
      expect_error = SYNTAX_ERRORS.include?(t['error'])
      if !expect_error && rejected
        failures << "#{file}: 「#{t['name']}」は仕様で成功するのに、文法が ERROR にする"
      elsif expect_error && !rejected
        kind = LENIENT.find { |_, pred| pred.call(file, t) }
        if kind then lenient[kind[0]] += 1
        else failures << "#{file}: 「#{t['name']}」は仕様で構文エラーなのに、文法が受理する（緩くする分類にない）"
        end
      end
    end
  end
end

puts "#{total} templates checked"
lenient.each { |k, n| puts "  accepted on purpose (#{k}): #{n}" }
if failures.empty?
  puts 'ok'
else
  warn failures
  exit 1
end
