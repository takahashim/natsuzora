#!/usr/bin/env ruby
# frozen_string_literal: true

# Contract の規則 ID の検査と、対応表の書き出し。
#
# - `spec/contract.md`、`spec/contract-bnf.md` の `<!-- rule: ID -->` が、表（`contract_rules.rb`）と一致する（過不足がない）
# - `Spec/Contract*.lean` のすべての定義（語彙を除く）が、どれかの規則の行に現れる
# - 表のテスト名が、共有テスト（`tests/contract/*.json`）に実在する
# - `spec/contract-formal.md` の対応表（`<!-- rules:begin -->` から `<!-- rules:end -->`）が最新
#
# 使い方: ruby gen_contract_rules.rb [--check]

require 'json'
require_relative 'contract_rules'

ROOT = File.expand_path('..', __dir__)
DOC = File.join(ROOT, 'spec/contract-formal.md')
errors = []

# 規則の印
marks = %w[contract contract-bnf].flat_map { |f| File.read(File.join(ROOT, "spec/#{f}.md")).scan(/<!-- rule: ([\w.-]+) -->/).flatten }
ids = CONTRACT_RULES.map(&:first)
(ids - marks).each { |i| errors << "仕様に印がない規則 ID: #{i}" }
(marks - ids).each { |i| errors << "表にない印: #{i}" }
marks.tally.each { |i, n| errors << "印が #{n} 回ある: #{i}" if n > 1 }

# 仕様の定義
decls = []
Dir[File.join(__dir__, 'Natsuzora/Spec/Contract*.lean')].sort.each do |f|
  owner = nil
  File.foreach(f) do |l|
    if (m = l.match(/^\s*(?:def|abbrev|structure|inductive|theorem)\s+([\w.]+)/))
      owner = m[1]
      decls << owner
    elsif (m = l.match(/^namespace\s+(?:Natsuzora\.)?Contract\.(\w+)/))
      owner = nil
    end
  end
end
decls = decls.uniq - CONTRACT_VOCAB
named = CONTRACT_RULES.flat_map { |r| r[2] }
(decls - named).each { |d| errors << "Spec/ の #{d} が、どの規則の行にも現れない" }
(named - decls - CONTRACT_VOCAB).each { |d| errors << "表の仕様の定義が、Spec/ にない: #{d}" }

# テスト名
names = Dir[File.join(ROOT, 'tests/contract/*.json')].flat_map { |f| JSON.parse(File.read(f))['tests'].map { |t| t['name'] } }
CONTRACT_RULES.each do |id, _, _, tests|
  errors << "テストがない規則: #{id}" if tests.empty?
  tests.each { |t| errors << "テスト名がない（#{id}）: #{t}" unless names.any? { |n| n.include?(t) } }
end

unless errors.empty?
  warn errors
  exit 1
end

table = +"| 規則 ID | 規則 | 仕様の定義 | 共有テスト（名前の一部） |\n|---------|------|------------|--------------------------|\n"
CONTRACT_RULES.each do |id, desc, spec, tests|
  table << "| `#{id}` | #{desc} | #{spec.empty? ? '（入口 `parseBytes`、証明の対象外）' : spec.map { |s| "`#{s}`" }.join(' ')} | #{tests.map { |t| "`#{t}`" }.join('、')} |\n"
end

text = File.read(DOC)
new = text.sub(/<!-- rules:begin -->.*<!-- rules:end -->/m) { "<!-- rules:begin -->\n#{table}<!-- rules:end -->" }
if ARGV.include?('--check')
  if new != text
    warn 'spec/contract-formal.md の規則の対応表が古い（ruby gen_contract_rules.rb を実行する）'
    exit 1
  end
  puts "Contract の規則 #{ids.size} 件、定義 #{decls.size} 件。対応表は最新"
else
  File.write(DOC, new)
  puts "Contract の規則 #{ids.size} 件を書き出した"
end
