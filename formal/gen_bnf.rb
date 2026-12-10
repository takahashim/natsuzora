#!/usr/bin/env ruby
# frozen_string_literal: true

# spec/bnf.md の文法ブロックを、`Natsuzora/Spec/Bnf.lean` の値から書き出す（`bnfdoc show`）。
#
# 各ブロックの直前に `<!-- bnf: 規則名... -->` を書くと、そのブロックの中身が、その規則の EBNF になる。
# すべての規則が、ちょうど 1 つのブロックに現れなければならない。
#
# 使い方:
#   cd formal && lake build bnfdoc && ruby gen_bnf.rb          # 書き出す
#   ruby gen_bnf.rb --check                                    # 最新か確かめる（CI）

require 'json'

DIR = __dir__
BNF = File.expand_path('../spec/bnf.md', DIR)
BIN = File.join(DIR, '.lake/build/bin/bnfdoc')

abort 'bnfdoc がない（lake build bnfdoc）' unless File.exist?(BIN)

all = JSON.parse(IO.popen([BIN, 'json'], &:read))['rules'].map { |r| r['name'] }
doc = File.read(BNF)
used = []
updated = doc.gsub(/<!-- bnf: ([A-Z_0-9 ]+) -->\n```bnf\n.*?```/m) do
  names = Regexp.last_match(1).split
  used.concat(names)
  text = IO.popen([BIN, 'show', *names], &:read)
  abort "bnfdoc show #{names.join(' ')} が失敗" unless $?.success?
  "<!-- bnf: #{names.join(' ')} -->\n```bnf\n#{text}```"
end

errors = []
(used - all).each { |n| errors << "文法にない規則: #{n}" }
(all - used).each { |n| errors << "bnf.md のブロックに現れない規則: #{n}" }
used.tally.each { |n, c| errors << "規則が複数のブロックに現れる: #{n}" if c > 1 }
unless errors.empty?
  warn errors
  exit 1
end

if ARGV.include?('--check')
  if updated == doc
    puts "bnf.md の文法ブロックは最新（規則 #{all.size} 件）"
  else
    warn 'bnf.md の文法ブロックが古い: ruby formal/gen_bnf.rb を実行する'
    exit 1
  end
else
  File.write(BNF, updated)
  puts "wrote #{BNF}（規則 #{all.size} 件）"
end
