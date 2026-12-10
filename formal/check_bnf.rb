#!/usr/bin/env ruby
# frozen_string_literal: true

# `Natsuzora/Spec/Bnf.lean` の文法（`bnfdoc json`）を、Lean ワーカーの構文判定と、全列挙で照合する。
#
# 文法の合う（`TEMPLATE`）入力は、ワーカーが構文エラーにしない入力と一致する。例外は、文脈自由文法で書けない
# 制約（`Bnf.constraints`：include の引数名の重複）で、文法は合っても、ワーカーは構文エラーにする。
# パーシャルのない入力だけを使う（構文エラーの出どころが、テンプレートに決まる）。
#
# 使い方:
#   ruby check_bnf.rb CHARS LEN           # 文字の列（例: ruby check_bnf.rb '{[]}-% a' 5）
#   ruby check_bnf.rb --frag LEN          # タグの断片の列
#   ruby check_bnf.rb --jsonl FILE        # `enum` が書き出した JSONL

require 'json'
require 'open3'
require 'set'

DIR = __dir__
BIN = File.join(DIR, '.lake/build/bin')

class Matcher
  def initialize(rules)
    @rules = rules.to_h { |r| [r['name'], r['body']] }
  end

  def accepts?(text)
    @text = text
    @memo = {}
    ends(@rules.fetch('TEMPLATE'), 0).include?(text.size)
  end

  private

  def words(ex)
    one = lambda do |e|
      case e['t']
      when 'lit' then e['s']
      when 'ref' then (b = @rules[e['n']]) && b['t'] == 'lit' ? b['s'] : nil
      end
    end
    ex['t'] == 'alt' ? ex['es'].filter_map { |e| one.call(e) } : [one.call(ex)].compact
  end

  def ends(ex, i)
    case ex['t']
    when 'lit'
      @text[i, ex['s'].size] == ex['s'] ? [i + ex['s'].size].to_set : Set.new
    when 'range'
      c = @text[i]
      c && c >= ex['lo'] && c <= ex['hi'] ? [i + 1].to_set : Set.new
    when 'ref'
      key = [ex['n'], i]
      @memo[key] ||= ends(@rules.fetch(ex['n']), i)
    when 'seq'
      ex['es'].reduce([i].to_set) { |pos, e| pos.each_with_object(Set.new) { |p, acc| acc.merge(ends(e, p)) } }
    when 'alt'
      ex['es'].each_with_object(Set.new) { |e, acc| acc.merge(ends(e, i)) }
    when 'opt'
      ends(ex['e'], i) | [i]
    when 'star'
      star(ex['e'], i)
    when 'plus'
      ends(ex['e'], i).each_with_object(Set.new) { |p, acc| acc.merge(star(ex['e'], p)) }
    when 'minus'
      bad = words(@rules.fetch(ex['rule']))
      ends(ex['e'], i).reject { |j| bad.include?(@text[i...j]) }.to_set
    when 'not'
      idx = @text.index(ex['s'], i)
      last = idx ? idx + ex['s'].size - 1 : @text.size
      (i..last).to_set
    else raise "unknown #{ex['t']}"
    end
  end

  def star(e, i)
    seen = [i].to_set
    todo = [i]
    until todo.empty?
      p = todo.pop
      ends(e, p).each do |j|
        next if seen.include?(j)

        seen << j
        todo << j
      end
    end
    seen
  end
end

# include の引数名の重複（文脈自由文法で書けない制約）を持つ入力
def duplicate_args?(template)
  template.scan(/\{\[-?!include\s+\/[A-Za-z0-9_\/]*((?:\s+[A-Za-z][A-Za-z0-9_]*\s*=\s*[A-Za-z][A-Za-z0-9_.]*)+)/).any? do |(args)|
    keys = args.scan(/([A-Za-z][A-Za-z0-9_]*)\s*=/).flatten
    keys.uniq.size != keys.size
  end
end

grammar = JSON.parse(IO.popen([File.join(BIN, 'bnfdoc'), 'json'], &:read))
matcher = Matcher.new(grammar['rules'])

cases =
  case ARGV[0]
  when '--frag' then IO.popen([File.join(BIN, 'enum'), 'frag', ARGV[1]], &:read)
  when '--jsonl' then File.read(ARGV[1])
  else IO.popen([File.join(BIN, 'enum'), ARGV[1], ARGV[0]], &:read)
  end.lines.map { |l| JSON.parse(l) }

requests = cases.each_with_index.map { |c, i| { 'id' => i, 'template' => c['template'], 'data' => c['data'] || {}, 'partials' => {} } }
out, st = Open3.capture2(File.join(BIN, 'worker'), stdin_data: requests.map { |r| JSON.generate(r) }.join("\n") << "\n")
abort 'worker failed' unless st.success?
answers = out.lines.map { |l| JSON.parse(l) }.to_h { |a| [a['id'], a] }

stats = Hash.new(0)
bad = []
requests.each do |r|
  ans = answers.fetch(r['id'])
  rejects = ans['ok'] == false && ans['error'] == 'ParseError'
  accepts = matcher.accepts?(r['template'])
  if accepts == !rejects then stats[accepts ? :both_accept : :both_reject] += 1
  elsif accepts && rejects && duplicate_args?(r['template']) then stats[:duplicate_args] += 1
  else bad << [r['template'], accepts ? 'grammar accepts, worker rejects' : 'grammar rejects, worker accepts']
  end
end
puts "#{requests.size} cases: #{stats.map { |k, v| "#{k}=#{v}" }.join(' ')} divergent=#{bad.size}"
bad.first(15).each { |t, why| puts "  #{t.inspect}: #{why}" }
exit(bad.empty? ? 0 : 1)
