#!/usr/bin/env ruby
# frozen_string_literal: true

# 変異検査：Lean の実装（字句、構文、評価、復号）を 1 か所ずつ書き換えた変異ワーカーに、共有テストと
# `spec.md` の例を流し、結果が変わる（検出される）ことを確かめる。変異は `mutants.rb`。
#
# 検出されない変異は、その規則の境界を固定する例が足りない印である。共有テストを足す（Rust、Ruby にも効く）。
# 等価な変異だけは、`survives:` に理由を書く。
#
# 使い方:
#   ruby mutation.rb               # すべての変異（約 15〜30 分）
#   ruby mutation.rb --only RULE   # 規則 ID（前方一致）の変異だけ
#   ruby mutation.rb --check       # 変異の一覧だけ確かめる（ビルドしない）
#   ruby mutation.rb --jobs 4      # 作業用の複製を 4 つ作って並列に走らせる（メモリ約 1 GB × 4）

require 'json'
require 'open3'
require 'tmpdir'
require 'fileutils'
require 'timeout'

DIR = __dir__
ROOT = File.expand_path('..', DIR)
require_relative 'mutants'

ERRORS = {
  'SyntaxError' => 'ParseError', 'ParseError' => 'ParseError', 'ReservedWordError' => 'ParseError',
  'UndefinedVariable' => 'UndefinedVariable', 'TypeError' => 'TypeError', 'NullValueError' => 'TypeError',
  'EmptyStringError' => 'TypeError', 'ShadowingError' => 'ShadowingError', 'IncludeError' => 'IncludeError',
  'ContextError' => 'ContextError'
}.freeze

def option(name)
  i = ARGV.index(name)
  i && ARGV.delete_at(i) && ARGV.delete_at(i)
end

def corpus
  files = Dir[File.join(ROOT, 'tests/*.json')].sort + [File.join(DIR, 'spec_examples.json')]
  files.flat_map do |f|
    data = JSON.parse(File.read(f))
    (data.is_a?(Hash) ? data['tests'] : data).map { |t| t.merge('file' => File.basename(f)) }
  end
end

# 規則の印（spec.md、bnf.md の `<!-- rule: ID -->`）。メタの規則は、実装の変異では確かめない
def rule_ids
  %w[spec bnf].flat_map { |f| File.read(File.join(ROOT, "spec/#{f}.md")).scan(/<!-- rule: ([\w.-]+) -->/).flatten }
end

def request(test, id)
  req = { 'id' => id, 'data' => test['data'] || {}, 'partials' => test['partials'] || {} }
  req['template'] = test['template'] || ''
  req['template_hex'] = test['template_hex'] if test['template_hex']
  req['partials_hex'] = test['partials_hex'] if test['partials_hex']
  req['forbid'] = test['forbid'] if test['forbid']
  req['allow'] = test['allow'] if test['allow']
  req
end

# ワーカーに全件を流し、期待と違うケースの名前を返す
def failures(worker, tests)
  reqs = tests.each_with_index.map { |t, i| request(t, i) }
  out, _err, status = Timeout.timeout(120) do
    Open3.capture3(worker, stdin_data: reqs.map { |r| JSON.generate(r) }.join("\n") << "\n")
  end
  return ['worker crashed'] unless status.success?

  answers = out.lines.map { |l| JSON.parse(l) }.to_h { |a| [a['id'], a] }
  tests.each_with_index.filter_map do |t, i|
    a = answers[i]
    ok = if a.nil? then false
         elsif t.key?('expected') then a['ok'] && a['output'] == t['expected']
         else !a['ok'] && a['error'] == ERRORS.fetch(t['error'])
         end
    "#{t['file']}: #{t['name']}" unless ok
  end
rescue Timeout::Error
  ['timeout']
end

def build(work)
  out, status = Open3.capture2e('./guard.sh', 'lake', 'build', 'worker', chdir: work)
  [status.success?, out]
end

mutants = M
only = option('--only')
mutants = mutants.select { |m| only.split(',').any? { |p| m[:rule].start_with?(p) } } if only
jobs = (option('--jobs') || 1).to_i
check_only = ARGV.delete('--check')

# 一覧の検査：from が 1 回だけ現れる。規則 ID が実在し、すべての規則に変異か理由がある
errors = []
M.each do |m|
  text = File.read(File.join(DIR, m[:file]))
  n = text.scan(m[:from]).size
  errors << "#{m[:rule]} (#{m[:note]}): #{m[:file]} に from が #{n} 回ある" unless n == 1
end
ids = rule_ids.uniq
(M.map { |m| m[:rule] } - ids).uniq.each { |r| errors << "変異の規則 ID が仕様にない: #{r}" }
(ids - M.map { |m| m[:rule] } - NO_MUTANT.keys).each { |r| errors << "変異がない規則 ID: #{r}（NO_MUTANT に理由を書くか、変異を足す）" }
unless errors.empty?
  warn errors
  exit 1
end
if check_only
  puts "変異 #{M.size} 件、規則 #{M.map { |m| m[:rule] }.uniq.size} 件（変異のない規則 #{NO_MUTANT.size} 件）。from はすべて 1 回だけ現れる"
  exit 0
end

tests = corpus
puts "ケース #{tests.size} 件、変異 #{mutants.size} 件"

base = Dir.mktmpdir('natsuzora-mutation')
at_exit { FileUtils.rm_rf(base) }
works = Array.new(jobs) do |i|
  w = File.join(base, "w#{i}")
  FileUtils.mkdir_p(w)
  system('cp', '-R', "#{DIR}/.", w) || abort('複製に失敗')
  ok, log = build(w)
  abort "基準のビルドに失敗\n#{log}" unless ok
  bad = failures(File.join(w, '.lake/build/bin/worker'), tests)
  abort "基準のワーカーが、期待と違う: #{bad.first(5)}" unless bad.empty?
  w
end
puts "基準のワーカーは、全件が期待どおり"

queue = Queue.new
mutants.each_with_index { |m, i| queue << [m, i] }
results = []
lock = Mutex.new
threads = works.map do |w|
  Thread.new do
    loop do
      m, i = begin queue.pop(true) rescue break end
      path = File.join(w, m[:file])
      orig = File.read(path)
      File.write(path, orig.sub(m[:from]) { m[:to] })
      ok, log = build(w)
      res =
        if !ok then { status: :build_error, detail: log.lines.grep(/error/).first(2).join }
        else
          bad = failures(File.join(w, '.lake/build/bin/worker'), tests)
          bad.empty? ? { status: :survived } : { status: :killed, detail: bad.first }
        end
      File.write(path, orig)
      lock.synchronize do
        results << m.merge(res).merge(index: i)
        puts format('%-4s %-34s %-9s %s', i + 1, m[:rule], res[:status], m[:note])
        $stdout.flush
      end
    end
  end
end
threads.each(&:join)

survivors = results.select { |r| r[:status] == :survived && r[:survives].nil? }
broken = results.select { |r| r[:status] == :build_error }
expected = results.select { |r| r[:status] == :survived && r[:survives] }
killed = results.count { |r| r[:status] == :killed }
puts "検出 #{killed} / #{results.size}、等価として許す生存 #{expected.size}、生存 #{survivors.size}、ビルドできない変異 #{broken.size}"
survivors.each { |r| puts "  生存: #{r[:rule]} #{r[:file]}: #{r[:note]}" }
broken.each { |r| puts "  ビルドできない: #{r[:rule]} #{r[:note]}\n#{r[:detail]}" }
exit(survivors.empty? && broken.empty? ? 0 : 1)
