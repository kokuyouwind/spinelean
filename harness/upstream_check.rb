#!/usr/bin/env ruby
# frozen_string_literal: true

# Spinel の upstream（matz/spinel の master）が、reports/ の下書きのバグを直したか・新しく壊したかを調べる。
# 下書きは非公開の Artifact「Spinel バグ報告の下書き」にあり、その写しの場所を環境変数 SPINEL_BUG_REPORTS に入れる（harness/report_meta.rb）。
#
#   $CRUBY harness/upstream_check.rb [--upstream-dir DIR] [--ref REF] [--previous FILE] [--no-fetch]
#
# 1. DIR（既定 build/spinel-upstream）に matz/spinel を取ってきて REF（既定 master）を checkout し、
#    前回ビルドしたコミットと違えば `make deps && make` でビルドする（固定した $SPINEL には触らない）
# 2. 次の2つを CRuby・固定した Spinel（$SPINEL）・upstream の Spinel で実行し、stdout・終了ステータス・例外クラスを比べる
#    - reports/*.md の ```ruby のコードブロック（1つずつ別のプログラムとして）。正しい答えが CRuby と違うブロック
#      （Spinel の固定長の Integer の決まりに照らすと RangeError になるはず、など）は、直前に
#      `<!-- upstream-check expect-stdout:` から `-->` までの行で正しい stdout を書く。比べる相手は CRuby の結果の stdout をそれに置き換えたもの
#    - tests/programs/*.rb（`# spinel-bug:` の回帰と、それ以外のプログラムが upstream で壊れていないか）
# 3. 結果を build/upstream-check/ の result.json（すべての実行結果）・ledger.json（Spinel バグ台帳が読む状態だけの版）・
#    summary.md に書く。--previous に前回の result.json を渡すと、状態が変わった下書き・プログラムを「前回からの変化」に並べ、
#    変わっていないものは「その状態になった版」（since）を引き継ぐ
#
# 固定したコミットの更新や matz/spinel への提出はしない（どちらも人間が判断する。CLAUDE.md）。
# 意味論（Lean）は Spinel の版によらないので実行しない。

require "optparse"
require "time"
require "etc"
require_relative "runners"
require_relative "report_meta"

# 実行環境のロケールが C でも、下書き・前回の結果・プログラムの出力を UTF-8 として読む
Encoding.default_external = Encoding::UTF_8

UPSTREAM_URL = "https://github.com/matz/spinel.git"
OUT = File.join(ROOT, "build", "upstream-check")
RUN_TIMEOUT = 60

opts = { dir: File.join(ROOT, "build", "spinel-upstream"), ref: "master", previous: nil, fetch: true }
OptionParser.new do |o|
  o.on("--upstream-dir DIR") { opts[:dir] = File.expand_path(it) }
  o.on("--ref REF") { opts[:ref] = it }
  o.on("--previous FILE") { opts[:previous] = it }
  o.on("--no-fetch") { opts[:fetch] = false }
end.parse!

def sh!(*cmd, chdir:, log: nil)
  ok = log ? system(*cmd, chdir:, out: log, err: log) : system(*cmd, chdir:)
  abort "失敗: #{cmd.join(' ')}（#{log || chdir}）" unless ok
end

# upstream を取ってきてビルドする。ビルド済みのコミットと同じなら何もしない（何度流しても同じ状態になる）
def build_upstream(dir, ref, fetch)
  sh!("git", "clone", "-q", UPSTREAM_URL, dir, chdir: ROOT) unless File.directory?(File.join(dir, ".git"))
  if fetch
    sh!("git", "fetch", "-q", "origin", ref, chdir: dir)
    sh!("git", "checkout", "-q", "--detach", "FETCH_HEAD", chdir: dir)
  end
  head = `git -C #{dir} rev-parse HEAD`.strip
  stamp = File.join(dir, ".upstream-check-built")
  unless File.exist?(stamp) && File.read(stamp).strip == head
    log = File.join(OUT, "build.log")
    FileUtils.rm_f(stamp)
    sh!("make", "deps", chdir: dir, log:)
    sh!("make", "-j#{Etc.nprocessors}", chdir: dir, log:)
    File.write(stamp, head)
  end
  File.join(dir, "bin", "spinel")
end

def version(spinel) = `#{spinel} --version`.strip

# 下書きごとの束と優先度（下書きの先頭の行。harness/report_meta.rb）
def bundles = ReportMeta.load.transform_values { _1.slice(:bundle, :priority) }

Run = Struct.new(:cruby, :pinned, :upstream) do
  def pinned_diff? = pinned != cruby
  def upstream_diff? = upstream != cruby
end


# 入力は、`# argv:`・`# input:` の行（program_input.rb）があれば最初の行のもの
def run3(src, upstream)
  dir = File.join(OUT, "bin")
  input = ProgramInput.lines(src).first
  # コンパイルの失敗は種類だけ残す（メッセージには /tmp の C ファイルの名前が入り、毎回変わる）
  r = ->(res) { res.to_h.transform_keys(&:to_s).tap { it["exc"] = "SpinelCompileError" if it["exc"].to_s.start_with?("SpinelCompileError") } }
  Run.new(r[run_cruby(src, input:, timeout: RUN_TIMEOUT)],
          r[run_spinel(src, File.join(dir, "pinned"), input:, timeout: RUN_TIMEOUT)],
          r[run_spinel(src, File.join(dir, "upstream"), input:, timeout: RUN_TIMEOUT, spinel: upstream)])
end

# 下書きの状態: 固定版で CRuby と違ったブロックが、upstream でいくつ CRuby と一致するようになったか
#   fixed         違ったブロックがすべて一致した
#   partly-fixed  一部だけ一致した
#   changed       まだ違うが、upstream の結果が固定版と変わった
#   still         固定版と同じ違い
#   no-repro      固定版でも CRuby と違うブロックがない（コード片が単独で動かないなど。人が見る）
#   broken        固定版で一致していたブロックが upstream で違う（下書きの中の「一致する例」が壊れた）
def report_status(runs)
  return "broken" if runs.any? { !it.pinned_diff? && it.upstream_diff? }
  bad = runs.select(&:pinned_diff?)
  return "no-repro" if bad.empty?
  fixed = bad.count { !it.upstream_diff? }
  return "fixed" if fixed == bad.size
  return "partly-fixed" if fixed.positive?
  bad.any? { it.upstream != it.pinned } ? "changed" : "still"
end

# tests/programs の状態（注釈は compare.rb と同じ）
#   fixed      CRuby と違っていた（spinel-bug・known-diff・spinel-refuses など）のが upstream で一致した
#   regressed  固定版で CRuby と一致していたのが upstream で違う
#   changed    固定版でも upstream でも違い、違い方が変わった
#   same       それ以外（固定版と upstream で CRuby との一致・不一致が同じで、結果も同じ）
def program_status(run)
  return "regressed" if !run.pinned_diff? && run.upstream_diff?
  return "fixed" if run.pinned_diff? && !run.upstream_diff?
  return "changed" if run.pinned_diff? && run.upstream != run.pinned
  "same"
end

# 順番を保ったまま、CPU の数だけ並べて実行する（実行ファイルの名前は src ごとに違うのでぶつからない）
def pmap(xs, &blk)
  q = Queue.new
  xs.each_with_index { |x, i| q << [x, i] }
  q.close
  out = Array.new(xs.size)
  Array.new(Etc.nprocessors) { Thread.new { while (x, i = q.pop) do out[i] = blk.(x) end } }.each(&:join)
  out
end

def annotation_of(src)
  File.foreach(src, encoding: "UTF-8").first(10).filter_map { it[/\A#\s*(spinel-bug|known-diff|spinel-refuses|lean-out-of-model):\s*(\S+)/] && "#{$1}: #{$2}" }.first
end

FileUtils.mkdir_p(File.join(OUT, "bin", "pinned"))
FileUtils.mkdir_p(File.join(OUT, "bin", "upstream"))
FileUtils.mkdir_p(File.join(OUT, "snippets"))
upstream = build_upstream(opts[:dir], opts[:ref], opts[:fetch])
meta = bundles

reports = pmap(Dir[File.join(ReportMeta.dir!, "2*.md")].sort) do |md|
  name = File.basename(md, ".md")
  blocks = File.read(md, encoding: "UTF-8").scan(/(?:^<!-- upstream-check expect-stdout:\n(.*?)^-->\n)?^```ruby\n(.*?)^```/m)
  runs = blocks.each_with_index.map do |(expect, code), i|
    src = File.join(OUT, "snippets", "#{name.tr('-', '_')}_#{i}.rb")
    File.write(src, code)
    run3(src, upstream).tap { it.cruby = it.cruby.merge("stdout" => expect) if expect }
  end
  { name:, **meta.fetch(name, {}), status: report_status(runs), blocks: runs.map(&:to_h) }
end

programs = pmap(Dir[File.join(ROOT, "tests", "programs", "*.rb")].sort) do |src|
  run = run3(src, upstream)
  { name: File.basename(src), annotation: annotation_of(src), status: program_status(run), run: run.to_h }
end

# 前回の結果があれば、状態が変わったものを並べ、変わっていないものは「その状態になった版」（since）を引き継ぐ
prev = opts[:previous] && File.exist?(opts[:previous]) ? JSON.parse(File.read(opts[:previous]), symbolize_names: true) : nil
upstream_version = version(upstream)
before = prev ? (prev[:reports] + prev[:programs]).to_h { [it[:name], it] } : {}
changes = []
(reports + programs).each do |x|
  b = before[x[:name]]
  x[:since] = (b[:since] if b && b[:status] == x[:status]) || upstream_version
  changes << "#{x[:name]}: #{b ? b[:status] : '(新規)'} → #{x[:status]}" if prev && b&.dig(:status) != x[:status]
end

# 実行の出力には正しくない UTF-8 のバイト列もある（putc で文字の途中までを出すなど）。状態は比べ終わっているので、
# JSON に書くときだけ、そのような文字列を置き換え文字で埋める
def json_safe(x)
  case x
  when Hash then x.transform_values { json_safe(it) }
  when Array then x.map { json_safe(it) }
  when String then x.valid_encoding? ? x : x.scrub("\uFFFD")
  else x
  end
end

result = { checked_at: Time.now.utc.iso8601, cruby: `#{CRUBY} -v`.strip, pinned: version(SPINEL), upstream: upstream_version,
           reports:, programs: }
File.write(File.join(OUT, "result.json"), JSON.pretty_generate(json_safe(result)))
# Spinel バグ台帳（Artifact）が読む小さな版。実行の中身は入れない
File.write(File.join(OUT, "ledger.json"), JSON.pretty_generate(
  { checked_at: result[:checked_at], pinned: result[:pinned], upstream: upstream_version,
    reports: reports.to_h { [it[:name], it.slice(:status, :since, :bundle, :priority)] },
    programs: programs.reject { it[:status] == "same" }.to_h { [it[:name], it.slice(:status, :since, :annotation)] } }
))

def tally(xs) = xs.map { it[:status] }.tally.sort.map { |k, v| "#{v} #{k}" }.join(", ")

lines = []
lines << "# Spinel upstream チェック（#{result[:checked_at]}）"
lines << ""
lines << "- 固定版: #{result[:pinned]}"
lines << "- upstream: #{result[:upstream]}"
lines << "- 基準: #{result[:cruby]}"
lines << "- 下書き #{reports.size} 件: #{tally(reports)}"
lines << "- tests/programs #{programs.size} 本: #{tally(programs)}"
lines << ""
if prev
  lines << "## 前回（#{prev[:upstream]}）からの変化: #{changes.size} 件"
  lines.concat(changes.map { "- #{it}" })
  lines << ""
end
%w[fixed partly-fixed changed broken no-repro].each do |st|
  xs = reports.select { it[:status] == st }
  next if xs.empty?
  lines << "## 下書き: #{st}（#{xs.size}）"
  xs.each { lines << "- #{it[:name]}#{it[:bundle] && " (#{it[:bundle]}・#{it[:priority]})"}" }
  lines << ""
end
%w[fixed regressed changed].each do |st|
  xs = programs.select { it[:status] == st }
  next if xs.empty?
  lines << "## tests/programs: #{st}（#{xs.size}）"
  xs.each do |x|
    lines << "- #{x[:name]}#{x[:annotation] && " (#{x[:annotation]})"}"
    next unless st == "regressed"
    lines << "  - cruby: #{x[:run][:cruby].inspect}"
    lines << "  - upstream: #{x[:run][:upstream].inspect}"
  end
  lines << ""
end
File.write(File.join(OUT, "summary.md"), lines.join("\n"))
puts lines
puts "upstream-check: #{reports.count { it[:status] == 'fixed' }}/#{reports.size} reports fixed, " \
     "#{programs.count { it[:status] == 'regressed' }} programs regressed" \
     "#{prev ? ", #{changes.size} changes since previous" : ''}"
