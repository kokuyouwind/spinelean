#!/usr/bin/env ruby
# frozen_string_literal: true

# tests/programs/*.rb を CRuby・Spinel・Lean の意味論（CRuby モード / Spinel モード）で実行し、
# stdout / 終了ステータス / 例外クラスを比較する（CRuby・Spinel・意味論の差分テスト）。
#
# 比較するのは次の3組:
#   - CRuby  vs Lean(cruby)  … 常に一致しなければならない
#       ただし `# lean-out-of-model: cruby` 注釈つきは、Lean が LeanOutOfModel を返すことを期待する（CRuby の結果が環境で変わるもの。
#       例: 等しい組のある `sort { }`。docs/decisions/2026-12-22-sort-enumerator-rest.md）
#   - Spinel vs Lean(spinel) … 常に一致しなければならない
#       ただし `# lean-out-of-model: spinel` 注釈つきは、Lean が LeanOutOfModel を返すことを期待する
#   - CRuby  vs Spinel       … `# known-diff: <理由>` 注釈つきは差分を期待する
#   - `# spinel-bug: <reports/ の下書き>` 注釈つきは、Spinel が Lean(spinel) とも CRuby とも違うことを期待する
#     （見つけた Spinel のバグの回帰用。直ったら STALE になる）
#   - `# spinel-refuses: <理由>` 注釈つきは、Spinel がコンパイルを断る（または実行時に NoMethodError・NotImplementedError で落ちる）ことを期待する（spinelean の Ruby の外。
#     CRuby と Lean(cruby) の一致だけを見る。例: ブロックを使う再帰のメソッド。docs/decisions/2026-11-30-yield.md）
#
# `# argv: 3 -x 'a b'` か `# input: {"stdin": "a\n"}` の行があるプログラムは、行ごとに1回ずつ、その入力で動かして比べる（harness/program_input.rb）。
# ほかの注釈は、どの入力にも同じようにかかる
#
# 注釈どおりにならなかったもの（期待した差分が消えた）は STALE で失敗にする。

require "etc"
require_relative "runners"

BUILD = File.join(ROOT, "build", "harness")
# 1つのプログラムが止まらなくても全体が止まらないように、実行に時間切れをつける（秒。時間切れは exc = "Timeout" になり、
# 3つの組のどれかが MISMATCH になって失敗する）。重いプログラムで足りなければ環境変数で延ばす
RUN_TIMEOUT = Integer(ENV.fetch("COMPARE_RUN_TIMEOUT", "120"))
LEAN_TIMEOUT = Integer(ENV.fetch("COMPARE_LEAN_TIMEOUT", "600"))

def annotation(src, key)
  File.foreach(src, encoding: "UTF-8").first(10).filter_map { |l| l[/\A#\s*#{key}:\s*(\S+)/, 1] }.first
end

# `# lean-out-of-model:` の後の、対象外で止まるモード（cruby・spinel。両方なら空白で区切る）
def stopped_modes(src)
  File.foreach(src, encoding: "UTF-8").first(10).filter_map { |l| l[/\A#\s*lean-out-of-model:\s*(.+)/, 1] }.first.to_s.split.take_while { %w[cruby spinel].include?(_1) }
end

FileUtils.mkdir_p(BUILD)
files = ARGV.empty? ? Dir[File.join(ROOT, "tests", "programs", "*.rb")].sort : ARGV
counts = Hash.new(0)
failed = false

# 1つのプログラムの比較。出力は文字列で返し、順番を保って後でまとめて出す（並列に流すため）。
# 返す値は { out:, tags:, bad: }（tags は [組, 判定] の列）
def check_one(src, prog, input)
  name = [File.basename(src), *(input.label unless input.none?)].join(" ")
  c = run_cruby(src, input:, timeout: RUN_TIMEOUT)
  s = run_spinel(src, BUILD, input:, timeout: RUN_TIMEOUT)
  lc = run_lean_input(prog, input, "cruby", timeout: LEAN_TIMEOUT)
  ls = run_lean_input(prog, input, "spinel", timeout: LEAN_TIMEOUT)
  known = annotation(src, "known-diff")
  out_of_model = stopped_modes(src)
  bug = annotation(src, "spinel-bug")
  refuses = annotation(src, "spinel-refuses")
  # 断る = コンパイルの失敗、または実行時に NoMethodError（Enumerator に生えていない reverse_each・uniq など）か
  # NotImplementedError（未実装のメソッド）で落ちること。新しい Spinel は後者になるものがある。どちらも「Spinel がそのプログラムを動かせない」
  refused = s.exc.to_s.start_with?("SpinelCompileError") || %w[NoMethodError NotImplementedError].include?(s.exc)

  # 対象外で止まるはずのもの。止まる前の出力は同じ。2つの列で動かしたものは、最後まで動いたほうの結果も合うかを見る
  stopped = lambda do |mode, want|
    leans = run_lean_draws(prog, input, mode, timeout: LEAN_TIMEOUT)
    next "STALE" if leans.none?(&:stopped?)

    leans.all? { _1.agrees?(want) } ? "OUT-OF-MODEL" : "MISMATCH"
  end

  checks = []
  checks << ["cruby=lean",
             if out_of_model.include?("cruby") then stopped.("cruby", c)
             else lc.to_h == c.to_h ? "OK" : "MISMATCH"
             end]
  checks << ["spinel=lean",
             if refuses then refused ? "REFUSED" : "STALE"
             elsif out_of_model.include?("spinel") then stopped.("spinel", s)
             elsif bug then ls.to_h == s.to_h ? "STALE" : "SPINEL-BUG"
             else ls.to_h == s.to_h ? "OK" : "MISMATCH"
             end]
  same = c.to_h == s.to_h
  checks << ["cruby=spinel",
             if refuses then refused ? "REFUSED" : "STALE"
             elsif same && (known || bug) then "STALE"
             elsif bug then "SPINEL-BUG"
             elsif same then "OK"
             elsif known then "KNOWN"
             else "MISMATCH"
             end]

  bad = checks.any? { |_, t| %w[MISMATCH STALE].include?(t) }
  notes = [known && "known-diff: #{known}", (out_of_model.any? && "lean-out-of-model: #{out_of_model.join(" ")}"), bug && "spinel-bug: #{bug}",
           refuses && "spinel-refuses: #{refuses}"].select(&:itself)
  out = +format("%-11s %-28s %s%s\n", bad ? "FAIL" : "PASS", name, checks.map { |p, t| "#{p}:#{t}" }.join(" "),
                notes.empty? ? "" : "  (#{notes.join(', ')})")
  if bad
    out << "    cruby        : #{c.show}\n    spinel       : #{s.show}\n" \
           "    lean(cruby)  : #{lc.show}\n    lean(spinel) : #{ls.show}\n"
  end
  { out:, tags: checks, bad: }
end

# 先に Prism で読む（読めないものはここで報告して飛ばす）。実行は JOBS 本の並列（既定は CPU の数）で、出力は元の順に出す
jobs = []
files.each do |src|
  jobs << [src, SpinelAst.program(RequiredFiles.read(src), src)]
rescue SpinelAst::Unsupported => e
  jobs << [src, nil, format("%-11s %s  (%s)\n", "UNSUPPORTED", File.basename(src), e.message)]
end

results = Array.new(jobs.size)
queue = Queue.new
jobs.each_index { |i| queue << i }
workers = Array.new([Integer(ENV.fetch("JOBS", Etc.nprocessors.to_s)), 1].max) do
  Thread.new do
    loop do
      i = queue.pop(true) rescue break
      src, prog, unsupported = jobs[i]
      # 入力だけが違う実行は、同じ実行ファイルを使うので並べない
      # 処理系の名前を決めた入力は、CRuby と Spinel では動かせないので比べない（証明の例だけが使う）
      results[i] = unsupported ? [{ out: unsupported, unsupported: true }] : ProgramInput.lines(src).reject(&:ruby).map { check_one(src, prog, _1) }
    end
  end
end
workers.each(&:join)

results.flatten.each do |r|
  print r[:out]
  if r[:unsupported]
    counts["UNSUPPORTED"] += 1
    failed = true
    next
  end
  failed ||= r[:bad]
  counts[r[:bad] ? "FAIL" : "PASS"] += 1
  r[:tags].each { |pair, t| counts["#{pair} #{t}"] += 1 }
end

pairs = %w[cruby=lean spinel=lean cruby=spinel].map do |p|
  tags = counts.keys.select { |k| k.start_with?("#{p} ") }.sort.map { |k| "#{counts[k]} #{k.split(' ', 2)[1].downcase}" }
  "#{p}: #{tags.join(', ')}"
end
puts "harness: #{counts['PASS']} pass, #{counts['FAIL']} fail, #{counts['UNSUPPORTED']} unsupported " \
     "(#{files.size} files) | #{pairs.join(' | ')}"
exit(failed ? 1 : 0)
