#!/usr/bin/env ruby
# frozen_string_literal: true

# tests/programs/*.rb を CRuby・Spinel・Lean の意味論（CRuby モード / Spinel モード）で実行し、
# stdout / 終了ステータス / 例外クラスを比較する（CRuby・Spinel・意味論の差分テスト）。
#
# 比較するのは次の3組:
#   - CRuby  vs Lean(cruby)  … 常に一致しなければならない
#   - Spinel vs Lean(spinel) … 常に一致しなければならない
#       ただし `# lean-out-of-model: spinel` 注釈つきは、Lean が LeanOutOfModel を返すことを期待する
#   - CRuby  vs Spinel       … `# known-diff: <理由>` 注釈つきは差分を期待する
#   - `# spinel-bug: <reports/ の下書き>` 注釈つきは、Spinel が Lean(spinel) とも CRuby とも違うことを期待する
#     （見つけた Spinel のバグの回帰用。直ったら STALE になる）
#   - `# spinel-refuses: <理由>` 注釈つきは、Spinel がコンパイルを断ることを期待する（spinelean の Ruby の外。
#     CRuby と Lean(cruby) の一致だけを見る。例: ブロックを使う再帰のメソッド。docs/decisions/2026-11-30-yield.md）
#
# 注釈どおりにならなかったもの（期待した差分が消えた）は STALE で失敗にする。

require_relative "runners"

BUILD = File.join(ROOT, "build", "harness")
# 段階80: 1つのプログラムが止まらなくても全体が止まらないように、実行に時間切れをつける（秒。時間切れは exc = "Timeout" になり、
# 3つの組のどれかが MISMATCH になって失敗する）。重いプログラムで足りなければ環境変数で延ばす
RUN_TIMEOUT = Integer(ENV.fetch("COMPARE_RUN_TIMEOUT", "120"))
LEAN_TIMEOUT = Integer(ENV.fetch("COMPARE_LEAN_TIMEOUT", "600"))

def annotation(src, key)
  File.foreach(src, encoding: "UTF-8").first(10).filter_map { |l| l[/\A#\s*#{key}:\s*(\S+)/, 1] }.first
end

FileUtils.mkdir_p(BUILD)
files = ARGV.empty? ? Dir[File.join(ROOT, "tests", "programs", "*.rb")].sort : ARGV
counts = Hash.new(0)
failed = false

files.each do |src|
  name = File.basename(src)
  begin
    json = JSON.generate(SpinelAst.program(File.read(src), src))
  rescue SpinelAst::Unsupported => e
    puts format("%-11s %s  (%s)", "UNSUPPORTED", name, e.message)
    counts["UNSUPPORTED"] += 1
    failed = true
    next
  end

  c = run_cruby(src, timeout: RUN_TIMEOUT)
  s = run_spinel(src, BUILD, timeout: RUN_TIMEOUT)
  lc = run_lean(json, "cruby", timeout: LEAN_TIMEOUT)
  ls = run_lean(json, "spinel", timeout: LEAN_TIMEOUT)
  known = annotation(src, "known-diff")
  out_of_model = annotation(src, "lean-out-of-model") == "spinel"
  bug = annotation(src, "spinel-bug")
  refuses = annotation(src, "spinel-refuses")
  refused = s.exc.to_s.start_with?("SpinelCompileError")

  checks = []
  checks << ["cruby=lean", lc.to_h == c.to_h ? "OK" : "MISMATCH"]
  checks << ["spinel=lean",
             if refuses then refused ? "REFUSED" : "STALE"
             elsif out_of_model then ls.exc == "LeanOutOfModel" ? "OUT-OF-MODEL" : "STALE"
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
  tag = bad ? "FAIL" : "PASS"
  failed ||= bad
  counts[tag] += 1
  checks.each { |pair, t| counts["#{pair} #{t}"] += 1 }

  notes = [known && "known-diff: #{known}", out_of_model && "lean-out-of-model: spinel", bug && "spinel-bug: #{bug}",
           refuses && "spinel-refuses: #{refuses}"].select(&:itself)
  puts format("%-11s %-28s %s%s", tag, name, checks.map { |p, t| "#{p}:#{t}" }.join(" "),
              notes.empty? ? "" : "  (#{notes.join(', ')})")
  next unless bad

  puts "    cruby        : #{c.show}"
  puts "    spinel       : #{s.show}"
  puts "    lean(cruby)  : #{lc.show}"
  puts "    lean(spinel) : #{ls.show}"
end

pairs = %w[cruby=lean spinel=lean cruby=spinel].map do |p|
  tags = counts.keys.select { |k| k.start_with?("#{p} ") }.sort.map { |k| "#{counts[k]} #{k.split(' ', 2)[1].downcase}" }
  "#{p}: #{tags.join(', ')}"
end
puts "harness: #{counts['PASS']} pass, #{counts['FAIL']} fail, #{counts['UNSUPPORTED']} unsupported " \
     "(#{files.size} files) | #{pairs.join(' | ')}"
exit(failed ? 1 : 0)
