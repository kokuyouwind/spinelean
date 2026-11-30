#!/usr/bin/env ruby
# frozen_string_literal: true

# DSL の例から生成したプログラム（`spinel-sem gen`）を検査する。
#
# 1. 文字列化の検査（証明の外を埋める）: 生成した Ruby ソースを Prism で再パースし、
#    Lean が生成した AST と一致するか
# 2. 4者比較: モデルの値（RecFn.denote / GenFn.denote）・Lean の意味論・CRuby・Spinel
#    - CRuby と Lean(cruby) は常にモデルの値を出して正常終了すること
#      （CodegenCorrect / GenCodegenCorrect の m = cruby に対応）
#    - 入力と途中の値が int64 に収まる例（in_range）では、Spinel と Lean(spinel) もモデルの値を出すこと
#      （m = spinel に対応。RecFn は Ruby と同じ順で評価する InRangeLazy で判定する）
#    - 収まらない例では、Spinel と Lean(spinel) が一致すること（OUT-OF-RANGE と表示）。
#      リテラルと入力が int64 に収まる例（range_error）では、さらに両方が
#      何も出力せずに RangeError で止まること（CodegenExact / GenCodegenExact に対応）
#
# 生成したソースは build/gen/ に書き出す。

require_relative "runners"

GEN = File.join(ROOT, "build", "gen")
FileUtils.mkdir_p(GEN)

out, err, st = Open3.capture3(LEAN_SEM, "gen")
abort "spinel-sem gen が失敗しました: #{err}" unless st.success?
cases = JSON.parse(out)

counts = Hash.new(0)
failed = false

cases.each do |c|
  src = File.join(GEN, "#{c['file']}.rb")
  File.write(src, c["source"])
  problems = []
  problems << "WF（よい形の条件）が成り立たない" unless c["wf"]
  problems << "モデルが深さの上限内で値を持たない" if c["model_stdout"].nil?

  begin
    reparsed = JSON.parse(JSON.generate(SpinelAst.program(c["source"], src)))
    problems << "Prism で再パースした AST が生成した AST と一致しない" unless reparsed == c["ast"]
  rescue SpinelAst::Unsupported => e
    problems << "再パースできない: #{e.message}"
  end

  json = JSON.generate(c["ast"])
  model = Result.new(stdout: c["model_stdout"], status: 0, exc: nil)
  r = {
    "cruby" => run_cruby(src),
    "lean(cruby)" => run_lean(json, "cruby"),
    "spinel" => run_spinel(src, GEN),
    "lean(spinel)" => run_lean(json, "spinel"),
  }

  %w[cruby lean(cruby)].each { |k| problems << "#{k} がモデルと違う" unless r[k].to_h == model.to_h }
  if c["in_range"]
    %w[spinel lean(spinel)].each { |k| problems << "#{k} がモデルと違う" unless r[k].to_h == model.to_h }
  else
    problems << "spinel と lean(spinel) が違う" unless r["spinel"].to_h == r["lean(spinel)"].to_h
    # GenCodegenRangeErrorSpinel の前提を満たす例: 何も出力せずに RangeError で止まること
    if c["range_error"]
      %w[spinel lean(spinel)].each do |k|
        ok = r[k].exc == "RangeError" && r[k].stdout == ""
        problems << "#{k} が「出力なしで RangeError」にならない" unless ok
      end
    end
  end

  tag = problems.empty? ? "PASS" : "FAIL"
  failed ||= !problems.empty?
  counts[tag] += 1
  counts["out-of-range"] += 1 unless c["in_range"]
  counts["range-error"] += 1 if c["range_error"]
  note = c["in_range"] ? "" : "  (OUT-OF-RANGE: spinel=#{r['spinel'].exc}#{c['range_error'] ? ', theorem' : ''})"
  puts format("%-5s %-18s reparse:%s model=cruby=lean%s", tag, c["file"],
              problems.any? { _1.include?("再パース") } ? "NG" : "OK",
              c["in_range"] ? "=spinel" : "", ) + note
  next if problems.empty?

  problems.each { |p| puts "    ! #{p}" }
  puts "    model        : #{model.show}"
  r.each { |k, v| puts format("    %-13s: %s", k, v.show) }
end

puts "gen-check: #{counts['PASS']} pass, #{counts['FAIL']} fail, " \
     "#{counts['out-of-range']} out-of-range (#{counts['range-error']} by RangeError theorem) " \
     "(#{cases.size} generated)"
exit(failed ? 1 : 0)
