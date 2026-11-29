#!/usr/bin/env ruby
# frozen_string_literal: true

# corpus/*.rb を CRuby・Spinel・Lean の意味論（CRuby モード / Spinel モード）で実行し、
# stdout / 終了ステータス / 例外クラスを比較する（3者比較）。
#
# 比較するのは次の3組:
#   - CRuby  vs Lean(cruby)  … 常に一致しなければならない
#   - Spinel vs Lean(spinel) … 常に一致しなければならない
#       ただし `# lean-out-of-model: spinel` 注釈つきは、Lean が LeanOutOfModel を返すことを期待する
#   - CRuby  vs Spinel       … `# known-diff: <理由>` 注釈つきは差分を期待する
#
# 注釈どおりにならなかったもの（期待した差分が消えた）は STALE で失敗にする。

require "open3"
require "fileutils"
require "json"
require_relative "ast"

ROOT = File.expand_path("..", __dir__)
BUILD = File.join(ROOT, "build", "harness")
CRUBY = ENV.fetch("CRUBY") { abort "CRUBY が未設定" }
SPINEL = ENV.fetch("SPINEL") { abort "SPINEL が未設定" }
LEAN_SEM = File.join(ROOT, "lean", ".lake", "build", "bin", "spinel-sem")
abort "#{LEAN_SEM} がありません（cd lean && lake build）" unless File.executable?(LEAN_SEM)

Result = Struct.new(:stdout, :status, :exc, keyword_init: true) do
  def show = "exit=#{status} exc=#{exc.inspect} stdout=#{stdout.inspect}"
end

def exception_class(stderr)
  line = stderr.lines.first.to_s
  line[/\(([A-Z]\w*(?:::\w+)*)\)\s*\z/, 1]
end

def run(cmd, stdin_data: "")
  out, err, st = Open3.capture3(*cmd, stdin_data: stdin_data)
  Result.new(stdout: out, status: st.exitstatus, exc: exception_class(err))
end

def run_cruby(src) = run([CRUBY, src])

def run_spinel(src)
  exe = File.join(BUILD, File.basename(src, ".rb"))
  _, err, st = Open3.capture3(SPINEL, src, "-o", exe)
  return Result.new(stdout: "", status: -1, exc: "SpinelCompileError: #{err.lines.last}") unless st.success?
  run([exe])
end

def run_lean(json, mode) = run([LEAN_SEM, mode], stdin_data: json)

def annotation(src, key)
  File.foreach(src, encoding: "UTF-8").first(10).filter_map { |l| l[/\A#\s*#{key}:\s*(\S+)/, 1] }.first
end

FileUtils.mkdir_p(BUILD)
files = ARGV.empty? ? Dir[File.join(ROOT, "corpus", "*.rb")].sort : ARGV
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

  c = run_cruby(src)
  s = run_spinel(src)
  lc = run_lean(json, "cruby")
  ls = run_lean(json, "spinel")
  known = annotation(src, "known-diff")
  out_of_model = annotation(src, "lean-out-of-model") == "spinel"

  checks = []
  checks << ["cruby=lean", lc.to_h == c.to_h ? "OK" : "MISMATCH"]
  checks << ["spinel=lean",
             if out_of_model then ls.exc == "LeanOutOfModel" ? "OUT-OF-MODEL" : "STALE"
             else ls.to_h == s.to_h ? "OK" : "MISMATCH"
             end]
  same = c.to_h == s.to_h
  checks << ["cruby=spinel",
             if same && known then "STALE"
             elsif same then "OK"
             elsif known then "KNOWN"
             else "MISMATCH"
             end]

  bad = checks.any? { |_, t| %w[MISMATCH STALE].include?(t) }
  tag = bad ? "FAIL" : "PASS"
  failed ||= bad
  counts[tag] += 1
  checks.each { |pair, t| counts["#{pair} #{t}"] += 1 }

  notes = [known && "known-diff: #{known}", out_of_model && "lean-out-of-model: spinel"].select(&:itself)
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
