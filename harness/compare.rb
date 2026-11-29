#!/usr/bin/env ruby
# frozen_string_literal: true

# CRuby と Spinel で corpus/*.rb を実行し、stdout / 終了ステータス / 例外クラスを比較する。
#
# 先頭付近のコメント `# known-diff: <理由>` が付いたファイルは「既知の差分」として扱う:
#   - 差分あり → KNOWN（make check は通る）
#   - 差分なし → STALE（注釈が不要になったので失敗にする）
# 注釈なしで差分があれば MISMATCH で失敗。

require "open3"
require "fileutils"
require "tmpdir"

ROOT = File.expand_path("..", __dir__)
BUILD = File.join(ROOT, "build", "harness")
CRUBY = ENV.fetch("CRUBY") { abort "CRUBY が未設定" }
SPINEL = ENV.fetch("SPINEL") { abort "SPINEL が未設定" }
TIMEOUT = 30

Result = Struct.new(:stdout, :status, :exc, keyword_init: true)

def exception_class(stderr)
  line = stderr.lines.first.to_s
  line[/\(([A-Z]\w*(?:::\w+)*)\)\s*\z/, 1]
end

def run(cmd)
  out, err, st = Open3.capture3(*cmd)
  Result.new(stdout: out, status: st.exitstatus, exc: exception_class(err))
end

def run_cruby(src) = run([CRUBY, src])

def run_spinel(src)
  exe = File.join(BUILD, File.basename(src, ".rb"))
  _, err, st = Open3.capture3(SPINEL, src, "-o", exe)
  return Result.new(stdout: "", status: -1, exc: "SpinelCompileError: #{err.lines.last}") unless st.success?
  run([exe])
end

def known_diff(src)
  File.foreach(src, encoding: "UTF-8").first(10).filter_map { |l| l[/\A#\s*known-diff:\s*(\S+)/, 1] }.first
end

FileUtils.mkdir_p(BUILD)
files = ARGV.empty? ? Dir[File.join(ROOT, "corpus", "*.rb")].sort : ARGV
counts = Hash.new(0)

files.each do |src|
  name = File.basename(src)
  c = run_cruby(src)
  s = run_spinel(src)
  same = c.to_h == s.to_h
  known = known_diff(src)
  tag =
    if same && known then "STALE"
    elsif same then "OK"
    elsif known then "KNOWN"
    else "MISMATCH"
    end
  counts[tag] += 1
  puts format("%-9s %s%s", tag, name, known ? "  (#{known})" : "")
  next if tag == "OK"

  puts "    cruby : exit=#{c.status} exc=#{c.exc.inspect} stdout=#{c.stdout.inspect}"
  puts "    spinel: exit=#{s.status} exc=#{s.exc.inspect} stdout=#{s.stdout.inspect}"
end

puts "harness: #{counts['OK']} ok, #{counts['KNOWN']} known-diff, " \
     "#{counts['MISMATCH']} mismatch, #{counts['STALE']} stale (#{files.size} files)"
exit(counts["MISMATCH"].zero? && counts["STALE"].zero? ? 0 : 1)
