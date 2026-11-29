# frozen_string_literal: true

# CRuby・Spinel・Lean の意味論（spinel-sem）でプログラムを実行する共通部分。
# 比較するのは stdout / 終了ステータス / 例外クラス。

require "open3"
require "fileutils"
require "json"
require_relative "ast"

ROOT = File.expand_path("..", __dir__)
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

def run_spinel(src, build_dir)
  exe = File.join(build_dir, File.basename(src, ".rb"))
  _, err, st = Open3.capture3(SPINEL, src, "-o", exe)
  return Result.new(stdout: "", status: -1, exc: "SpinelCompileError: #{err.lines.last}") unless st.success?
  run([exe])
end

def run_lean(json, mode) = run([LEAN_SEM, mode], stdin_data: json)

