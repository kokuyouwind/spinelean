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
# Spinel がコンパイルしたプログラムを動かすときの仮想メモリの上限（バイト。既定は 4 GiB）
SPINEL_RUN_MEM = Integer(ENV.fetch("SPINEL_RUN_MEM", (4 * 1024**3).to_s))

Result = Struct.new(:stdout, :status, :exc, keyword_init: true) do
  def show = "exit=#{status} exc=#{exc.inspect} stdout=#{stdout.inspect}"
end

def exception_class(stderr)
  line = stderr.lines.first.to_s
  line[/\(([A-Z]\w*(?:::\w+)*)\)\s*\z/, 1]
end

# timeout（秒）を渡すと coreutils の timeout で包む。時間切れは exc = "Timeout"
# mem（バイト）を渡すと、仮想メモリの大きさをそこまでに制限する（段階103: 終わりのない列を配列にしようとする Spinel のプログラムが
# 環境のメモリを使い切らないように。reports/2026-12-04-arith-seq-array.md）
def run(cmd, stdin_data: "", timeout: nil, mem: nil)
  cmd = ["timeout", "-k", "2", timeout.to_s, *cmd] if timeout
  opts = mem ? { rlimit_as: mem } : {}
  out, err, st = Open3.capture3(*cmd, stdin_data: stdin_data, **opts)
  if timeout && [124, 137].include?(st.exitstatus)
    return Result.new(stdout: out, status: st.exitstatus, exc: "Timeout")
  end
  Result.new(stdout: out, status: st.exitstatus, exc: exception_class(err))
end

def run_cruby(src, timeout: nil) = run([CRUBY, src], timeout:)

# timeout を渡すと、コンパイルにも同じ時間切れをつける（コンパイルの時間切れは exc = "Timeout"）
# spinel: で別の Spinel（harness/upstream_check.rb の upstream のビルド）を使える
def run_spinel(src, build_dir, timeout: nil, spinel: SPINEL)
  exe = File.join(build_dir, File.basename(src, ".rb"))
  cmd = [spinel, src, "-o", exe]
  cmd = ["timeout", "-k", "2", timeout.to_s, *cmd] if timeout
  _, err, st = Open3.capture3(*cmd)
  return Result.new(stdout: "", status: st.exitstatus, exc: "Timeout") if timeout && [124, 137].include?(st.exitstatus)
  return Result.new(stdout: "", status: -1, exc: "SpinelCompileError: #{err.lines.last}") unless st.success?
  run([exe], timeout:, mem: SPINEL_RUN_MEM)
end

def run_lean(json, mode, timeout: nil)
  abort "#{LEAN_SEM} がありません（cd lean && lake build）" unless File.executable?(LEAN_SEM)
  run([LEAN_SEM, mode], stdin_data: json, timeout:)
end

