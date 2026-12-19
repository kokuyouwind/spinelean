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
# 外のリポジトリでは bin/spinelean が SPINELEAN_SEM に Lake の依存の spinel-sem を入れる（docs/decisions/2026-12-16-gem.md）
LEAN_SEM = ENV.fetch("SPINELEAN_SEM") { File.join(ROOT, "lean", ".lake", "build", "bin", "spinel-sem") }
# Spinel がコンパイルしたプログラムを動かすときの仮想メモリの上限（バイト。既定は 4 GiB）
SPINEL_RUN_MEM = Integer(ENV.fetch("SPINEL_RUN_MEM", (4 * 1024**3).to_s))

Result = Struct.new(:stdout, :status, :exc, keyword_init: true) do
  def show = "exit=#{status} exc=#{exc.inspect} stdout=#{stdout.inspect}"
end

def exception_class(stderr)
  line = stderr.lines.first.to_s
  line[/\(([A-Z]\w*(?:::\w+)*)\)\s*\z/, 1]
end

# オブジェクトのアドレス（`Object#inspect`・`Object#to_s` の `#<C:0x00007f…>`）は実行ごとに変わるので、16桁を意味論が出す
# 決まった文字列（Eval.lean の objAddrShown）に置き換えてから比べる（docs/decisions/2026-12-19-user-inspect.md）。
# 信頼する基盤: 置き換えるのは `#<` とクラス名の後ろの `:0x` と16桁だけ（docs/trust-boundary.md）
OBJ_ADDR = /(?<head>#<[A-Z][A-Za-z0-9_]*(?:::[A-Z][A-Za-z0-9_]*)*:)0x\h{16}(?!\h)/n
def normalize_addresses(out)
  out.b.gsub(OBJ_ADDR, '\k<head>0x0000000000000000').force_encoding(out.encoding)
end

# timeout（秒）を渡すと coreutils の timeout で包む。時間切れは exc = "Timeout"
# mem（バイト）を渡すと、仮想メモリの大きさをそこまでに制限する（終わりのない列を配列にしようとする Spinel のプログラムが
# 環境のメモリを使い切らないように。reports/2026-12-04-arith-seq-array.md）
def run(cmd, stdin_data: "", timeout: nil, mem: nil)
  cmd = ["timeout", "-k", "2", timeout.to_s, *cmd] if timeout
  opts = mem ? { rlimit_as: mem } : {}
  out, err, st = Open3.capture3(*cmd, stdin_data: stdin_data, **opts)
  out = normalize_addresses(out)
  return Result.new(stdout: out, status: st.exitstatus, exc: "Timeout") if timeout && [124, 137].include?(st.exitstatus)

  Result.new(stdout: out, status: st.exitstatus, exc: exception_class(err))
end

def run_cruby(src, timeout: nil) = run([CRUBY, src], timeout:)

# Spinel のコンパイル結果のキャッシュ。鍵は「ソースの中身 + Spinel の実行ファイルの中身とバージョン表示」の SHA256。
# Spinel の版が変われば実行ファイルの中身が変わるので鍵も変わり、古いキャッシュは使われない。
# SPINEL_CACHE=0 で無効にする。置き場は SPINEL_CACHE_DIR（既定は ROOT/.cache/spinel）。
# 時間切れのコンパイルは入れない。
SPINEL_CACHE_DIR = ENV.fetch("SPINEL_CACHE_DIR") { File.join(ROOT, ".cache", "spinel") }
SPINEL_CACHE_ON = ENV["SPINEL_CACHE"] != "0"
SPINEL_IDENTITY = {}

def spinel_identity(spinel)
  SPINEL_IDENTITY[spinel] ||= begin
    ver, = Open3.capture2e(spinel, "--version")
    require "digest"
    "#{Digest::SHA256.file(spinel).hexdigest}:#{ver}"
  end
end

def spinel_cache_key(src, spinel)
  require "digest"
  Digest::SHA256.hexdigest("#{spinel_identity(spinel)}\0#{File.binread(src)}")
end

# timeout を渡すと、コンパイルにも同じ時間切れをつける（コンパイルの時間切れは exc = "Timeout"）
# spinel: で別の Spinel（harness/upstream_check.rb の upstream のビルド）を使える
def run_spinel(src, build_dir, timeout: nil, spinel: SPINEL)
  exe = File.join(build_dir, File.basename(src, ".rb"))
  dir = File.join(SPINEL_CACHE_DIR, spinel_cache_key(src, spinel)) if SPINEL_CACHE_ON
  if dir && File.exist?(File.join(dir, "fail"))
    return Result.new(stdout: "", status: -1, exc: File.read(File.join(dir, "fail"), encoding: "UTF-8"))
  end
  if dir && File.exist?(File.join(dir, "exe"))
    # 書き込み中のファイルを実行する競合（ETXTBSY、終了ステータス 126）を避けるため、コピーせずキャッシュのものを直接動かす
    return run([File.join(dir, "exe")], timeout:, mem: SPINEL_RUN_MEM)
  end
  cmd = [spinel, src, "-o", exe]
  cmd = ["timeout", "-k", "2", timeout.to_s, *cmd] if timeout
  _, err, st = Open3.capture3(*cmd)
  return Result.new(stdout: "", status: st.exitstatus, exc: "Timeout") if timeout && [124, 137].include?(st.exitstatus)
  unless st.success?
    msg = "SpinelCompileError: #{err.lines.last}"
    spinel_cache_store(dir) { |tmp| File.write(File.join(tmp, "fail"), msg) } if dir
    return Result.new(stdout: "", status: -1, exc: msg)
  end
  spinel_cache_store(dir) { |tmp| FileUtils.cp(exe, File.join(tmp, "exe")) } if dir
  run([exe], timeout:, mem: SPINEL_RUN_MEM)
end

# 並列の実行どうしがぶつからないよう、一時ディレクトリに作ってから rename で置く
def spinel_cache_store(dir)
  FileUtils.mkdir_p(File.dirname(dir))
  tmp = "#{dir}.tmp#{Process.pid}"
  FileUtils.mkdir_p(tmp)
  yield tmp
  File.rename(tmp, dir)
rescue SystemCallError
  FileUtils.rm_rf(tmp) if tmp
end

def run_lean(json, mode, timeout: nil)
  abort "#{LEAN_SEM} がありません（cd lean && lake build）" unless File.executable?(LEAN_SEM)
  run([LEAN_SEM, mode], stdin_data: json, timeout:)
end

