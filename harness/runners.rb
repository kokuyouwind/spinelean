# frozen_string_literal: true

# CRuby・Spinel・Lean の意味論（spinel-sem）でプログラムを実行する共通部分。
# 比較するのは stdout / 終了ステータス / 例外クラス。

require "open3"
require "fileutils"
require "json"
require "shellwords"
require "tmpdir"
require_relative "ast"
require_relative "program_input"
require_relative "time_limit"
require_relative "warm"

ROOT = File.expand_path("..", __dir__)
# 名前だけ（`CRUBY=ruby`）なら、いまの PATH で探して場所にしておく。環境変数を空にして動かすとき（run_cruby の clean_env）は PATH も
# 消えるので、名前のままだとシステムの別の版の ruby が動く
CRUBY = ENV.fetch("CRUBY") { abort "CRUBY が未設定" }.then do |name|
  next name if name.include?("/")

  ENV.fetch("PATH", "").split(":").map { File.join(_1, name) }.find { File.file?(_1) && File.executable?(_1) } or abort "CRUBY=#{name} が PATH にない"
end
SPINEL = ENV.fetch("SPINEL") { abort "SPINEL が未設定" }
# 外のリポジトリでは bin/spinelean が SPINELEAN_SEM に Lake の依存の spinel-sem を入れる（docs/decisions/2026-12-16-gem.md）
LEAN_SEM = ENV.fetch("SPINELEAN_SEM") { File.join(ROOT, "lean", ".lake", "build", "bin", "spinel-sem") }
# 実行だけをする速い実行ファイル（spinel-sem と一緒にビルドされる。docs/decisions/2026-12-23-cli-without-lean.md）。なければ spinel-sem で動かす
LEAN_RUN = File.join(File.dirname(LEAN_SEM), "spinel-sem-run").then { File.executable?(_1) ? _1 : LEAN_SEM }
# Spinel がコンパイルしたプログラムを動かすときの仮想メモリの上限（バイト。既定は 4 GiB）
SPINEL_RUN_MEM = Integer(ENV.fetch("SPINEL_RUN_MEM", (4 * 1024**3).to_s))
# 意味論を動かすときの仮想メモリの上限（バイト。既定は 5 GiB）。終わらない再帰でメモリを使い切ると、同時に動くほかの検査が OS に止められる
LEAN_RUN_MEM = Integer(ENV.fetch("LEAN_RUN_MEM", (5 * 1024**3).to_s))

Result = Struct.new(:stdout, :status, :exc, keyword_init: true) do
  def show = "exit=#{status} exc=#{exc.inspect} stdout=#{stdout.inspect}"

  # 意味論の対象外で止まったか
  def stopped? = exc == "LeanOutOfModel"

  # 意味論の結果 self が、CRuby か Spinel の結果 want と合うか。対象外で止まったものは、止まる前の出力が want の出力の始まりと同じか
  def agrees?(want) = stopped? ? want.stdout.b.start_with?(stdout.b) : to_h == want.to_h
end

# プログラムが自分で標準エラー出力に書いた行を飛ばして、捕まえなかった例外の行を探す
# `%w:` は、クラスの表（lean/SpinelSem/Eval.lean）の中の名前の印
def exception_class(stderr)
  stderr.each_line { |line| line[/\((?:%w:)?([A-Z]\w*(?:::\w+)*)\)\s*\z/, 1].then { |c| return c if c } }
  # 意味論が run_lean のメモリの上限に届いたとき
  "LeanOutOfMemory" if stderr.include?("INTERNAL PANIC: out of memory")
end

# オブジェクトのアドレス（`Object#inspect`・`Object#to_s` の `#<C:0x00007f…>`）は実行ごとに変わるので、16桁を意味論が出す
# 決まった文字列（Eval.lean の objAddrShown）に置き換えてから比べる（docs/decisions/2026-12-19-user-inspect.md）。
# 信頼する基盤: 置き換えるのは `#<` とクラス名の後ろの `:0x` と16桁だけ（docs/trust-boundary.md）
OBJ_ADDR = /(?<head>#<[A-Z][A-Za-z0-9_]*(?:::[A-Z][A-Za-z0-9_]*)*:)0x\h{16}(?!\h)/n
def normalize_addresses(out)
  out.b.gsub(OBJ_ADDR, '\k<head>0x0000000000000000').force_encoding(out.encoding)
end

# トップレベルの def は Object のメソッドになり、読む側（ast.rb・source_rewrite*.rb）が、読むプログラムの同じ名前のメソッドを組み込みのものと
# 取り違える。`run` のようなふつうの名前はつけない
#
# timeout（秒）を渡すと coreutils の timeout で包む。時間切れは exc = "Timeout"
# mem（バイト）を渡すと、仮想メモリの大きさをそこまでに制限する（終わりのない列を配列にしようとする Spinel のプログラムが
# 環境のメモリを使い切らないように。reports/2026-12-04-arith-seq-array.md）
# env は足す環境変数。clean_env なら、ほかの環境変数を渡さない
def run_process(cmd, stdin_data: "", timeout: nil, mem: nil, env: {}, clean_env: false)
  cmd = ["timeout", "-k", "2", (timeout * WALL_FACTOR).to_s, *cmd] if timeout
  opts = mem ? { rlimit_as: mem } : {}
  opts.merge!(cpu_limit(timeout)) if timeout
  opts[:unsetenv_others] = true if clean_env
  out, err, st = Open3.capture3({ **DEFAULT_STACK, **env }, *cmd, stdin_data: stdin_data, **opts)
  out = normalize_addresses(out)
  return Result.new(stdout: out, status: st.exitstatus, exc: "Timeout") if timeout && timed_out?(st)

  Result.new(stdout: out, status: st.exitstatus, exc: exception_class(err))
end

# input は起動したときの外の入力（harness/program_input.rb）
def run_cruby(src, input: ProgramInput.new, timeout: nil)
  if input == ProgramInput.new && (out, err, status = Warm.cruby(src, timeout))
    return Result.new(stdout: normalize_addresses(out), status:, exc: exception_class(err))
  end
  return run_input([CRUBY, src], input, timeout:) unless input.full_env.empty?

  # 環境変数を空にすると、CRuby のロケールも UTF-8 でなくなり、inspect の結果や読んだ文字列の encoding が変わる
  run_process([CRUBY, "-r", File.join(__dir__, "empty_env.rb"), src, *input.args], stdin_data: input.stdin, env: { "LC_ALL" => "C.UTF-8", **input.zone_env }, clean_env: true, timeout:)
end

def run_input(cmd, input, **opts)
  run_process([*cmd, *input.args], stdin_data: input.stdin, env: input.full_env.merge(input.zone_env), clean_env: !input.env.nil?, **opts)
end

# Spinel のコンパイル結果のキャッシュ。鍵は「ソースの中身 + Spinel の実行ファイルの中身とバージョン表示」の SHA256。
# Spinel の版が変われば実行ファイルの中身が変わるので鍵も変わり、古いキャッシュは使われない。
# SPINEL_CACHE=0 で無効にする。置き場は SPINEL_CACHE_DIR（既定は ROOT/.cache/spinel）。
# 時間切れのコンパイルと、コンパイラが途中で止められたものは入れない。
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

# 実行ファイルに埋め込まれるファイル名を表示できるプログラム。同じ文面でも、ファイル名が違えば別のもの
SPINEL_SHOWS_PATH = /__FILE__|__dir__|source_location|method\b/n

def spinel_cache_key(src, spinel)
  require "digest"
  text = File.binread(src)
  # 読み込むファイルが変わったら、コンパイルし直す（1つのファイルのプログラムの鍵は、中身とファイル名だけで決まる）
  rest = RequiredFiles.files(src).drop(1).map { |f| "\0#{f}\0#{File.binread(f)}" }.join
  Digest::SHA256.hexdigest("#{spinel_identity(spinel)}\0#{text}#{"\0#{src}" if (text + rest).match?(SPINEL_SHOWS_PATH)}#{rest}")
end

# timeout を渡すと、コンパイルにも同じ時間切れをつける（コンパイルの時間切れは exc = "Timeout"）
# spinel: で別の Spinel（harness/upstream_check.rb の upstream のビルド）を使える
# input はコンパイルしたプログラムに渡す入力（コンパイルの結果は入力によらないので、キャッシュの鍵に入れない）
def run_spinel(src, build_dir, input: ProgramInput.new, timeout: nil, spinel: SPINEL)
  if SPINEL_CACHE_ON
    dir = File.join(SPINEL_CACHE_DIR, spinel_cache_key(src, spinel))
    failed = spinel_cache_fill(dir, src, timeout, spinel) unless File.directory?(dir)
    return failed if failed
  end
  if dir && File.directory?(dir)
    spinel_cache_mark_used(dir)
    fail_file = File.join(dir, "fail")
    return Result.new(stdout: "", status: -1, exc: File.read(fail_file, encoding: "UTF-8")) if File.exist?(fail_file)

    exe = File.join(dir, "exe")
  else # キャッシュを使わないか、キャッシュに書き込めない
    exe = File.join(build_dir, File.basename(src, ".rb"))
    failed = spinel_compile(src, exe, timeout, spinel)
    return failed if failed
  end
  run_input([exe], input, timeout:, mem: SPINEL_RUN_MEM)
end

# 使った印（scripts/spinel-cache.sh の publish が、この make check で使ったものを選ぶ）。読むだけのキャッシュにはつけない
def spinel_cache_mark_used(dir)
  File.utime(nil, nil, dir)
rescue SystemCallError
  nil
end

# コンパイルして exe に置く。失敗したら（時間切れを含む）その Result、できたら nil
def spinel_compile(src, exe, timeout, spinel)
  cmd = [spinel, src, "-o", exe]
  cmd = ["timeout", "-k", "2", timeout.to_s, *cmd] if timeout
  _, err, st = Open3.capture3(*cmd)
  return Result.new(stdout: "", status: st.exitstatus, exc: "Timeout") if timeout && [124, 137].include?(st.exitstatus)

  return if st.success?

  # コンパイラが途中で止められた（メモリ不足など）なら、プログラムのせいではないので、キャッシュに入れない印をつける
  killed = st.signaled? || err.include?("signal terminated program")
  Result.new(stdout: "", status: killed ? -2 : -1, exc: "SpinelCompileError: #{err.lines.last}")
end

# キャッシュの dir を作る。やり直せば変わりうる失敗（時間切れなど）なら何も置かずにその Result を返す。
# キャッシュに書き込めないときは、dir を作らずに nil を返す。
# 同じプログラムを並べてコンパイルしてもぶつからないように、呼び出しごとに別の一時ディレクトリに作り、できあがったものを
# rename で置く（先に置かれていたら捨てて、置かれているほうを使う）。実行ファイルは Spinel に直接書かせる: このプロセスが書き込みで
# 開くと、ほかのスレッドが同時に起動した子プロセスがそれを引き継ぎ、実行が ETXTBSY で失敗することがある
def spinel_cache_fill(dir, src, timeout, spinel)
  FileUtils.mkdir_p(File.dirname(dir))
  tmp = Dir.mktmpdir("tmp-", File.dirname(dir))
  failed = spinel_compile(src, File.join(tmp, "exe"), timeout, spinel)
  return failed if failed && failed.status != -1 # 時間切れと、コンパイラが止められたもの

  File.write(File.join(tmp, "fail"), failed.exc) if failed
  File.rename(tmp, dir)
  nil
rescue SystemCallError # 先に置かれていた（ENOTEMPTY など）か、書き込めない
  nil
ensure
  FileUtils.rm_rf(tmp) if tmp
end

# 意味論の実行が知らせた例外クラスの名前を、CRuby の表示に合わせる。
# 状態が 1 の `exit`・`abort`（harness/source_rewrite_exit.rb）は、受け取られない SystemExit で終わる。CRuby は、このときクラスの名前を出さない
# モジュールの中から出した例外クラスの名前（harness/source_rewrite_namespaces.rb の `M__sr_E`）を、元の `M::E` に戻す
def shown_exception(exc) = exc == "SystemExit" ? nil : exc&.gsub("__sr_", "::")

def run_lean(json, mode, timeout: nil, mem: LEAN_RUN_MEM)
  abort "#{LEAN_SEM} がありません（cd lean && lake build）" unless File.executable?(LEAN_SEM)
  json = ProgramInput.ruby_json(json, mode)
  out, err, status = Warm.lean(json, mode, timeout, mem)
  r = status ? Result.new(stdout: normalize_addresses(out), status:, exc: exception_class(err)) : run_process([LEAN_RUN, mode], stdin_data: json, timeout:, mem:)
  r.tap { r.exc = shown_exception(r.exc) }
end

# prog に input を渡して意味論で動かす。乱数か時計を使うのに列を渡していなければ、2つの列で動かし、違う結果になれば exc を "DependsOnInput" にする
# （CRuby と Spinel の乱数と時刻は渡した列と関係がないので、比べられない。docs/decisions/2026-12-25-random-input.md）
def run_lean_input(prog, input, mode, timeout: nil)
  first, second = run_lean_draws(prog, input, mode, timeout:)
  return first if second.nil?

  # 対象外で止まったほうは、そこまでの出力と一緒に返す
  [first, second].find { _1.exc == "LeanOutOfModel" } || Result.new(stdout: first.stdout, status: first.status, exc: "DependsOnInput")
end

# run_lean_input で動かす 2 つの列の結果。同じ結果か、列が1つで済むなら 1 つ
def run_lean_draws(prog, input, mode, timeout: nil)
  [SpinelAst.with_input(prog, input), SpinelAst.other_draws(prog, input)].compact.map { run_lean(JSON.generate(_1, max_nesting: 0), mode, timeout:) }.uniq(&:to_h)
end

# CRuby で動かし、本物の乱数と時計の値を、意味論に渡す整数の列に直して一緒に返す（harness/random_record.rb）
def run_cruby_recorded(src, input: ProgramInput.new, timeout: nil)
  record = "#{src}.draws"
  FileUtils.rm_f(record)
  text = RequiredFiles.read(src)
  drawn = text.b.match?(/\$\$|\bp?pid\b/n) ? SourceRewrite::ProcessPass.drawn(SourceRewrite.apply(text)) : ""
  got = run_process([CRUBY, "-r", File.join(__dir__, "random_record.rb"), src, *input.args], stdin_data: input.stdin, timeout:,
            env: { "LC_ALL" => "C.UTF-8", "RANDOM_RECORD" => record, "RANDOM_RECORD_PROCESS" => drawn, **input.env.to_h, **input.zone_env })
  [got, input.with(**(File.exist?(record) ? JSON.parse(File.read(record), symbolize_names: true) : { random: [], clock: [] }))]
end
