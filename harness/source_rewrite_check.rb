# frozen_string_literal: true

# harness/source_rewrite.rb の書き換えの前後が、CRuby で同じに動くかを確かめる（docs/decisions/2026-12-23-source-rewrite.md）。
#
#   $CRUBY harness/source_rewrite_check.rb [-j N] [--sample N] [--structs] [FILE.rb ...]
#
# ファイルを渡さなければ、tests/programs と、Spinel のテスト（$SPINEL の2つ上の test/）を読み、書き換えで文面が変わるものを全部、
# 前と後の両方を CRuby で動かして、stdout・終了ステータス・例外のクラスとメッセージを比べる。前を2回動かして結果が変わるもの
# （乱数を使うものなど）と、時間切れになるものは数えない。時計を読むものは、前が読んだ時刻を記録して、後に渡す（代わりの Thread は
# 実際には待たないので、本物の時計では経った時間が変わる）。--sample N は N 本に1本だけ動かす。
# --structs は、Struct をクラスに書き換えてからほかの書き換えをする段（docs/decisions/2026-12-25-struct-classes.md）を比べる。

require "optparse"
require "etc"
require "json"
require "open3"
require "tmpdir"
Encoding.default_external = Encoding::UTF_8
require_relative "required_files"
require_relative "rewrite_output"
require_relative "source_rewrite"
require_relative "time_limit"
require_relative "warm"

ROOT_DIR = File.expand_path("..", __dir__)
CRUBY = ENV["CRUBY"] || RbConfig.ruby

opts = { jobs: Etc.nprocessors, sample: 1, how: :apply }
OptionParser.new do |o|
  o.on("-j N", Integer) { opts[:jobs] = _1 }
  o.on("--sample N", Integer) { opts[:sample] = _1 }
  o.on("--structs") { opts[:how] = :structs }
end.parse!

# 書き換えが写している表（トップレベルの組み込みのクラス、ライブラリの定義にないメソッド）が、CRuby と一致するか
def table_problems
  loaded = Open3.capture2(CRUBY, "-W0", "--disable-gems", "-e", "puts Object.constants.select { |c| Object.autoload?(c).nil? && Object.const_get(c).is_a?(Module) }")[0].split.map(&:to_sym)
  out = ["CORE_NAMES にない組み込みのクラス: #{(loaded - SourceRewrite::CORE_NAMES).inspect}"] unless (loaded - SourceRewrite::CORE_NAMES).empty?
  out ||= []
  pass = SourceRewrite::LibraryPass
  pass::MISSING.each do |lib, missing|
    next if missing.nil?

    real = Open3.capture2(CRUBY, "-W0", "-r", lib, "-e", "puts #{pass::CLASS_OF[lib]}.instance_methods(false)")[0].split.map(&:to_sym)
    real.reject! { |m| m.end_with?("!") } if lib == "ostruct"
    left = real - missing - pass::UNDEFINED.fetch(lib, []) - pass.source(lib)[1].keys
    out << "#{lib} の定義にも MISSING にもないメソッド: #{left.inspect}" unless left.empty?
  end
  out
end

tables = table_problems
unless tables.empty?
  puts tables
  abort "source-rewrite-check: 書き換えの表が CRuby と一致しません"
end

# 標準入力と ENV の書き換え（harness/source_rewrite_input.rb）が読む、起動したときの入力。意味論では harness/ast.rb が定数に置く
INPUT_PRELUDE = File.join(__dir__, "source_rewrite_input_prelude.rb")
# 時計と乱数の値を記録する。書いたファイルは、後を動かすときに INPUT_PRELUDE が読む
RECORD_PRELUDE = File.join(__dir__, "random_record.rb")
READS_CLOCK = /\bTime\.(?:now|new)\b|\bclock_get(?:time|res)\b|\b(?:File|FileTest)\b.*\b(?:l?stat|[mac]time|birthtime|umask|world_\w+\?)|\.(?:l?stat|[mac]time|umask)\b/
# 自作の `===` を `__sr_case_eq` に変えても、`case … in` は元の文面のままで、harness/ast_pattern.rb が呼び分ける。CRuby でも動くように `===` を戻す
PATTERN_PRELUDE = <<~RUBY
  class Module
    def method_added(m) = (alias_method(:===, m) if m == :__sr_case_eq)
    def singleton_method_added(m) = (singleton_class.alias_method(:===, m) if m == :__sr_case_eq)
  end
RUBY
# 代わりの Thread（harness/source_rewrite_threads.rb）は、本物を開き直すと new が本物のスレッドを作ろうとするので、本物を先に外す。
# 文字列にするところは、意味論と同じように対象外で止める。例外の表示に手を加えるライブラリは本物の Thread を使うので、読み込まない
THREAD_PRELUDE = <<~RUBY
  Object.send(:remove_const, :Thread)
  class Thread
    def to_s = __sr_out_of_model("Thread#to_s")
  end
RUBY
# 代わりの IO（harness/source_rewrite_streams.rb）も、本物を先に外す。`Integer($stdout)` の番号は、`to_i` がなくても意味論が決める（stdPortInt）
STREAM_PRELUDE = "Object.send(:remove_const, :IO)\nclass IO; def to_i = @out ? 1 : 2; end\n"
# 代わりの File・Dir（harness/source_rewrite_files.rb。IO は上と同じ）と、システムコールの例外（harness/source_rewrite_errno.rb）も、本物を先に外す。
# `require` が後で File を使わないように、使うライブラリは先に読み込む
FILE_PRELUDE = "require \"stringio\"\nrequire \"set\"\n%i[File Dir].each { |c| Object.send(:remove_const, c) }\n" \
               "module Kernel; alias __sr_old_to_s to_s; def to_s = respond_to?(:__sr_library) ? __sr_out_of_model(\"to_s\") : __sr_old_to_s; end\n"
ERRNO_PRELUDE = "%i[Errno SystemCallError].each { |c| Object.send(:remove_const, c) }\n"
# 本物の IO・File のメソッドの名前。名前を変数で渡した `respond_to?` には、意味論（harness/respond_names.rb）と同じに、本物の名前で答える
REAL_METHODS = { "IO" => IO, "File" => File }.transform_values { |c| c.instance_methods.map(&:to_s) + %w[nonblock nonblock= nonblock?] }.freeze
RESPOND_PRELUDE = <<~RUBY
  REAL__sr = { "IO" => IO, "File" => File }.transform_values(&:instance_methods)
  module Kernel
    alias __sr_old_respond_to? respond_to?
    def respond_to?(m, all = false) = __sr_old_respond_to?(m, all) || (__sr_old_respond_to?(:__sr_library) && REAL__sr[self.class.name].to_a.include?(m.to_sym))
  end
RUBY
# 代わりの同期クラス（harness/library_sources/sync.rb）の値を文字列にするところも、意味論と同じように対象外で止める
SYNC_PRELUDE = %w[Mutex ConditionVariable Queue].map { |c| "class Thread__sr_#{c}; def to_s = __sr_out_of_model(\"to_s\"); def inspect = __sr_out_of_model(\"inspect\"); end\n" }.join
# 意味論は、`Hash#find` に渡す lambda を対象外で止める（Method を lambda に直すと、CRuby では値の渡り方が変わる）
LAMBDA_PRELUDE = <<~RUBY
  class Hash
    alias __sr_old_find find
    def find(*a, &b) = b&.lambda? ? __sr_out_of_model("Hash#find") : __sr_old_find(*a, &b)
    alias detect find
  end
RUBY
# 書き換えが置く、引数がいくつでもよい lambda（harness/source_rewrite_methods.rb）。ブロックを渡して呼ぶと、意味論は対象外で止める
MANY_LAMBDA = ["->(*#{SourceRewrite::MANY}) { f.call(#{SourceRewrite::MANY}, nil) }", "->(*#{SourceRewrite::MANY}, &b) { b ? __sr_out_of_model(\"block\") : f.call(#{SourceRewrite::MANY}, nil) }"].freeze
# CRuby 4.0.4 のほうが誤るところ。前の出力のこの行を、正しい行に直してから比べる。
# `k(b: 1, a: 2, b: 3)` のような同じキーが2つある呼び出しの後で、引数の数の合わない `k(13, a: 14)` が例外にならずに `[13, 0]` を返す
# （docs/decisions/2026-12-27-argument-forms.md。Spinel の test/*.rb.expected は、例外になるほう）
CRUBY_MISTAKES = {
  "method_repeated_keyword.rb" => ["lit 14\n[13, 0]\n", "lit 14\nArgumentError: wrong number of arguments (given 1, expected 0; required keyword: a)\n"]
}.freeze
# 意味論の対象外の印を通ったら、rescue されないように、そこで終える
MARK = "source-rewrite-check: out of model"

files = ARGV.dup
if files.empty?
  dirs = [File.join(ROOT_DIR, "tests/programs")]
  dirs << File.join(File.dirname(File.dirname(ENV["SPINEL"])), "test") if ENV["SPINEL"]
  files = dirs.flat_map { Dir[File.join(_1, "*.rb")].sort }
end

PATTERNS = [Prism::CaseMatchNode, Prism::MatchPredicateNode, Prism::MatchRequiredNode].freeze

def preludes(dir, src)
  code = src.b
  return [] unless code.include?(SourceRewrite::PREFIX)

  thread = code.include?("class Thread; def __sr_library") ? ["--disable=did_you_mean,error_highlight,syntax_suggest", "-r", File.join(dir, "thread_prelude.rb")] : []
  stream = code.include?("class IO; def __sr_library") ? ["-r", File.join(dir, "stream_prelude.rb")] : []
  file = code.include?("class FileData__sr") ? ["--disable=gems,did_you_mean,error_highlight,syntax_suggest", "-r", File.join(dir, "file_prelude.rb")] : []
  errno = code.include?("class SystemCallError < StandardError; end") ? ["-r", File.join(dir, "errno_prelude.rb")] : []
  sync = code.include?("class Thread__sr_") ? ["-r", File.join(dir, "sync_prelude.rb")] : []
  tms = code.include?("class Tms < Struct.new(") ? ["-r", File.join(dir, "tms_prelude.rb")] : []
  lambdas = code.include?("def #{SourceRewrite::PREFIX}as_proc(") ? ["-r", File.join(dir, "lambda_prelude.rb")] : []
  ["-r", INPUT_PRELUDE, *thread, *stream, *file, *errno, *sync, *tms, *lambdas, *(["-r", File.join(dir, "pattern_prelude.rb")] if code.include?("#{SourceRewrite::PREFIX}case_eq") && Prism.parse(src).value.breadth_first_search { |n| PATTERNS.any? { n.is_a?(_1) } })]
end

# record は、時計を読むプログラムの記録のファイル。書き換えの前（recording）なら書き、後なら読む
# warm なら、起動したまま使い回す CRuby（harness/warm.rb）で動かしてよい
def run_text(dir, path, src, streams, record: nil, recording: false, drawn: "", warm: false)
  # 例外のメッセージの中のパスが前後で変わらないように、同じ名前のファイルに置く
  sub = Dir.mktmpdir(nil, dir)
  file = File.join(sub, File.basename(path))
  File.write(file, src)
  env = if recording then { "RANDOM_RECORD" => record, "RANDOM_RECORD_PROCESS" => drawn }
        elsif record then { "SR_CLOCK" => clock_file(record) }
        else {}
        end
  input = File.exist?("#{path}.stdin") ? File.binread("#{path}.stdin") : ""
  args = [*(["-r", RECORD_PRELUDE] if recording), *preludes(dir, src)]
  # 起動のときのオプションが要るもの・入力や環境変数のあるものは使い回さない
  if warm && env.empty? && input.empty? && args.each_slice(2).all? { _1[0] == "-r" }
    out, err, status = Dir.chdir(sub) { Warm.cruby(File.basename(path), 10, level: streams ? 1 : 0, before: args.each_slice(2).map(&:last)) }
    return [out.b, status, first_error(err.b, streams)] if out
  end
  out, err, st = Open3.capture3({ "RUBYOPT" => nil, **DEFAULT_STACK, "LC_ALL" => "C.UTF-8", **env }, "timeout", "-k", "1", "40", CRUBY, streams ? "-W1" : "-W0", *args, File.basename(path), chdir: sub, stdin_data: input, binmode: true, **cpu_limit(10))
  # 上限は CPU 時間で 10 秒（ほかの検査と同時に流しても、混み具合で結果が変わらないように）。眠ったままのプログラムは 40 秒で止める
  return nil if timed_out?(st)

  [out, st.exitstatus || st.termsig, first_error(err, streams)]
end

# 代わりの IO は、標準エラー出力に書くものを捨てる。どちらも、捕まえなかった例外の行だけを比べる
def first_error(err, streams)
  lines = streams ? err.lines.grep(/\A[^ ]*:\d+:in '.*\([\w:]+\)$|\A#{MARK}/) : err.lines
  lines.first.to_s.sub(/\A(?:\(eval at [^)]*\)|[^ ]*):\d+:in '[^']*': /, "")
end

# 記録した時刻の列を、1行に1つずつ書いたファイル。前が途中で止められて記録がなければ、空の列
def clock_file(record)
  "#{record}.clock".tap { |path| File.write(path, File.exist?(record) ? JSON.parse(File.read(record))["clock"].join("\n") : "") }
end

# 後が、意味論の対象外の印（harness/source_rewrite_libraries.rb）を通るか、意味論が値を定めないオブジェクトの番地（プログラムが gsub で伏せたものも）を出し、そこまでは同じか
def outside?(a, b)
  return true if b[2].start_with?(MARK) && a[0].start_with?(b[0])
  return true if (b[2] + b[0]).include?("undefined method '#{SourceRewrite::PREFIX}out_of_model'")
  # 値にするためにクラスにしたモジュールを、値にしたクラスの `include?` に渡した。意味論のクラスの値に `include?` はない
  return true if b[2].start_with?("wrong argument type Class (expected Module)")
  # Enumerator の代わりのクラス（harness/source_rewrite_stored_enums.rb）にないメソッド。意味論も、定義のないメソッドは対象外にする
  return true if b[2].match?(/\Aundefined method '.*' for an instance of Stored(?:__sr_|::)v\b/)
  # 代わりの Time（harness/source_rewrite_time.rb）を端に持つ範囲。意味論は、そういう範囲を対象外にする
  return true if b[2].include?("can't iterate from Time::v")

  # 代わりの IO・File に置いていない、本物にはあるメソッド（io/nonblock のものも）。意味論は、組み込みの名前のないメソッドを対象外にする
  return true if b[1] != 0 && a[0].start_with?(b[0]) && b[2] =~ /\Aundefined method '(.*?)' for an instance of (IO|File)\b/ && REAL_METHODS[$2].include?($1)
  # ファイルを使うプログラムに残った `require "ostruct"` など。意味論は `require` を対象外にする
  return true if b[1] != 0 && a[0].start_with?(b[0]) && b[2].start_with?("cannot load such file -- ")

  # 自分を含む配列の `puts`。書き換えが足す flatten は、意味論では対象外で止まる
  return true if b[1] != 0 && b[2].start_with?("tried to flatten recursive array") && a[0].start_with?(b[0])

  la, lb = a[0].lines, b[0].lines
  i = lb.each_index.find { |k| lb[k] != la[k] }
  !i.nil? && lb[i].match?(/#<[A-Z][\w:]*:0x|can't iterate from Time::v/)
end

# 書き換えの後に残った標準入出力に、開き直した IO のメソッドを送ったか。残ったものを読むところで、意味論は対象外で止まる
def left_stream?(new, a, b) = b[1] != 0 && a[0].start_with?(b[0]) && b[2].match?(/\Aundefined method '.*?' for an instance of IO\b/) && new.b.match?(/\$std(?:in|out|err)\b|\bSTD(?:IN|OUT|ERR)\b/n)

# Struct の段だけの違い。自分を中に持つ Struct の比較は意味論では燃料切れ、`dig` のないオブジェクトの dig は対象外で止まり、違う値は出ない
def struct_stop?(a, b) = b[1] != 0 && b[2].match?(/\Astack level too deep|\Aundefined method 'dig' for /) && a[0].start_with?(b[0])

# 1本を調べて、[書き換えたか, 動かしたか, 比べられないか, 違いの説明] を返す
# 起動を使い回して同じにならなければ、1本ずつ起動して比べ直す
def check(dir, f, skip, how, warm: true)
  src = RequiredFiles.read(f)
  return [false, false, false, nil] unless src.valid_encoding?

  return [false, false, false, nil] if skip

  new = SourceRewrite.public_send(how, src)
  return [false, false, false, nil] if new == src

  # `abort` の書き換え（harness/source_rewrite_exit.rb）も、標準エラー出力に書くメッセージを捨てる
  # `Warning[…]` と `$VERBOSE` のはじめの値は、警告を消す `-W0` で変わる
  streams = new.include?("$#{SourceRewrite::PREFIX}warnings") || new.include?("$#{SourceRewrite::PREFIX}verbose") || new.include?("class IO; def #{SourceRewrite::PREFIX}library") || new.include?("def #{SourceRewrite::PREFIX}quit(")
  drawn = SourceRewrite::ProcessPass.drawn(new)
  drawn = "#{drawn} nohandles" unless new.include?("class FileData__sr")
  # プロセス番号（harness/source_rewrite_process.rb）は、後を動かすプロセス自身の番号にする（前の番号に kill を送らないように）
  new = module_values(new).gsub(*MANY_LAMBDA).sub("#{SourceRewrite::PREFIX}process_id(#{SourceRewrite::PREFIX}clock.shift)", "(#{SourceRewrite::PREFIX}clock.shift; $$)")
  record = File.join(dir, "record-#{Process.pid}.json") if src.match?(READS_CLOCK) && new.include?("#{SourceRewrite::PREFIX}clock")
  FileUtils.rm_f(record) if record
  a = run_text(dir, f, src, streams, record:, recording: !record.nil?, drawn:, warm:)
  b = run_text(dir, f, new, streams, record:, warm:)
  # 捕まえなかった例外の表示に出るクラスの名前は、モジュールの外に出した後の名前になる（docs/decisions/2026-12-23-module-rewrite.md）
  b[2] = b[2].gsub(/(?<=\w)#{SourceRewrite::PREFIX}/, "::") if b && b[1] != 0
  # 定義し直した `message` は関数に変わり、捕まえなかった例外の表示からは呼ばれない。差分テストと同じに、クラスだけを比べる
  # （docs/decisions/2026-12-28-core-reopen-rest.md）
  if a && b && a[1] != 0 && new.match?(/def #{SourceRewrite::PREFIX}(?:#{SourceRewrite::CORE_ERRORS.join("|")})_message\(/)
    [a, b].each { |x| x[2] = x[2].lines.grep(/\([\w:]+\)$/).last.to_s[/\([\w:]+\)$/].to_s }
  end
  # 値を入れた順の控え（harness/source_rewrite_ivar_lists.rb）が見えるのは、番地の出る既定の inspect だけで、意味論では対象外になる
  if a && b && new.include?("@#{SourceRewrite::PREFIX}ivar_order")
    [a, b].each { |x| x[0] = x[0].gsub(/@#{SourceRewrite::PREFIX}ivar_order=\[[^\]]*\](?:, )?/, "") }
  end
  wrong = CRUBY_MISTAKES[File.basename(f)]
  a[0] = a[0].sub(*wrong) if a && wrong
  return [true, true, false, nil] if a && a == b
  return check(dir, f, skip, how, warm: false) if warm

  return [true, true, true, nil] if a && b && (outside?(a, b) || left_stream?(new, a, b) || (how == :structs && struct_stop?(a, b)))
  return [true, true, true, nil] if a.nil? || (wrong.nil? && a != run_text(dir, f, src, streams))

  al, bl = [a, b].map { |x| x.nil? ? ["（時間切れ）"] : x[0].lines + ["exit #{x[1]}", x[2]] }
  i = (0...[al.size, bl.size].max).find { al[_1] != bl[_1] }
  [true, true, false, "違う: #{f}\n  例外: #{b && b[2].inspect}  前: #{al[i].inspect}\n  後: #{bl[i].inspect}"]
end

results = Dir.mktmpdir("source-rewrite") do |dir|
  File.write(File.join(dir, "pattern_prelude.rb"), PATTERN_PRELUDE)
  File.write(File.join(dir, "thread_prelude.rb"), THREAD_PRELUDE)
  File.write(File.join(dir, "stream_prelude.rb"), STREAM_PRELUDE)
  File.write(File.join(dir, "file_prelude.rb"), RESPOND_PRELUDE + FILE_PRELUDE)
  File.write(File.join(dir, "errno_prelude.rb"), ERRNO_PRELUDE)
  File.write(File.join(dir, "tms_prelude.rb"), "Process.send(:remove_const, :Tms)\n")
  File.write(File.join(dir, "sync_prelude.rb"), SYNC_PRELUDE)
  File.write(File.join(dir, "lambda_prelude.rb"), LAMBDA_PRELUDE)
  pipes = Array.new(opts[:jobs]) do |i|
    r, w = IO.pipe
    fork do
      r.close
      out = files.each_with_index.filter_map { |f, j| check(dir, f, (j / opts[:jobs]) % opts[:sample] != 0, opts[:how]) if j % opts[:jobs] == i }
      w.write(Marshal.dump(out))
      w.close
      exit!(0)
    end
    w.close
    r.binmode
  end
  pipes.map { |r| Thread.new { r.read } }.map { Marshal.load(_1.value) }.tap { Process.waitall }.flatten(1)
end
abort "source-rewrite-check: #{files.size} 本のうち #{results.size} 本しか調べられませんでした" unless results.size == files.size
bad = results.filter_map { _1[3] }
puts bad
changed, total, skipped = (0..2).map { |k| results.count { _1[k] } }
failed = !bad.empty?
puts "source-rewrite-check: #{files.size} 本のうち、選んだ中で書き換えたもの #{changed} 本、動かした #{total} 本、比べられない #{skipped} 本#{failed ? "、違うものあり" : "、全部同じ"}"
exit 1 if failed
