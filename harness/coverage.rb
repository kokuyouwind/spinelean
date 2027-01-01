# frozen_string_literal: true

# spinelean がよそのテストのプログラムをどれだけ拾えるかを数える（2026-12-05。docs/decisions/2026-12-05-oss-name-purpose.md）。
# 目的「Spinel で書ける Ruby のコードをできるかぎり拾う」の進み具合を、手で選んでいないプログラムの集まりで測るためのはしご。
#
#   $CRUBY harness/coverage.rb spinel    [-j N] [--limit N] [--update]
#   $CRUBY harness/coverage.rb bootstrap [-j N] [--limit N] [--update]
#
# --outcomes FILE で1件ごとの分類と理由を TSV（名前・分類・理由）に書く（前後の結果を比べて、増えた・減ったプログラムを見るため）
#
# spinel:    Spinel のテスト（$SPINEL の2つ上の test/*.rb、なければ $SPINEL_TESTS）。期待する出力（*.rb.expected）と
#            意味論の Spinel モードの出力を比べる
# bootstrap: CRuby の bootstraptest（$CRUBY_BOOTSTRAPTEST のディレクトリ。環境にないので CRuby の版のタグから取ってくる）。
#            assert_equal の1件を runner.rb と同じく `print(begin; SRC; end)` のプログラムにして、意味論の CRuby モードの出力と期待する値を比べる
#
# 1件ごとに次のどれかに分ける。
#   読めない        Prism → 意味論の AST（harness/ast.rb）が受け付けない、または意味論が受け付けないクラスの定義
#   意味論の対象外  読めるが、意味論が挙動を定めない（LeanOutOfModel）。止まる前の出力は、期待する出力の始まりと同じ
#   fuel 切れ      fuel・時間が足りない
#   不一致          期待する出力と違う（意味論の誤りの候補）。対象外で止まったものは、止まる前の出力がもう違うとき
#   仕様差          期待する出力と違うが、期待する出力が CRuby と違う Spinel 固有の挙動（`# spinel: not-cruby` の印か SPEC_DIFF）
#   一致            意味論で定まり、期待する出力と同じ
# --update で docs/coverage/<corpus>.md に結果を書く（手で編集しない）。make check には入れない（数千件で数十分かかる）

require "optparse"
require "etc"
require "rbconfig"
# 入れ子の深いテストの AST は、スレッドの既定のスタックに収まらない。大きさは起動のときの環境変数でしか変えられない
unless ENV["RUBY_THREAD_VM_STACK_SIZE"]
  exec({ "RUBY_THREAD_VM_STACK_SIZE" => "33554432", "RUBY_THREAD_MACHINE_STACK_SIZE" => "67108864" }, RbConfig.ruby, __FILE__, *ARGV)
end
Encoding.default_external = Encoding::UTF_8
require_relative "runners"
require_relative "class_world"
require_relative "spinelean_hints"
require_relative "known_differences"

# strip_cr: 比べる前に、出力と期待する出力の行末の \r を落とす（Spinel の Makefile のテストと同じ比べ方。`sed 's/\r$//'`）
# input: 起動したときの外の入力（harness/program_input.rb）
# path: 起動するときに渡すファイルの名前（`__FILE__` の値）。Spinel の Makefile は、test/ の1つ上のディレクトリから `test/名前.rb` を渡す
Case = Struct.new(:name, :source, :expected, :spec_diff, :strip_cr, :input, :path, keyword_init: true)
Outcome = Struct.new(:name, :kind, :reason, keyword_init: true)

KINDS = {
  match: "一致",
  mismatch: "不一致",
  spec_diff: "仕様差",
  fuel: "fuel 切れ",
  out_of_model: "意味論の対象外",
  unreadable: "読めない",
}.freeze

module Corpus
  module_function

  # 期待する出力が CRuby と違う Spinel 固有の挙動なのに、`# spinel: not-cruby` の印がない Spinel のテスト（2026-12-05 に分類、2026-12-25 に追加）
  SPEC_DIFF = {
    "class_value_method_call.rb" => "クラスの値から取った Method の呼び出しが NoMethodError になる（CRuby は呼べる）",
    "masgn_boxed_ivar_slot_mismatch.rb" => "Spinel が型をつけたインスタンス変数に別の種類の値を入れると TypeError（CRuby は入れる）",
    "compile_time_attribute_singular.rb" => "Spinel だけにある宣言 attribute を使う（CRuby は NoMethodError）",
    "compile_time_attributes.rb" => "Spinel だけにある宣言 attribute を使う（CRuby は NoMethodError）",
    "compiler_state_string_slots.rb" => "Spinel だけにある宣言 compiler_state_int・compiler_state_str を使う（CRuby は NoMethodError）",
    "integer_chr_encoding_name.rb" => "0x100.chr(Encoding::BINARY) の例外の文が、期待する出力と CRuby 4.0.4 で違う",
    "io_buffer_set_value_inline.rb" => "書き込めない IO::Buffer に負の位置で書くときの例外が、期待する出力では AccessError、CRuby 4.0.4 では ArgumentError",
    "io_buffer_write_answers.rb" => "IO::Buffer#set_values の引数がいくつも誤っているときに先に調べるものと、解放した IO::Buffer の and! などの答えが、期待する出力と CRuby 4.0.4 で違う",
    "io_offset_nil_wording.rb" => "pread(nil, 0) の例外の文が、期待する出力と CRuby 4.0.4 で違う",
    "lazy_each_block_answers_nil.rb" => "Lazy の each の値が、期待する出力では nil、CRuby 4.0.4 では元の配列",
    "minmax_comparison_order.rb" => "種類の混ざった配列の min・max で、比べられない2つを書く順が、期待する出力と CRuby 4.0.4 で違う",
    "minmax_static_literal_order.rb" => "種類の混ざった配列の min・max で、比べられない2つを書く順が、期待する出力と CRuby 4.0.4 で違う",
    "nested_table_boxed_by_reference.rb" => "Spinel が型をつけた配列に別の種類の値を入れると TypeError（CRuby は入れる）",
    "regexp_capture_ceiling.rb" => "括弧の群が32個以上の正規表現を RegexpError で断る（CRuby は上限がない）",
    "regexp_class_open_bracket.rb" => "`[[.a.]]` と `[[=a=]]` を RegexpError で断る（CRuby は入れ子の文字クラスとして読む）",
    "ruby_engine_shadowed_constant.rb" => "モジュールの中に RUBY_ENGINE があると、トップレベルの RUBY_ENGINE もその値になる（CRuby は処理系の名前）",
    "str_method_nil_arg_no_segv.rb" => "nil への単項の `+` が nil になる（CRuby は NoMethodError）",
    "string_clamp_operand_identity.rb" => "凍結の指定がないファイルの文字列のリテラルが、期待する出力では凍結されている（CRuby は凍結しない）",
    "typed_hash_store_refuses_foreign_kind.rb" => "Spinel が型をつけた Hash に別の種類のキー・値を入れると TypeError（CRuby は入れる）",
  }.freeze

  # 期待する出力を作ったときの環境変数は分からないので、どこにでもあるものだけがあることにする
  TEST_ENV = { "HOME" => "/home/user", "PATH" => "/usr/bin:/bin" }.freeze

  def spinel
    dir = ENV["SPINEL_TESTS"] || File.join(File.dirname(File.dirname(SPINEL)), "test")
    # promote_*.rb は `--int-overflow=promote` で動かしたときの出力を期待する。Spinel の Makefile も既定のモードでは動かさない
    files = Dir[File.join(dir, "*.rb")].sort.select { File.file?("#{_1}.expected") }.reject { File.basename(_1).start_with?("promote_") }
    abort "#{dir} に *.rb と *.rb.expected がありません（SPINEL_TESTS で場所を指定できます）" if files.empty?
    cases = files.map do |f|
      src = RequiredFiles.read(f)
      name = File.basename(f)
      not_cruby = File.binread(f)[/^# spinel: not-cruby\b.*$/n]&.force_encoding("UTF-8")&.sub(/\A# spinel: not-cruby( -- )?/, "Spinel 固有と印のあるテスト: ")
      # 引数か標準入力を渡して起動するテスト。引数は Spinel の mk/test.mk と同じく空白で分ける（docs/decisions/2026-12-23-argv-args.md）
      input = ProgramInput.beside(f, env: TEST_ENV)
      Case.new(name:, source: src, expected: File.read("#{f}.expected"), spec_diff: SPEC_DIFF[name] || not_cruby, strip_cr: true, input:, path: "test/#{name}")
    end
    [cases, "Spinel のテスト（#{dir}）", "spinel", source_version(dir)]
  end

  # bootstraptest の test_*.rb を CRuby で読み、assert_equal の引数を集める。ほかの assert_* は数えない
  def bootstrap
    dir = ENV["CRUBY_BOOTSTRAPTEST"] or abort "CRUBY_BOOTSTRAPTEST に CRuby のソースの bootstraptest/ を指定してください"
    collector = <<~'RUBY'
      require "json"
      $cases = []
      # 起動の指定で文字列のリテラルを凍結するものは、同じことを文面に書けないので数えない
      def assert_equal(expected, src, message = nil, opt = "", frozen_string_literal: nil, **)
        return if opt.to_s.include?("--enable-frozen-string-literal")

        src = "#frozen_string_literal: #{frozen_string_literal}\n#{src}" unless frozen_string_literal.nil?
        $cases << [expected, src, caller_locations(1, 1)[0].lineno]
      end
      %i[assert_match assert_not_match assert_valid_syntax assert_normal_exit assert_finish assert_check].each do |m|
        define_method(m) { |*, **| nil }
      end
      out = {}
      ARGV.each do |f|
        $cases = []
        begin
          load f
        rescue Exception
          nil
        end
        out[File.basename(f)] = $cases
      end
      puts JSON.generate(out)
    RUBY
    files = Dir[File.join(dir, "test_*.rb")].sort
    abort "#{dir} に test_*.rb がありません" if files.empty?
    json, st = Open3.capture2(CRUBY, "-W0", "-e", collector, *files)
    abort "bootstraptest を読めませんでした" unless st.success?
    # ループの中の assert_equal（test_insns.rb など）は同じ行から何件も出るので、2件目からは `#2` のように番号をつける
    cases = JSON.parse(json).flat_map do |file, list|
      seen = Hash.new(0)
      list.map do |expected, src, line|
        k = (seen[line] += 1)
        Case.new(name: "#{file}:#{line}#{"##{k}" if k > 1}", source: print_last(src), expected:, path: file)
      end
    end
    [cases, "CRuby の bootstraptest（assert_equal の #{cases.size} 件）", "cruby", source_version(dir)]
  end

  # runner.rb は `print(begin; SRC; end)` を実行する。トップレベルの begin の中の文は外に出しても同じに動くので、
  # 最後の文だけを print で包む（spinelean の Ruby はメソッドやクラスの定義をトップレベルにしか書けないため）
  def print_last(src)
    stmts = Prism.parse(src).value.statements&.body || []
    return "print(nil)\n" if stmts.empty?

    last = stmts.last.location
    "#{src.byteslice(0, last.start_offset)}\nprint((#{src.byteslice(last.start_offset, last.length)}))\n"
  end

  def source_version(dir)
    out, st = Open3.capture2("git", "-C", dir, "describe", "--tags", "--always", err: File::NULL)
    st.success? ? out.strip : "（版は不明）"
  end
end

STOPPED_LATE = "対象外で止まる前の出力が違う"

# トップレベルの def にすると、読むプログラムの `classify` などを、読む側が組み込みのメソッドと取り違える
module Classifier
  module_function

  def first_problem(c)
    (SpinelAst.problems(c.source, c.path).first || "入れ子が深すぎて読めない").to_s
  rescue SystemStackError
    "入れ子が深すぎて読めない"
  end

  # いまの読み方で最後まで動かないものだけ、クラスの表を使う読み方でも動かす。そちらが最後まで動けば、その結果を採る
  # （違う値になったときも、止まる前の出力が違うときも、そのまま不一致として数える）
  def classify(c, mode, fuel_timeout)
    first = classify_read(c, mode, fuel_timeout)
    return first unless %i[unreadable out_of_model].include?(first.kind)

    prog = ClassWorld.program(c.source, c.input || ProgramInput.new, file: c.path) or return first
    second = run_case(c, prog, nil, mode, fuel_timeout)
    %i[out_of_model fuel].include?(second.kind) ? first : second
  end

  def classify_read(c, mode, fuel_timeout)
    prog, reserved, problem, other = begin
      read = SpinelAst.program(c.source, c.path)
      input = c.input || ProgramInput.new
      prog = SpinelAst.with_input(read, input)
      [prog, SpineleanHints.reserved_members(c.source, prog), nil, SpinelAst.other_draws(read, input)]
    rescue SpinelAst::Unsupported, SystemStackError
      [nil, nil, first_problem(c)]
    end
    return Outcome.new(name: c.name, kind: :unreadable, reason: SpineleanHints.explain(problem)[0].to_s) if problem
    return Outcome.new(name: c.name, kind: :unreadable, reason: "クラスに使えないメソッド名") unless reserved.empty?

    run_case(c, prog, other, mode, fuel_timeout)
  end

  def run_case(c, prog, other, mode, fuel_timeout)
    out, err, st = Open3.capture3("timeout", "-k", "2", fuel_timeout.to_s, LEAN_SEM, mode, stdin_data: ProgramInput.ruby_json(JSON.generate(prog, max_nesting: 0), mode))
    return Outcome.new(name: c.name, kind: :fuel, reason: "時間切れ") if [124, 137].include?(st.exitstatus)
    # 途中で止められたものは、出力が途中までしかないので比べない
    return Outcome.new(name: c.name, kind: :fuel, reason: "シグナル #{st.termsig} で止められた") if st.signaled? && st.termsig != 9
    return Outcome.new(name: c.name, kind: :fuel, reason: "メモリが足りない") if st.termsig == 9 || err.start_with?("INTERNAL PANIC: out of memory")

    # 渡す乱数や時刻の列で出力が変わるなら、期待する出力とは比べられない（docs/decisions/2026-12-25-random-input.md）
    if other && Open3.capture3("timeout", "-k", "2", fuel_timeout.to_s, LEAN_SEM, mode, stdin_data: ProgramInput.ruby_json(JSON.generate(other, max_nesting: 0), mode))[0] != out
      return Outcome.new(name: c.name, kind: :out_of_model, reason: "乱数か時刻の値で出力が変わる")
    end

    exc = exception_class(err)
    plain = ->(s) { c.strip_cr ? s.b.gsub(/\r$/, "") : s.b }
    got, want = plain[out], plain[c.expected]
    reason = err.lines.first.to_s.strip.delete_prefix("spinel-sem: ").sub(/\s*\((?:LeanOutOfModel|LeanOutOfFuel)\)\z/, "")
    case exc
    when "LeanOutOfModel"
      return Outcome.new(name: c.name, kind: :out_of_model, reason: normalize(reason)) if want.start_with?(got)

      Outcome.new(name: c.name, kind: c.spec_diff ? :spec_diff : :mismatch, reason: c.spec_diff || STOPPED_LATE)
    when "LeanOutOfFuel" then Outcome.new(name: c.name, kind: :fuel, reason: "fuel 切れ")
    else
      kind = got == want ? :match : (c.spec_diff ? :spec_diff : :mismatch)
      Outcome.new(name: c.name, kind:, reason: kind == :spec_diff ? c.spec_diff : nil)
    end
  end

  # 理由の文の中の値（名前・数）を伏せて、同じ種類の理由をまとめる
  def normalize(reason)
    reason.gsub(/\d+/, "N").sub(/\s*\(.*\z/, "")
  end
end

opts = { jobs: Etc.nprocessors, limit: nil, update: false, timeout: 20 }
OptionParser.new do |o|
  o.on("-j N", Integer) { opts[:jobs] = _1 }
  o.on("--limit N", Integer) { opts[:limit] = _1 }
  o.on("--timeout SEC", Integer) { opts[:timeout] = _1 }
  o.on("--update") { opts[:update] = true }
  o.on("--outcomes FILE") { opts[:outcomes] = _1 }
end.parse!
corpus = ARGV.shift or abort "使い方: harness/coverage.rb spinel|bootstrap [-j N] [--limit N] [--update]"
abort "corpus は spinel か bootstrap" unless Corpus.respond_to?(corpus)
abort "#{LEAN_SEM} がありません（cd lean && lake build）" unless File.executable?(LEAN_SEM)

cases, title, mode, version = Corpus.public_send(corpus)
cases = cases.first(opts[:limit]) if opts[:limit]

# 読むところ（harness/ast.rb）は Ruby の計算なので、スレッドでなくプロセスに分ける。どのプロセスも、手が空いたら次の番号を取る
turn_r, turn_w = IO.pipe
readers = Array.new(opts[:jobs]) do
  r, w = IO.pipe
  fork do
    turn_w.close
    r.close
    while (bytes = turn_r.sysread(4) rescue nil)
      w.write(Marshal.dump(Classifier.classify(cases[bytes.unpack1("N")], mode, opts[:timeout])))
    end
    w.close
    exit!(0)
  end
  w.close
  Thread.new do
    out = []
    out << Marshal.load(r) until r.eof?
    out
  end
end
turn_r.close
begin
  cases.each_index { turn_w.write([_1].pack("N")) }
rescue Errno::EPIPE # 全部のプロセスが途中で落ちた。下の件数の検査で止まる
end
turn_w.close
outcomes = readers.flat_map(&:value).sort_by(&:name)
Process.waitall
abort "#{cases.size} 件のうち #{outcomes.size} 件しか分類できませんでした" unless outcomes.size == cases.size

counts = KINDS.keys.to_h { |k| [k, outcomes.count { |o| o.kind == k }] }
total = outcomes.size
pct = ->(n) { total.zero? ? "0.0" : format("%.1f", 100.0 * n / total) }
top = lambda do |kind|
  outcomes.select { _1.kind == kind }.group_by(&:reason).map { |r, os| [r, os.size] }.sort_by { |r, n| [-n, r] }.first(15)
end

lines = []
lines << "# spinelean が拾えるプログラムの数: #{title}"
lines << ""
lines << "`harness/coverage.rb #{corpus} --update` の生成物（手で編集しない）。版: #{version}。意味論のモード: #{mode}。"
lines << ""
lines << "| 分類 | 件数 | 割合 |"
lines << "| --- | ---: | ---: |"
KINDS.each { |k, label| lines << "| #{label} | #{counts[k]} | #{pct.(counts[k])}% |" }
lines << "| 合計 | #{total} | 100.0% |"
%i[unreadable out_of_model].each do |kind|
  rows = top.(kind)
  next if rows.empty?

  lines << ""
  lines << "## #{KINDS[kind]}の理由（多い順に 15 件）"
  lines << ""
  lines << "| 理由 | 件数 |"
  lines << "| --- | ---: |"
  rows.each { |r, n| lines << "| #{r.to_s.gsub('|', '\\|').gsub("\n", ' ')} | #{n} |" }
end
spec_diffs = outcomes.select { _1.kind == :spec_diff }
unless spec_diffs.empty?
  lines << ""
  lines << "## 仕様差（期待する出力が Spinel 固有の挙動）"
  lines << ""
  spec_diffs.each { lines << "- #{_1.name}: #{_1.reason}" }
end
known, mismatches = outcomes.select { _1.kind == :mismatch }.partition { KnownDifferences[_1.name] }
unless known.empty?
  lines << ""
  lines << "## 不一致のうち、原因のわかっているもの（harness/known_differences.tsv）"
  lines << ""
  known.each { |o| lines << KnownDifferences[o.name].then { |r| "- #{o.name}: #{r.reason}（#{r.cause}）" } }
end
unless mismatches.empty?
  lines << ""
  lines << "## 不一致（意味論の誤りの候補。#{mismatches.size} 件のうち先頭 30 件）"
  lines << ""
  mismatches.first(30).each { |o| lines << "- #{o.name}#{"（#{o.reason}）" if o.reason}" }
end
report = lines.join("\n") + "\n"

puts report
if opts[:outcomes]
  File.write(opts[:outcomes], outcomes.map { [_1.name, _1.kind, _1.reason.to_s.gsub(/[\t\n]/, " ")].join("\t") + "\n" }.join)
end
if opts[:update]
  path = File.join(ROOT, "docs", "coverage", "#{corpus}.md")
  FileUtils.mkdir_p(File.dirname(path))
  File.write(path, report)
  warn "coverage: #{path.delete_prefix("#{ROOT}/")} を書きました"
end
