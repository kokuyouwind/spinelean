# frozen_string_literal: true

# Spinel が扱う Ruby の文法要素・組み込みクラスのメソッドごとに、spinelean の意味論が CRuby と同じ結果を出すかを数える
# （docs/decisions/2026-12-11-feature-coverage.md）。make coverage のテスト集とは別の、項目ごとの一覧。
#
#   $CRUBY harness/feature_coverage.rb [-j N] [--only CLASS] [--update]
#
# 文法要素: tests/feature_probes/features.tsv（Spinel の README「Supported Ruby Features」を項目に切ったもの）の試し書き。
# メソッド: Spinel の src/builtin_arity.inc（Spinel が持つ CRuby 4.0 のメソッド表）の、下の CLASSES のクラスのメソッド。
#   1 メソッドにつき書き方（引数の数・ブロックの有無）を最大 3 通り自動で作り、CRuby で動いて毎回同じ出力になるものだけを使う。
# 試し書きを CRuby・Spinel・意味論（Spinel モード）で動かし、Spinel の出力が CRuby と同じ試し書きのうち、
# 意味論の出力も同じものの割合を出す。--update で docs/coverage/features.md に書く（手で編集しない）。
# 試し書きは build/feature-probe/ に書き、そこで動かす。数十分かかるので make check には入れない。

require "optparse"
require "stringio"
require "timeout"
Encoding.default_external = Encoding::UTF_8
require_relative "runners"
require_relative "spinelean_hints"

ARITY = File.join(File.dirname(File.dirname(SPINEL)), "src", "builtin_arity.inc")
PROBE_DIR = File.join(ROOT, "tests", "feature_probes")
WORK = File.join(ROOT, "build", "feature-probe")
OUT = File.join(ROOT, "docs", "coverage", "features.md")

# クラス => [レシーバ, 同じ種類の引数, ほかの引数, 前置き, クラスメソッドを直接呼ぶか]
# String は Spinel がリテラルを書き換えると FrozenError にするので +"" にする。File・Dir は試し書きがファイルを書き換えるので入れない
CLASSES = {
  "Integer" => ["12", ["5", "2"], ["2.5", "\"a\""]],
  "Float" => ["2.5", ["1.5", "4.0"], ["2", "1"]],
  "String" => ["+\"hello\"", ["\"l\"", "\"lo\""], ["2", "1", "/l/"]],
  "Symbol" => [":hello", [":he", ":lo"], ["2", "1", "\"l\""]],
  "Array" => ["[3, 1, 2]", ["[1, 4]", "[2]"], ["2", "1", "3"]],
  "Hash" => ["{ a: 1, b: 2 }", ["{ c: 3 }", "{ a: 5 }"], [":a", "1", ":c"]],
  "Range" => ["(1..5)", ["(2..3)", "(1..2)"], ["2", "3", "1"]],
  "NilClass" => ["nil", ["nil"], ["1", "\"a\""]],
  "TrueClass" => ["true", ["true", "false"], ["1"]],
  "Proc" => ["proc { |v| v + 1 }", ["proc { |v| v * 2 }"], ["1", "2"]],
  "Kernel" => [nil, ["1", "\"a\""], ["2", "[1]"]],
  "Enumerator" => ["[1, 2, 3].each", ["1"], ["2", "[4]"]],
  "Struct" => ["S.new(1, 2)", ["S.new(1, 3)", ":a"], ["0", "1"], "S = Struct.new(:a, :b)\n"],
  "Exception" => ["RuntimeError.new(\"boom\")", ["\"x\""], ["1"]],
  "Regexp" => ["/l+/", ["\"hello\"", "/o/"], ["2", "1"]],
  "MatchData" => ["\"hello\".match(/(l+)(o)/)", ["1", "0"], ["2", "\"x\""]],
  "Complex" => ["Complex(1, 2)", ["Complex(3, 4)", "2"], ["1", "2.5"]],
  "Rational" => ["Rational(1, 3)", ["Rational(1, 2)", "2"], ["1", "2.5"]],
  "Set" => ["Set[1, 2, 3]", ["Set[2, 4]", "[1]"], ["2", "1"]],
  "Time" => ["Time.at(0).utc", ["Time.at(100).utc"], ["2", "1"]],
  "StringIO" => ["StringIO.new(+\"hello\")", ["\"ab\""], ["2", "1"], "require \"stringio\"\n"],
  "Math" => ["Math", ["2.0", "4"], ["1", "0.5"], "", true],
  "Marshal" => ["Marshal", ["[1, 2]", "Marshal.dump(1)"], ["1"], "", true],
  "Mutex" => ["Mutex.new", ["Mutex.new"], ["1"]],
  "Queue" => ["Queue.new([1, 2])", ["3"], ["1"]],
  "ConditionVariable" => ["ConditionVariable.new", ["Mutex.new"], ["1"]],
  "Fiber" => ["Fiber.new { |v| Fiber.yield(v + 1); 9 }", ["1"], ["2"]],
  "Thread" => ["Thread.new { 1 }", ["1"], ["2"]],
}.freeze

# 結果が実行ごとに変わる・ほかの状態を変えるメソッド
SKIP = %w[object_id __id__ hash instance_variable_set binding caller srand rand display
          define_singleton_method singleton_method instance_eval instance_exec send __send__ public_send
          method methods singleton_methods public_method extend freeze frozen? dup clone itself
          instance_variables instance_variable_get instance_variable_defined? instance_of? kind_of? is_a?
          respond_to? equal? tap then yield_self taint untaint trust untrust to_enum enum_for
          singleton_method_added sample shuffle shuffle!].freeze
KERNEL_OK = %w[puts print p format Integer Float String Array Hash Rational Complex].freeze
# 3つ目は組を返すブロック（to_h など）。先の2つが動かないときだけ使う
BLOCKS = ["{ |v| v }", "{ |v, w| v }", "{ |v| [v, v] }"].freeze
OPERATORS = /\A(\+|-|\*|\/|%|\*\*|==|!=|<|>|<=|>=|<=>|===|=~|&|\||\^|<<|>>)\z/

Probe = Struct.new(:src, :cruby, :spinel_ok, :sem, :sem_ok, keyword_init: true)
Item = Struct.new(:section, :group, :name, :probes, keyword_init: true)

module Gen
  module_function

  def method_names
    names = Hash.new { |h, k| h[k] = [] }
    File.foreach(ARITY) do |l|
      next unless l =~ /\A(BAI|BAM|BAS|BAC)\("([^"]+)","([^"]+)"/
      spec = CLASSES[$2] or next
      next if ($1 == "BAC") != !!spec[4]

      names[$2] << $3
    end
    names.transform_values(&:uniq)
  end

  def candidates(cls, m)
    recv, same, other, setup, direct = CLASSES[cls]
    args = ([[]] + same.map { [_1] } + other.map { [_1] } +
            [[same[0], same[-1]], [other[0], other[-1]], [other[0], same[0]]]).uniq
    # `[]=` は2引数の形だけで、ほかの種類の引数の組（Hash なら `x[:a] = :c`）を先に試す
    if m == "[]="
      args = args.select { _1.size == 2 }.each_with_index.sort_by { |a, i| [a.all? { other.include?(_1) } ? 0 : 1, i] }.map(&:first)
    end
    # ブロックは引数なし・同じ種類の引数・ほかの引数の最初のもの（`each_slice(2) { }`・`cycle(2) { }`）で試す
    forms = args.map { [_1, nil] } + (args.first(3) + [[other[0]]]).uniq.flat_map { |a| BLOCKS.map { |b| [a, b] } }
    forms.filter_map do |a, b|
      call = if recv.nil?
               "#{m}(#{a.join(", ")})"
             elsif m.match?(OPERATORS) && a.size == 1 && b.nil?
               "x #{m} #{a[0]}"
             elsif m.match?(/\A([+\-]@|~)\z/) && a.empty? && b.nil?
               # 単項の演算子は `-x` の形で呼ぶ
               "#{m[0]}#{direct ? "(#{recv})" : "x"}"
             elsif m.match?(/\A[+\-]\z/) && a.empty? && b.nil?
               nil
             elsif m == "[]" && b.nil?
               "x[#{a.join(", ")}]"
             elsif m == "[]=" && a.size == 2 && b.nil?
               # 代入した値ではなく、代入したあとの受け手を出す
               "(x[#{a[0]}] = #{a[1]}; x)"
             elsif (m.end_with?("=") && m.match?(/\A\w/)) || m == "[]="
               nil
             else
               s = "#{direct ? recv : "x"}.#{m}"
               s += "(#{a.join(", ")})" unless a.empty?
               s += " #{b}" if b
               s
             end
      next unless call

      pre = setup.to_s + (direct || recv.nil? ? "" : "x = #{recv}\n")
      [pre + "p(#{call})\n", b ? "block" : "a#{a.size}"]
    end
  end

  # 試し書きを CRuby のこのプロセスの中で動かし、出力を返す（例外・時間切れなら nil）
  def try(src)
    out = StringIO.new
    old_out, old_err = $stdout, $stderr
    $stdout = out
    $stderr = StringIO.new
    begin
      Timeout.timeout(0.5) { TOPLEVEL_BINDING.dup.eval(src) }
    ensure
      $stdout, $stderr = old_out, old_err
    end
    out.string
  rescue Exception # rubocop:disable Lint/RescueException
    nil
  end

  def probes(cls, m)
    kept = []
    kinds = {}
    candidates(cls, m).each do |src, kind|
      break if kept.size >= 3
      next if kinds[kind]

      o1 = try(src)
      # 値が Proc なら、出力がアドレスになるので、1 を渡して呼んだ値を出す（`<<`・`curry` など）
      if o1&.start_with?("#<Proc") && src.end_with?(")\n")
        src = src.sub(/^p\((.*)\)\n\z/) { "p((#{$1}).call(1))\n" }
        o1 = try(src)
      end
      # 値が Enumerator なら、出力に中身が出ないので、to_a した値を出す（`each_slice(2)`・`chunk_while { }`・`lazy` など）。
      # 引数もブロックもない `x.find` などの Enumerator は x.to_a と同じなので数えない（Enumerator::Lazy は数える）
      if o1&.start_with?("#<Enumerator") && src.end_with?(")\n") && (kind != "a0" || o1.start_with?("#<Enumerator::Lazy"))
        src = src.sub(/^p\((.*)\)\n\z/) { "p((#{$1}).to_a)\n" }
        o1 = try(src)
      end
      # ブロックの形は、ブロックが実際に呼ばれるものだけを使う（Enumerator を返すものは to_a したあとで確かめる）。
      # 印をつけるのは最後の `{ |...| `（呼び出しにつけたブロック。引数の `proc { }` より後ろにある）
      if kind == "block"
        $blk_called = false
        i = src.rindex("{ |") or next
        j = src.index("| ", i + 3) or next
        next if try(src[0...j + 2] + "$blk_called = true; " + src[j + 2..]).nil? || !$blk_called
      end
      next if o1.nil? || o1.empty? || o1.size > 400 || o1.match?(/0x\h|#<Enumerator|#<Proc|#<Method|#<Thread/)
      next unless try(src) == o1

      kinds[kind] = true
      kept << src
    end
    kept
  end

  def items(only)
    names = method_names
    classes = CLASSES.keys.select { only.nil? || _1 == only }
    method_items = classes.flat_map do |cls|
      names[cls].reject { SKIP.include?(_1) || (cls == "Kernel" && !KERNEL_OK.include?(_1)) }.map do |m|
        Item.new(section: "クラスとメソッド", group: cls, name: m, probes: probes(cls, m).map { Probe.new(src: _1) })
      end
    end
    return method_items if only

    feature_items = File.readlines(File.join(PROBE_DIR, "features.tsv"), chomp: true).reject { _1.start_with?("#") || _1.empty? }.map do |line|
      area, feature, files = line.split("\t")
      srcs = files.to_s.split.map { File.read(File.join(PROBE_DIR, _1)) }
      Item.new(section: "文法要素", group: area, name: feature, probes: srcs.map { Probe.new(src: _1) })
    end
    feature_items + method_items
  end
end

AST_LOCK = Mutex.new

def semantics(src, name, input)
  prog, problem = AST_LOCK.synchronize do
    [SpinelAst.program(src, name), nil]
  rescue SpinelAst::Unsupported
    [nil, SpinelAst.problems(src, name).first.to_s]
  end
  return { reason: SpineleanHints.explain(problem)[0].to_s.sub(/（出力は.*\z/, "") } if problem

  r = run_lean_input(prog, input, "spinel", timeout: 20)
  return { reason: "時間切れ" } if r.exc == "Timeout"

  { out: r.stdout, exc: r.exc, reason: { "LeanOutOfModel" => "意味論の対象外", "DependsOnInput" => "乱数か時刻の値で出力が変わる" }.fetch(r.exc, r.exc) }
end

def run_probe(pr, name)
  path = File.join(WORK, "#{name}.rb")
  File.write(path, pr.src)
  input = ProgramInput.lines(path).first
  c = run_cruby(path, input:, timeout: 20)
  s = run_spinel(path, File.join(WORK, "bin"), input:, timeout: 60)
  norm = ->(o) { o.to_s.gsub(/0x\h+/, "0x") }
  pr.cruby = c.status.zero? && c.exc.nil? ? c.stdout : nil
  pr.spinel_ok = pr.cruby && norm.(s.stdout) == norm.(c.stdout) && s.status == c.status
  pr.sem = { spinel: s.exc.to_s.sub(/\ASpinelCompileError: /, "コンパイルできない: ").strip }
  return unless pr.spinel_ok

  # `__FILE__` や `source_location` を、CRuby と同じ文字列にする
  pr.sem = semantics(pr.src, path, input)
  pr.sem_ok = pr.sem[:out] == c.stdout && pr.sem[:exc].nil?
end

# 項目ごとの状態: 済・一部・未、Spinel で動かず（Spinel の出力が CRuby と違う）、数えられず（CRuby で動く書き方がない）
def summarize(it)
  ran = it.probes.select(&:cruby)
  ok = ran.select(&:spinel_ok)
  pass = ok.count(&:sem_ok)
  status = if ran.empty? then "数えられず"
           elsif ok.empty? then "Spinel で動かず"
           elsif pass == ok.size then "済"
           elsif pass.positive? then "一部"
           else "未"
           end
  miss = ok.find { !_1.sem_ok }
  note = case status
         when "数えられず" then it.probes.empty? ? "CRuby で動いて毎回同じ結果になる書き方を作れなかった" : "CRuby 単体では例外になった"
         when "Spinel で動かず" then "Spinel: #{ran.first.sem[:spinel].then { _1.empty? ? "出力が CRuby と違う" : _1 }}"
         else miss && (miss.sem[:reason] || "出力が CRuby と違う")
         end
  example = (miss || ok.first || ran.first || it.probes.first)&.src&.lines&.last&.strip
  { status:, pass:, total: ok.size, note: note.to_s[0, 90], example: }
end

MARK = { "済" => "🟢", "一部" => "🟡", "未" => "🔴", "Spinel で動かず" => "⚪", "数えられず" => "⚪" }.freeze

def pct(pass, total) = total.zero? ? "—" : format("%.1f%%", 100.0 * pass / total)

def bar(pass, total, width = 10)
  return "░" * width if total.zero?

  n = (width * pass.to_f / total).round
  ("█" * n) + ("░" * (width - n))
end

def cell(s) = s.to_s.gsub("|", "\\|").gsub("\n", " ")

def markdown(items)
  rows = items.map { [_1, summarize(_1)] }
  lines = []
  lines << "# spinelean の対応状況: 文法要素とクラス・メソッド"
  lines << ""
  lines << "`harness/feature_coverage.rb --update` の生成物（手で編集しない）。Spinel: #{`#{SPINEL} --version 2>&1`.strip}。CRuby: #{`#{CRUBY} -e 'print RUBY_VERSION'`}。"
  lines << ""
  lines << "割合 = 意味論の出力が CRuby と一致した試し書き ÷ Spinel の出力が CRuby と一致した試し書き。文法要素は Spinel の README「Supported Ruby Features」の項目" \
           "（tests/feature_probes/）、メソッドは Spinel の src/builtin_arity.inc の各クラスの分で、1 メソッドにつき書き方を最大 3 通り自動で作った。" \
           "🟢 済・🟡 一部・🔴 未・⚪ Spinel で動かない、または CRuby で動く書き方を作れなかった（割合に入れない）。" \
           "File・Dir は試し書きがファイルを書き換えるので入れていない。プログラム単位の数は [spinel.md](spinel.md)・[bootstrap.md](bootstrap.md)。"
  lines << ""
  lines << "| | 割合 | | 🟢 | 🟡 | 🔴 | ⚪ |"
  lines << "| --- | ---: | --- | ---: | ---: | ---: | ---: |"
  sections = rows.group_by { _1[0].section }
  sections.each do |sec, rs|
    lines << group_row(sec, rs)
  end
  sections.each do |sec, rs|
    lines << ""
    lines << "## #{sec}"
    lines << ""
    groups = rs.group_by { _1[0].group }
    lines << "| | 割合 | | 🟢 | 🟡 | 🔴 | ⚪ |"
    lines << "| --- | ---: | --- | ---: | ---: | ---: | ---: |"
    groups.each { |g, gr| lines << group_row(g, gr) }
    groups.each do |g, gr|
      pass = gr.sum { _1[1][:pass] }
      total = gr.sum { _1[1][:total] }
      lines << ""
      lines << "<details><summary><b>#{g}</b> #{pct(pass, total)} <code>#{bar(pass, total)}</code></summary>"
      lines << ""
      lines << "| #{sec == "文法要素" ? "項目" : "メソッド"} | 状態 | 一致 / 試した数 | 止まったところ |"
      lines << "| --- | --- | :---: | --- |"
      gr.each do |it, s|
        name = sec == "文法要素" ? cell(it.name) : "`#{cell(it.name)}`"
        ex = sec == "文法要素" || s[:example].to_s.empty? ? "" : "`#{cell(s[:example])}` "
        where = s[:note].empty? ? "" : "#{ex}#{cell(s[:note])}"
        lines << "| #{name} | #{MARK[s[:status]]} #{s[:status]} | #{s[:pass]} / #{s[:total]} | #{where} |"
      end
      lines << ""
      lines << "</details>"
    end
  end
  lines.join("\n") + "\n"
end

def group_row(name, rs)
  pass = rs.sum { _1[1][:pass] }
  total = rs.sum { _1[1][:total] }
  count = ->(*st) { rs.count { st.include?(_1[1][:status]) } }
  "| #{name} | #{pct(pass, total)} | `#{bar(pass, total)}` | #{count.("済")} | #{count.("一部")} | #{count.("未")} | #{count.("Spinel で動かず", "数えられず")} |"
end

opts = { jobs: 4, only: nil, update: false }
OptionParser.new do |o|
  o.on("-j N", Integer) { opts[:jobs] = _1 }
  o.on("--only CLASS") { opts[:only] = _1 }
  o.on("--update") { opts[:update] = true }
end.parse!
abort "#{LEAN_SEM} がありません（cd lean && lake build）" unless File.executable?(LEAN_SEM)
abort "#{ARITY} がありません（Spinel のソースの src/builtin_arity.inc を読みます）" unless File.file?(ARITY)
abort "--only と --update は一緒に使えません" if opts[:only] && opts[:update]

FileUtils.mkdir_p(File.join(WORK, "bin"))
Dir.chdir(WORK)
items = Gen.items(opts[:only])
queue = Queue.new
items.each_with_index { |it, i| it.probes.each_with_index { |pr, j| queue << [pr, "p#{i}_#{j}"] } }
warn "feature_coverage: #{items.size} 項目・#{queue.size} 本の試し書き"
Array.new(opts[:jobs]) do
  Thread.new do
    while (job = (queue.pop(true) rescue nil))
      run_probe(*job)
    end
  end
end.each(&:join)

md = markdown(items)
if opts[:update]
  File.write(OUT, md)
  puts "#{OUT.delete_prefix("#{ROOT}/")} を書きました"
else
  puts md
end
