# frozen_string_literal: true

# 組み込みのメソッドに渡した引数の数や型が合わないときの例外の表 lean/SpinelSem/ArgErrorData.lean を、固定した CRuby から
# 作る・照合する（docs/decisions/2026-12-25-argument-errors.md。make check の arg-error-tables）。
#
#   ruby harness/arg_error_tables.rb           # 検査
#   ruby harness/arg_error_tables.rb --update  # 作り直す（CRuby の版を変えたとき）
#
# 数: 引数 0〜6 個で呼び、`wrong number of arguments (given n, expected X)` の X と、通る個数を記録する。受け手の値で答えが変わる
#     メソッドは載せない。
# 型: 数が合う呼び出し（1〜3 個）で、引数の値の組を総当たりにして呼ぶ。「位置 p の引数がクラス C なら、ほかの引数と受け手が何でも、
#     必ず同じ形の例外になる」という規則を1つずつ見つけ、当たった組を除いて次を探す。見つけた順が、CRuby が引数を調べる順になる。
#     規則で決まらない組（ほかの引数や受け手の値で答えが変わるもの）は載せず、意味論の対象外のままにする。

require "json"
require "open3"

Encoding.default_external = Encoding::UTF_8

ROOT = File.expand_path("..", __dir__)
CRUBY = ENV.fetch("CRUBY") { abort "CRUBY が未設定" }
OUT = File.join(ROOT, "lean", "SpinelSem", "ArgErrorData.lean")

CLASSES = %w[Integer Float String Symbol Array Hash Range NilClass TrueClass FalseClass Proc Exception Regexp MatchData Complex
             Rational Set Time].freeze

# クラス1つ分を調べる（クラスごとに別のプロセスで並べて動かす）
PROBE = <<~'RUBY'
  RECEIVERS = {
    "Integer" => [12, 0, -3], "Float" => [2.5, -0.0], "String" => ["hello", "", "a b,c"], "Symbol" => [:hello, :""],
    "Array" => [[3, 1, 2], [], [1]], "Hash" => [{ a: 1, b: 2 }, {}], "Range" => [1..5, 1...1], "NilClass" => [nil],
    "TrueClass" => [true], "FalseClass" => [false], "Proc" => [proc { |v| v }, lambda { |a, b| a }],
    "Exception" => [RuntimeError.new("boom")], "Regexp" => [/l+/, /(a)/], "MatchData" => ["hello".match(/(l+)(o)/)],
    "Complex" => [Complex(1, 2)], "Rational" => [Rational(1, 3), Rational(4, 1)], "Set" => [Set[1, 2], Set[]],
    "Time" => [Time.at(0).utc]
  }
  # 値の形で例外の文が変わるか（`Invalid normalization form a.` など）がわかるように、どのクラスも2つ以上の値を使う
  VALUES = {
    "nil" => [nil], "true" => [true], "false" => [false], "Integer" => [0, 1, -1, 5, 2**70], "Float" => [2.5, Float::NAN],
    "String" => ["", "l", "ab"], "Symbol" => %i[a l ascii turkic fold], "Array" => [[], [1], [1, 2]], "Hash" => [{}, { "b" => 3 }],
    "Range" => [1..2, 0...0], "Regexp" => [/l/, /b/], "Rational" => [Rational(1, 2), Rational(3, 1)],
    "Complex" => [Complex(1, 2), Complex(0, 1)], "Proc" => [proc { |x| x }, lambda { 1 }],
    "Exception" => [RuntimeError.new("x"), ArgumentError.new("y")], "Set" => [Set[1], Set[]], "Time" => [Time.at(1).utc, Time.at(2).utc]
  }
  # 結果が実行ごとに変わる・ほかの状態を変える・引数をそのまま別のメソッドに渡すもの
  SKIP = %w[object_id __id__ hash display send __send__ public_send method methods singleton_methods public_method instance_eval
            instance_exec define_singleton_method singleton_method extend instance_variable_set instance_variable_get
            instance_variable_defined? remove_instance_variable instance_variables private_methods protected_methods public_methods
            instance_of? is_a? kind_of? singleton_class to_enum enum_for sample shuffle shuffle! bytesplice crypt singleton_method_added localtime getlocal].freeze
  # `Proc` を呼ぶもの（数を決めるのは Proc の引数）
  CALLS = %w[call === [] yield curry].freeze

  cls = ARGV[0]
  RECV = RECEIVERS.fetch(cls)
  COPIED = [String, Array, Hash, Set].freeze
  copy = ->(v) { COPIED.include?(v.class) ? v.dup : v }
  CALL = lambda do |r, m, as, block = nil|
    copy.(r).__send__(m, *as.map(&copy), &block)
    nil
  rescue StandardError => e
    [e.class.name, e.message]
  rescue NoMemoryError
    ["NoMemoryError", ""]
  end
  WRONG = /\Awrong number of arguments \(given (\d+), expected (.*)\)\z/

  # 例外の文の、引数の値で変わる部分。形は 0: nil・true・false はその名前、ほかはクラス名、1: クラス名、2: inspect
  shapes = lambda do |msg, v|
    special = v.nil? || v == true || v == false
    [[0, special ? v.inspect : v.class.name], [1, v.class.name], [2, v.inspect]].filter_map do |form, s|
      next if form == 2 && !(special || v.is_a?(Symbol) || v.is_a?(Integer) || v.is_a?(Float))
      at = msg.index(/(?<![A-Za-z])#{Regexp.escape(s)}(?![A-Za-z])/) or next
      [msg[0...at], form, msg[at + s.size..]]
    end + [[msg, 3, ""]]
  end

  k = RECV[0].class
  k = Exception if cls == "Exception"
  names = (k.public_instance_methods - Object.public_instance_methods) + (k.public_instance_methods(false) & Object.public_instance_methods)
  names += Object.public_instance_methods
  names = names.uniq.map(&:to_s).grep(/\A[^%\s"\\]+\z/) - SKIP
  names -= CALLS if cls == "Proc"

  count_rule = lambda do |m, block|
    by_count = (0..6).map do |n|
      RECV.map { |r| (e = CALL.(r, m, [nil] * n, block)) && e[0] == "ArgumentError" && e[1][WRONG, 1] == n.to_s ? e[1][WRONG, 2] : nil }.uniq
    end
    texts = by_count.flatten.compact.uniq
    next if texts.size != 1 || by_count.any? { |a| a.size > 1 }
    ok = (0..6).select { |n| by_count[n] == [nil] }
    [texts[0], ok.first, ok.last == 6 ? nil : ok.last] if ok == [*ok.first..ok.last]
  end
  arity = names.sort.filter_map { |m| (r = count_rule.(m, nil)) && [m, *r] }
  # ブロックは、呼ばれたらすぐ止める。ブロックがないときと違うものだけを記録する
  stop = proc { |*| raise StopIteration }
  plain = arity.to_h { |m, *r| [m, r] }
  block_arity = names.sort.filter_map { |m| (r = count_rule.(m, stop)) && plain[m] && r != plain[m] ? [m, *r] : nil }

  flat = VALUES.flat_map { |c, vs| vs.map { |v| [c, v] } }
  few = VALUES.flat_map { |c, vs| (c == "Symbol" ? vs : [vs.first, vs.last]).uniq.map { |v| [c, v] } }
  counts = arity.to_h { |m, _, lo, hi| [m, ([lo, 1].max..[hi || [lo, 2].max, 3].min).to_a] }
  steps = (names - %w[freeze]).sort.flat_map do |m|
    (counts[m] || [1, 2]).filter_map do |n|
      rows = RECV.flat_map { |r| [n == 3 ? few : flat].cycle.first(n).then { |a, *b| a.product(*b) }.map { |t| [t.map(&:first), t.map(&:last), CALL.(r, m, t.map(&:last))] } }
      found = []
      loop do
        step = n.times.lazy.filter_map do |i|
          rules = rows.group_by { |cs, _, _| cs[i] }.filter_map do |c, rs|
            next unless rs.all? { |_, _, e| e && %w[TypeError ArgumentError].include?(e[0]) }
            common = rs.map { |_, vs, e| shapes.(e[1], vs[i]).map { |s| [e[0], *s] } }.reduce(:&)
            next if common.empty? || common[0][1..].join.include?("0x")
            [c, common[0]]
          end
          [i, rules.to_h] unless rules.empty?
        end.first
        break unless step
        i, rules = step
        rules.group_by(&:last).each { |rule, cs| found << [i, rule, cs.map(&:first)] }
        rows.reject! { |cs, _, _| rules.key?(cs[i]) }
      end
      [m, n, found] unless found.empty?
    end
  end
  # 先に読み込むと、組み込みのクラスに to_json が足される
  require "json"
  puts JSON.generate({ "arity" => arity, "block_arity" => block_arity, "steps" => steps, "version" => RUBY_VERSION })
RUBY

results = CLASSES.each_slice((CLASSES.size / 4.0).ceil).map do |cs|
  Thread.new do
    cs.map do |c|
      out, err, st = Open3.capture3({ "LC_ALL" => "C.UTF-8" }, CRUBY, "-W0", "-e", PROBE, c)
      abort "arg-error-tables: #{c} の表を作れない: #{err}" unless st.success?
      [c, JSON.parse(out)]
    end
  end
end.flat_map(&:value).to_h
version = results.values.first["version"]

def wrap(items, indent)
  lines = [+""]
  items.each do |s|
    lines << +"" if lines.last.size + s.size + 2 > 120 - indent.size
    lines.last << (lines.last.empty? ? "" : " ") << s << ","
  end
  "[#{lines.join("\n#{indent}").delete_suffix(",")}]"
end

kinds = results.values.flat_map { |r| r["steps"].flat_map { |_, _, ss| ss.map { |_, rule, cs| [rule, cs] } } }.tally.sort_by { |k, n| [-n, k.inspect] }.map(&:first)
strings = ->(a) { "[#{a.map(&:inspect).join(", ")}]" }
arity_rows = lambda do |table|
  CLASSES.filter_map do |c|
    next if results[c][table].empty?

    groups = results[c][table].group_by { |r| r[1..] }.sort_by { |k, _| k.map(&:to_s) }
    rows = groups.map { |(text, lo, hi), ms| "(#{text.inspect}, #{lo}, #{hi ? "some #{hi}" : "none"},\n      #{wrap(ms.map { |m| m[0].inspect }, "       ")})" }
    "  | #{c.inspect} =>\n    [#{rows.join(",\n     ")}]"
  end.join("\n")
end
step_rows = CLASSES.map do |c|
  groups = results[c]["steps"].group_by(&:last).map { |ss, ms| [ms.map { |m, n, _| "(#{m.inspect}, #{n})" }, ss] }.sort_by { |ms, _| ms }
  rows = groups.map { |ms, ss| "(#{wrap(ms, "      ")},\n      [#{ss.map { |i, rule, cs| "(#{i}, #{kinds.index([rule, cs])})" }.join(", ")}])" }
  "  | #{c.inspect} =>\n    [#{rows.join(",\n     ")}]"
end

lean = <<~LEAN
  /-! # 組み込みのメソッドの引数の数と型の表（生成物）

  harness/arg_error_tables.rb が CRuby #{version} から作った。手で編集しない（docs/decisions/2026-12-25-argument-errors.md）。
  意味論が扱わない呼び出しのうち、CRuby で必ず例外になるもの（`Eval.lean` の `argErr?`）に使う。 -/

  namespace SpinelSem

  /-- 受け手のクラスごとの、引数の数: `wrong number of arguments (given n, expected X)` の X、通る個数の下限と上限（none なら上限なし）、
  メソッドの名前。 -/
  def coreArity : String → List (String × Nat × Option Nat × List String)
  #{arity_rows.("arity")}
    | _ => []

  /-- ブロックがあると引数の数の決まりが変わるメソッド（形は `coreArity` と同じ）。 -/
  def coreBlockArity : String → List (String × Nat × Option Nat × List String)
  #{arity_rows.("block_arity")}
    | _ => []

  /-- 引数の型の規則: 例外のクラス、文の前の部分、引数の値を書く形（0: nil・true・false はその名前でほかはクラス名、1: クラス名、
  2: inspect、3: 書かない）、文の後ろの部分、例外になる引数のクラス。 -/
  def coreArgRules : Array (String × String × Nat × String × List String) :=
    #[#{kinds.map { |(e, pre, form, post), cs| "(#{e.inspect}, #{pre.inspect}, #{form}, #{post.inspect},\n      #{wrap(cs.map(&:inspect), "       ")})" }.join(",\n    ")}]

  /-- 受け手のクラスごとの、引数を調べる順: メソッドの名前と引数の数、（引数の位置、`coreArgRules` の番号）の並び。 -/
  def coreArgSteps : String → List (List (String × Nat) × List (Nat × Nat))
  #{step_rows.join("\n")}
    | _ => []

  end SpinelSem
LEAN

if ARGV.include?("--update")
  File.write(OUT, lean)
  puts "arg-error-tables: wrote #{OUT.delete_prefix("#{ROOT}/")}"
elsif !File.exist?(OUT) || File.read(OUT) != lean
  abort "arg-error-tables: #{OUT.delete_prefix("#{ROOT}/")} が CRuby #{version} と一致しない（ruby harness/arg_error_tables.rb --update で作り直す）"
else
  puts "arg-error-tables: ok (#{results.values.sum { _1["arity"].size }} methods, #{results.values.sum { _1["steps"].size }} typed calls, #{kinds.size} rules)"
end
