# frozen_string_literal: true

# Method・UnboundMethod の値のランダムな差分テスト（docs/decisions/2026-12-25-method-values.md）。
#
# クラスの並び（継承・include・alias・演算子・キーワード引数）と受け手（オブジェクト・組み込みの値・クラス）をランダムに作り、`o.method(:f)`・
# `K.instance_method(:f)` の値に、呼び出し・arity・owner・parameters・unbind・bind・super_method・`==`・`>>`・inspect などを聞く。
# CRuby と意味論（CRuby モード）で、値と例外のクラス・メッセージを比べる。意味論が対象外で止まったプログラムは、それまでの出力を比べる。
#
#   harness/method_value_check.rb [--seed N] [--count N] [--spinel]
#
# --spinel を付けると、Spinel の出力も CRuby と比べ、違いを表示する（検査の合否には入れない）。

require_relative "runners"

seed = 1
count = 40
spinel = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--spinel" then spinel = true
  else abort "usage: harness/method_value_check.rb [--seed N] [--count N] [--spinel]"
  end
end

# 1本のプログラム
class MethodValueProgram
  SHAPES = { "" => [0, 0], "a" => [1, 1], "a, b" => [2, 2], "a, b = 5" => [1, 2], "*r" => [0, 3], "a, *r" => [1, 3], "a, *r, z" => [2, 4], "a, k: 1" => [1, 1], "a, k:" => [1, 1],
             "a = 2, **o" => [0, 1], "a, &b" => [1, 1] }.freeze
  NAMES = %w[f g h w=].freeze
  BUILTIN = { "5" => %w[+ - * <=> == to_s abs succ zero? pred class divmod -@], "\"ab\"" => %w[+ size upcase == * [] reverse include? to_sym concat length],
              "[3, 1]" => %w[push size [] first include? + index length sum sort reverse join map collect], "{ a: 1 }" => %w[key? size [] fetch keys values length to_a],
              "nil" => %w[to_a nil? to_s inspect &], ":ab" => %w[size to_s <=> length], "2.5" => %w[+ floor to_i round *], "(1..4)" => %w[include? sum first size to_a], "true" => %w[& ! to_s] }.freeze

  def initialize(rng) = @rng = rng

  def pick(xs) = xs.sample(random: @rng)

  def chance(n) = @rng.rand(n).zero?

  def int = @rng.rand(-3..6).to_s

  def method_def(owner, name, function: false)
    shape = name.end_with?("=") ? "a" : pick(@shapes)
    # モジュールの def とクラスの関数の `&b` は読めない
    shape = "a" if shape.include?("&") && (function || owner == "M")
    names = shape.scan(/[a-z]\w*/).reject { _1 == "b" && shape.include?("&b") }
    body = "[:#{owner}, #{names.join(", ")}#{", " unless names.empty?}#{function ? "self" : "@v"}]"
    body = "[#{body}, super]" if @above.include?([function, name]) && chance(3) && !shape.match?(/[&*k]/)
    "  def #{"self." if function}#{name}#{"(#{shape})" unless shape.empty?}; #{body}; end\n"
  end

  def klass(name, up)
    out = up ? "class #{name} < #{up}\n" : "class #{name}\n  attr_accessor :v\n  def initialize(v); @v = v; end\n"
    out << "  include M\n" if @mod && chance(2)
    ms = NAMES.select { chance(2) }
    ms << "f" if ms.empty?
    ms.each { |m| out << method_def(name, m) }
    old = ms.reject { _1.end_with?("=") }
    out << "  alias al#{name.downcase} #{pick(old)}\n" if old.any? && chance(3)
    out << "  def +(o); [:#{name}, @v, o]; end\n" if chance(5)
    %w[mk tag].each { |m| out << method_def(name, m, function: true) if chance(3) }
    @above += ms.map { [false, _1] }
    out << "end\n"
  end

  def source
    # キーワードのある形は、同じ名前の def で引数の形がそろったときだけ読めるので、少しだけ混ぜる
    @shapes = SHAPES.keys.reject { |s| s.match?(/k:|\*\*/) && !chance(8) }
    @above = []
    @mod = chance(2)
    out = +""
    out << "module M\n#{method_def("M", "f")}#{method_def("M", "g") if chance(2)}end\n" if @mod
    out << klass("A", nil)
    out << klass("B", "A") if (two = chance(2) || chance(2))
    out << klass("C", "B") if two && chance(2)
    out << "def top#{pick(["", "(a)", "(a, b = 2)", "(*r)"])}; [:top]; end\n"
    @classes = out.scan(/^class (\w+)/).flatten
    out << "xs = [3, 1]\no = #{pick(@classes)}.new(#{int})\nq = #{pick(@classes)}.new(#{int})\n"
    7.times { |i| out << "begin\n  #{statement(i)}\nrescue StandardError => e\n  p e.class, e.message\nend\n" }
    out
  end

  def own_name = pick([*NAMES, "v", "f", "al#{pick(@classes).downcase}", "+", "nope"])

  # [Method の値の式, 組み込みの値のメソッドか]
  def value
    case @rng.rand(12)
    when 0..4 then ["#{pick(%w[o q])}.method(:#{own_name})", false]
    when 5..8
      recv, names = BUILTIN.to_a.sample(random: @rng)
      recv = "xs" if recv == "[3, 1]" && chance(2)
      ["#{recv}.method(:#{pick(names)})", true]
    when 9 then ["#{pick(@classes)}.method(:#{pick(%w[mk tag])})", false]
    when 10 then ["method(:#{pick(%w[top Integer String])})", false]
    else ["o.method(#{pick(%w[f g])}_name)", false]
    end
  end

  def arguments = Array.new(@rng.rand(0..2)) { int }.join(", ")

  def statement(i)
    v, builtin = value
    v = v.sub(/(\w)_name/) { "[:#{$1}, :h][#{@rng.rand(0..1)}]" }
    return "u = #{pick(@classes)}.instance_method(:#{own_name}); p u.name, u.owner, u.arity, u.bind(#{pick(%w[o q 3])}).call(#{arguments})" if chance(9)

    form = pick(["m.call(#{arguments})", "m.call(#{arguments})", "[m.arity, m.name]", "m.owner", "m.parameters", "m.unbind.bind(#{pick(["o", "q", "7", "[1]", "\"zz\""])}).call(#{arguments})",
                 "(s = m.super_method; s.nil? ? s : [s.arity, s.name, s.call(#{arguments})])", "[m == #{value[0].sub(/(\w)_name/) { ":#{$1}" }}, m != m, m.eql?(m)]", "m.unbind == #{v}.unbind",
                 "m.to_proc.call(#{arguments})", "[#{int}, 2].map(&m)", "(m >> ->(x) { [x] }).call(#{int})", "(->(x) { x } >> m).call(#{int})", "(m << ->(x) { x }).call(#{int})",
                 "case m when Method then 1 else 2 end", "[m.is_a?(UnboundMethod), m.unbind.is_a?(UnboundMethod), m.class]", "m.receiver.class", "m[#{int}]", "m === #{int}",
                 "m.hash == #{v}.hash", "m.unbind.class", "m.original_name", "m.call(#{int}, k: 7)", "m.curry.class", "m.inspect", "m.unbind", "\"\#{m}\"", "m.source_location", "[m.super_method, m.unbind.source_location]"])
    "m = #{v}; p(#{form})"
  end
end

build = File.join(ROOT, "build", "method_value_check")
FileUtils.mkdir_p(build)
tally = Hash.new(0)
bad = 0
jobs = Queue.new
count.times { jobs << _1 }
lock = Mutex.new
report = ->(text) { lock.synchronize { puts text } }
Array.new(4) do
  Thread.new do
    while (i = begin; jobs.pop(true); rescue ThreadError; nil; end)
      path = File.join(build, "m#{seed}_#{i}.rb")
      src = MethodValueProgram.new(Random.new(seed * 100_003 + i)).source
      File.write(path, src)
      begin
        json = JSON.generate(SpinelAst.program(src, path), max_nesting: 0)
      rescue SpinelAst::Unsupported => e
        lock.synchronize { tally["読めない: #{e.message.sub(/ \(line.*/, "")}"] += 1 }
        next
      end
      c = run_cruby(path, timeout: 20)
      l = run_lean(json, "cruby", timeout: 60)
      stopped = l.exc.to_s == "LeanOutOfModel"
      got, want = l.stdout.lines, c.stdout.lines
      same = stopped ? want[0, got.size] == got : l.to_h == c.to_h
      lock.synchronize { tally[same ? stopped ? "途中まで一致（対象外で止まる）" : "一致" : "不一致"] += 1; bad += 1 unless same }
      unless same
        at = want.zip(got).index { |a, b| a != b } || want.size
        report.("method-value-check: #{path} が違う（#{at + 1} 行目から）\n  CRuby:  #{want[at].inspect}\n  意味論: #{got[at].inspect} #{l.exc}")
      end
      next unless spinel

      s = run_spinel(path, build, timeout: 60)
      report.("Spinel が CRuby と違う: #{path}") if s.to_h != c.to_h
    end
  end
end.each(&:join)

tally.sort_by { |_, n| -n }.each { |k, n| puts "  #{n} #{k}" } if ENV["VERBOSE"]
abort "method-value-check: 失敗（#{bad} 本）" if bad.positive?
abort "method-value-check: 一致したものが少なすぎる（#{tally["一致"]} / #{count}）" if tally["一致"] * 5 < count
puts "method-value-check: ok（#{count} 本のうち、一致 #{tally["一致"]}、対象外で止まるまで一致 #{tally["途中まで一致（対象外で止まる）"]}）"
