# frozen_string_literal: true

# 次の書き換えの、ランダムな差分テスト（docs/decisions/2026-12-25-splat-and-super.md）。
#
#   $CRUBY harness/splat_super_check.rb [--seed N] [--count N] [--kind splats]
#
# - to_a を定義したクラスがあるファイルの `[*x]`・`a, b = *x`・`o.x, o.y = *x`・`return *x`・`f(*x)`
# - 中身のないクラスを間にはさんだ例外クラスの継承
# - 自分で定義した `method`・`class` などの中の super（モジュールの中も）
# - String・Array を継承したクラスの条件つきの def と、条件の中で開き直した組み込みのクラス
# - 開き直した組み込みのクラスの中の `to_enum(:m)`
#
# 書き換えの前と後を CRuby で動かし、意味論でも動かして、出力と終了のしかたが同じかを比べる。

require "etc"
require "optparse"
require_relative "runners"
require_relative "source_rewrite"
require_relative "rewrite_output"

KINDS = %i[splats splats errors supers conditional reopened walks forms].freeze
opts = { seed: 1, count: 100, kinds: KINDS }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
  o.on("--kind KIND", KINDS.uniq) { opts[:kinds] = [_1] }
end.parse!

class SplatSuperProgram
  TO_A = ["[1, 2, 3]", "[]", "nil", "@n", "@n ? [@n, :k] : nil", "[@n] + [0]", "super", "[[1, 2], nil]", "\"s\"", "($box.bump; [@n, 1])", "($box.bump; [@n, 1])"].freeze
  # to_a が、ほかの引数の値を変える形
  BOX = "class Box\ndef initialize = (@k = 1; @xs = [1])\ndef bump = (@k += 1; @xs << @k)\ndef rest(a, *b) = [a, b]\n" \
        "def mix(x) = [*@xs, *x, @k]\ndef lead(x) = rest(@k, *x)\ndef pair(x) = rest(*@xs, *x)\ndef tail(x) = rest(*x, @k)\ndef add(x) = [0].push(@k, *x)\nend\n$box = Box.new"
  CONDITIONS = ["ARGV.empty?", "ARGV.size > 3", "$n == 1", "ARGV.size < 5"].freeze
  # 名前、引数の並び、本体、呼び出し
  STRING = [["upcase", "", "\"U\" + reverse", ["upcase"]], ["center", "(n, pad = \"-\")", "[n, pad, length]", ["center(5)", "center(6, \"*\")"]],
            ["squeeze", "(*a)", "[:sq, a]", ["squeeze", "squeeze(\"l\")"]], ["zork", "", "length * 2", ["zork"]], ["tr", "(a, b)", "[a, b]", ["tr(\"l\", \"m\")"]]].freeze
  ARRAY = [["rotate", "(n = 1)", "[:rot, n]", ["rotate", "rotate(2)"]], ["sum", "(&b)", "b ? b.call(9) : 0", ["sum", "sum { |x| x + 1 }"]], ["reverse", "", "[length]", ["reverse"]],
           ["zork", "(k)", "[k, length]", ["zork(1)"]]].freeze
  INTEGER = [["pred", "", "self * 10", ["pred"]], ["gcd", "(o)", "[self, o]", ["gcd(4)"]], ["digits", "(b = 10)", "[b]", ["digits", "digits(2)"]], ["zork", "", "self + 1", ["zork"]]].freeze

  def initialize(rng, kinds) = (@rng, @kinds = rng, kinds)

  def pick(list) = list[@rng.rand(list.size)]
  def chance(p) = @rng.rand < p

  def source = "$n = #{@rng.rand(3)}\n#{send(pick(@kinds))}\n"

  private

  def tried(code) = "begin\np(#{code})\nrescue StandardError => e\np e.class, e.message\nend"

  def splats
    out = Array.new(@rng.rand(1..3)) do |i|
      up = i.positive? && chance(0.4) ? " < T#{i - 1}" : ""
      body = pick(TO_A)
      body = "[7]" if body == "super" && up.empty?
      way = @rng.rand(6)
      head = "class T#{i}#{up}\nattr_accessor :n, :x, :y\ndef initialize(n) = @n = n\ndef inspect = \"T#{i}\"\n"
      next "#{head}attr_reader :to_a\ndef fill(v) = (@to_a = v; self)\nend" if way == 0 && up.empty?
      next "#{head}def list = #{body == "super" ? "[]" : body}\nalias to_a list\nend" if way == 1
      next "#{head}end" if way == 2

      "#{head}def to_a = #{body}\nend"
    end
    out << "def all(x) = [*x]\ndef mid(x) = [0, *x, 9]\ndef ret(x)\nreturn *x\nend\ndef two(x)\na, b = *x\n[a, b]\nend\ndef head(x)\na, *b = *x\n[a, b]\nend\n" \
           "def last(x)\n*a, b = *x\n[a, b]\nend\ndef put(o, x)\no.x, o.y = *x\n[o.x, o.y]\nend\ndef at(h, x)\nh[:a], *h[:b] = 1, *x\nh\nend\ndef given(*a) = a\ndef pass(x) = given(*x)\ndef both(x) = given(1, *x, 2)\ndef var(x)\nv = *x\nv\nend\ndef each_of = [*yield]" << BOX
    values = Array.new(out.size - 2) { |i| "T#{i}.new(#{pick(["1", "nil", "[4, 5]", ":s"])})" } + ["5", "nil", "[1, [2]]", "{ k: 1 }", "1..3", "\"s\""]
    Array.new(@rng.rand(5..9)) do
      x = pick(values)
      f = pick(%w[all mid ret two head last put at pass both var each_of])
      next out << tried("$box.#{pick(%w[mix lead pair tail add])}(#{x})") if chance(0.3)

      out << tried({ "put" => "put(T0.new(0), #{x})", "at" => "at({}, #{x})", "each_of" => "each_of { #{x} }" }.fetch(f, "#{f}(#{x})"))
    end
    out.join("\n")
  end

  def errors
    names = Array.new(@rng.rand(2..4)) { "E#{_1}" }
    out = names.each_with_index.map do |c, i|
      up = i.zero? ? pick(%w[StandardError ArgumentError]) : names[@rng.rand(i)]
      next "class #{c} < #{up}\n#{"\n" * @rng.rand(2)}end" if chance(0.5)
      next "class #{c} < #{up}; end" if chance(0.3)

      "class #{c} < #{up}\ndef #{pick(%w[show code])} = [\"#{c}\", message]\nend"
    end
    names.each { |c| out << tried("#{c}.new(\"m\").#{pick(%w[show code message])}") << "begin\nraise #{c}, \"x\"\nrescue #{pick(names)} => e\np e.class, e.message\nrescue StandardError => e\np [:other, e.class]\nend" }
    out.join("\n")
  end

  def supers
    m, call, args = pick([["method", "method(:keep).call(2)", "(n)"], ["method", "method(:other).call(3)", "(n)"], ["class", "class", ""], ["equal?", "equal?(1)", "(o)"], ["instance_variable_get", "instance_variable_get(:@a)", "(n)"]])
    sup = -> { m == "method" ? pick(["super", "(n == :other ? super(:keep) : super)", "super(:keep)"]) : pick(["super", args.empty? ? "super()" : "super"]) }
    wrap = -> { m == "method" ? "($n += 1; #{sup.call})" : "[#{pick(%w[:a :b])}, #{sup.call}]" }
    out = ["module M\ndef #{m}#{args} = #{wrap.call}\nend", "class B\ndef initialize = @a = 5\ndef keep(x) = x + 1\nend"]
    out << "class C#{pick(["", " < B"])}\n#{"include M\n" if chance(0.7)}def keep(x) = x * 4\n#{"def #{m}#{args} = #{wrap.call}\n" if chance(0.5)}end"
    out << "class D < C\n#{"def #{m}#{args} = #{wrap.call}\n" if chance(0.4)}def go = #{"self." if m != "method"}#{call}\nend"
    %w[B.new C.new D.new].each { |o| out << tried("#{o}.#{call}") }
    (out << tried("D.new.go") << "p $n").join("\n")
  end

  def conditional
    list = chance(0.5)
    ms = (list ? ARRAY : STRING).sample(2, random: @rng)
    out = ["class S < #{list ? "Array" : "String"}"]
    ms.each { |n, ps, body, _| out << "def #{n}#{ps} = #{body} #{pick(%w[if unless])} #{pick(CONDITIONS)}" }
    out << "end\ns = S.new(#{list ? "[3, 1, 2]" : "\"hello\""})"
    ms.each { |_, _, _, calls| calls.each { |c| out << tried("s.#{c}") } }
    out.join("\n")
  end

  def reopened
    k, ms, v = pick([["String", STRING, "\"hello\""], ["Array", ARRAY, "[3, 1, 2]"], ["Integer", INTEGER, "12"]])
    ms = ms.sample(@rng.rand(1..2), random: @rng)
    calls = ms.flat_map { |_, _, _, c| c }
    show = "def show(v)\n#{calls.map { |c| "begin\np v.#{c}\nrescue NoMethodError\np :none\nend" }.join("\n")}\nend"
    opened = "class #{k}\n#{ms.map { |n, ps, body, _| "def #{n}#{ps} = #{body}" }.join("\n")}\nend"
    again = "class #{k}\ndef #{ms[0][0]}#{ms[0][1]} = :again\nend"
    [show, "show(#{v})", "if #{pick(CONDITIONS)}", opened, "end", "show(#{v})", *(["if #{pick(CONDITIONS)}", again, "end", "show(#{v})"] if chance(0.5))].join("\n")
  end

  def walks
    k, v = pick([["Array", "[1, 2, 3, 4]"], ["Array", "[]"], ["Integer", "4"]])
    each = k == "Array" ? "each" : "self.times"
    body = pick(["#{each} { |x| yield x if x.odd? }", "#{each} { |x| yield x }\nself", "yield 7\n#{each} { |x| yield x + 1 }"])
    use = pick(["to_a", "map { |x| x * 2 }", "first(2)", "select(&:odd?)", "with_index.to_a", "include?(3)", "class", "sum"])
    ["class #{k}\ndef walk\nreturn #{pick(%w[to_enum enum_for])}(:walk) unless block_given?\n#{body}\nend\nend", "#{v}.walk { |x| p x }", tried("#{v}.walk.#{use}"), "e = #{v}.walk", tried("e.#{pick(["to_a", "map { |x| [x] }", "count"])}")].join("\n")
  end

  # `*` の付いた Range・Enumerator と、`Hash[*xs]`・`attr_accessor(*NAMES)`（source_rewrite_splat_forms.rb）
  def forms
    xs = pick(["[1, 2, 3, 4]", "[]", "[:a, 1]", '["k", 1, "k", 2, 5]', "[{ a: 1 }]", "[[[1, 2], [3]]]", "[[[1, 2, 3]]]", "[[4]]", "[[:s]]", "[nil]", "[[[]]]"])
    splat = lambda do
      pick(['*"a".."e"', '*("a"..."d")', '*"y".."ab"', '*"c".."a"', "*(1..)", "*(..3)", "*1..3", "*xs", "*xs.each_slice(2)", "*xs.each_cons(#{pick([1, 2, 0])})", "*xs.each_with_index", '*"xyz".each_char',
            "*1.upto(#{@rng.rand(4)})", "*3.downto(1)", "*1.step(7, #{@rng.rand(1..3)})", "*2.times", "*xs.reverse_each", "*w.each_slice(2)", "*(w.each_with_index)", "7", "*nil"])
    end
    out = ["class Walk\ninclude Enumerable\ndef each = (yield 1; yield 2; yield 3)\nend", "w = Walk.new", "xs = #{xs}", "def take(*r) = [r.size, r]"]
    3.times { out << tried(pick(["[#{splat.call}, #{splat.call}]", "[#{splat.call}]", "take(#{splat.call})", "take(0, #{splat.call}, #{splat.call})"])) }
    out << "def table(*r) = Hash[*r]" << tried(pick(["Hash[*xs]", "table(*xs)", "Hash[:z, 0, *xs]", "Hash[*xs, *xs]", "table(#{pick(["1, 2", "[[1, 2]]", "{ b: 2 }", "3", '"q"', ""])})"]))
    names = %w[aa bb cc].first(@rng.rand(1..3))
    list = pick(["%i[#{names.join(" ")}]", "%w[#{names.join(" ")}]"])
    held, freeze = pick([["NAMES", ".freeze"], ["names", ""], ["NAMES", ""]])
    single = chance(0.6)
    out << "#{pick(%w[class module]).then { |k| single ? k : "class" }} Held\n#{held} = #{list}#{freeze}\n#{"singleton_class." if single}attr_#{word = pick(%w[accessor writer reader])}(*#{held}#{pick(["", ", :dd"])})\ndef self.set(v) = @aa = @bb = @cc = @dd = v\ndef put(v) = @aa = @bb = @cc = @dd = v\nend"
    out << (single ? "Held.set(5)" : "k = Held.new\nk.put(5)")
    k = single ? "Held" : "k"
    out << "#{k}.aa = 3" unless word == "reader"
    out << "p #{k}.aa" unless word == "writer"
    out.join("\n")
  end
end

rng = Random.new(opts[:seed])
compare_rewrites("splat-super-check", Array.new(opts[:count]) { SplatSuperProgram.new(rng, opts[:kinds]).source }, "種 #{opts[:seed]}")
