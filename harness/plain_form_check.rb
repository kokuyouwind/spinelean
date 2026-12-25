# frozen_string_literal: true

# 小さな書き方・トップレベルの `public def` と `define_method`・組み込みのクラスの演算子の置き換え（docs/decisions/2026-12-25-plain-forms.md）の
# ランダムな差分テスト。
#
#   $CRUBY harness/plain_form_check.rb [--seed N] [--count N]
#
# 組み込みのクラスの置き換えは、呼び出しをメソッドに入れ、置き換えの前と後の両方で、いろいろなクラスの値に呼ぶ。

require_relative "random_compare"

seed = 1
count = 160
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/plain_form_check.rb [--seed N] [--count N]"
  end
end

class PlainFormProgram
  PARTS = %i[redefined redefined redefined negated splatted spliced stored caught shared supers attributes evaluated].freeze
  TRY = "def try\n  p yield\nrescue ArgumentError, NoMethodError, TypeError, IndexError => e\n  puts \"\#{e.class}: \#{e.message.lines.first}\"\nend"

  def initialize(rng) = @rng = rng

  def source = [TRY, *Array.new(2) { pick(PARTS) }.uniq.map { send(_1) }].join("\n")

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def int = @rng.rand(6)
  def some(n, &) = Array.new(n, &)

  # --- 前に呼んだ後で置き換える ---

  VALUES = { Integer: %w[3 0 -2], Array: ["[1, 2]", "[]", "[3, 1, 2]"], String: ["\"ab\"", "\"\"", "\"b\""], Symbol: %w[:a :zz], Hash: ["{ 1 => 2 }"], NilClass: %w[nil], TrueClass: %w[true], FalseClass: %w[false], Float: %w[1.5 2.0] }.freeze
  BINARY = { Integer: %i[+ - * < > <= >= << & | % >> ^], Array: %i[+ - & | << *], String: %i[+ * << % < >], Float: %i[+ - * < >] }.freeze
  UNARY = { Integer: %i[even? succ abs pred zero?], Array: %i[size first last reverse empty?], String: %i[size upcase reverse empty? downcase], Symbol: %i[size upcase succ], Hash: %i[size keys empty?] }.freeze

  def value(k = pick(VALUES.keys)) = pick(VALUES[k])

  def redefined
    binary = @rng.rand(2).zero?
    k = pick((binary ? BINARY : UNARY).keys)
    m = pick((binary ? BINARY : UNARY)[k])
    call = binary ? "a #{m} b" : "a.#{m}"
    ps = binary ? "(o)" : ""
    body = pick([":new", "[:new, self]", binary ? "[o, self]" : "self", "super", "$n += 1; $n", *("old(#{"o" if binary})" if @rng.rand(3).zero?)])
    body = ":new" if body == "super"
    keep = "alias old #{m}\n  " if body.start_with?("old")
    define = "class #{k}\n  #{keep}def #{m}#{ps}\n    #{body}\n  end\nend"
    define = "class #{k}\n  def #{m}#{ps} = #{body}\nend\nclass #{k}\n  def #{m}#{ps} = :again\nend" if keep.nil? && @rng.rand(8).zero?
    asks = -> { some(3) { "try { rd(#{@rng.rand(3) < 2 ? value(k) : value}, #{@rng.rand(3) < 2 ? value(k) : value}) }" }.join("\n") }
    direct = binary ? "#{value(k)} #{m} #{value(k)}" : "#{value(k)}.#{m}"
    ["$n = 0", "def rd(a, b) = (#{call})", *(asks.() if @rng.rand(4) > 0), define, asks.(), "try { #{direct} }"].join("\n")
  end

  # --- `!` と `=~` ---

  def negated
    k = pick(%i[NilClass TrueClass FalseClass Integer String])
    body = pick([":not", "[:not, self]", "super", "nil", "true"])
    uses = some(3) { pick(["!a", "!!a", "(not a)", "(!a ? 1 : 2)", "[a, 1].map { |x| !x }", "(a ? 1 : 2)", "!(a && true)", "(puts 0 unless a)"]) }
    ["def ng(a) = [#{uses.join(", ")}]", *("p ng(#{value})" if @rng.rand(2).zero?), "class #{k}\n  def ! = #{body}\nend", *some(3) { "p ng(#{value(pick([k, k, :Symbol, :NilClass, :TrueClass]))})" }].join("\n")
  end

  # --- `*xs` で呼ぶ、足したメソッド ---

  def splatted
    ps = pick(["a", "a, b", "a, b = 5", "a, *r", "a = 1, *r", "*r", "a, b, *r"])
    k = pick(%w[Object Integer Array String])
    head = k == "Object" && @rng.rand(2).zero? ? "public def sp(#{ps}) = [self.class, #{ps.gsub(/ = \d|\*/, "")}]" : "class #{k}\n  def sp(#{ps}) = [self.class, #{ps.gsub(/ = \d|\*/, "")}]\nend"
    args = -> { some(1 + @rng.rand(2)) { pick(["*xs", "*[#{int}]", "*[]", int.to_s, "*ys"]) }.join(", ") }
    recv = { "Object" => ["7", "[1]", "\"s\"", "nil"], "Integer" => %w[7], "Array" => ["[1]"], "String" => ["\"s\""] }[k]
    ["xs = [#{some(@rng.rand(3)) { int }.join(", ")}]\nys = [8]", head, *some(4) { "try { #{pick(recv)}.sp(#{args.()}) }" }].join("\n")
  end

  # --- 配列の中の `**h` と `*X.new` ---

  def spliced
    items = -> { [*some(@rng.rand(3)) { pick([int.to_s, "*[#{int}, 2]", "*Sx.new(#{int})", "note(#{int})", "*xs"]) }, *(pick(["**hs", "**{}", "**hs, z: #{int}", "k: 1, **hs"]) if @rng.rand(2).zero?)].join(", ") }
    ["class Sx\n  def initialize(n) = @n = n\n  def to_a\n    puts \"to_a\"\n    [@n, :x]\n  end\nend", "def note(x) = (puts(x); x)", "xs = [#{int}]\nhs = {#{pick(["", "a: 1", "\"s\" => 2, b: 3"])}}", *some(3) { "p([#{items.()}])" }, "p hs, xs"].join("\n")
  end

  # --- `x[*i] = v` ---

  def stored
    x = pick(["[1, 2, 3]", "{ 0 => 1 }", "\"hello\".dup", "[]"])
    v = x.include?("hello") ? "\"Z\"" : pick([int.to_s, "[7, 8]", "nil"])
    out = some(3) do
      pick(["try { x[*i] = #{v} }", "i = [#{int}]", "i = [#{int}, #{int}]", "i = []", "x[*i], q = #{v}, 4\np q", "q, x[*i] = 4, #{v}\np q", "try { x[#{int}, *i] = #{v} }", "x[0, 1] ||= #{v}", "x[9, 1] ||= #{v}"])
    end
    ["x = #{x}\ni = [#{int % 3}]", *out.map { |s| s.start_with?("x[", "q, ") ? "begin\n  #{s.gsub("\n", "\n  ")}\nrescue ArgumentError, IndexError, TypeError, NoMethodError => e\n  puts e.class\nend" : s }, "p x, i"].join("\n")
  end

  # --- 印のない catch ---

  def caught
    body = pick(["throw t, #{int}; 9", "throw t", "#{int}", "[1, 2, 3].each { |x| throw t, x if x == #{int} }; :end", "u = 1; u += #{int}; throw(t, u) if u > 3; u", "raise \"in\"", "catch { |s| throw #{pick(%w[s t])}, 1 }; :after"])
    once = "begin\n  p(catch { |t| #{body} })\nrescue => e\n  p e.message\nend"
    pick([once, "def cg(n) = catch { |t| #{body} }\n2.times { |i| p((cg(i) rescue :err)) }", "2.times { |i| p((catch { |t| #{body} } rescue :err)) }"])
  end

  # --- トップレベルの define_method ---

  def shared
    ps = pick(["", "|a|", "|a, b = 2|", "|*a|", "|a = v|"])
    body = pick(["v", "v += 1", "w = 3; w + v", "[v].map { |x| x * 2 }", "self.class", "return v if v > 2; :small", *("a" unless ps.empty?), "v = a.to_s.size; v"])
    body = "v" if ps.empty? && body.include?("a.to_s")
    calls = some(3) { pick(["try { dm }", "try { dm(#{int}) }", "v += 2", "p v", "try { dm(#{int}, #{int}) }", "[1].each { try { dm(v) } }"]) }
    "v = #{int}\ndefine_method(:dm) { #{ps} #{body} }\n#{calls.join("\n")}\np v"
  end

  # --- super ---

  def supers
    if @rng.rand(2).zero?
      ps = pick(["a, b = 2, c", "a = 1, c", "a, b = 2, *r, c", "*r, c", "a = 1, b = 3, c, d"])
      pre = pick(["", "c = [c]; ", "#{ps[0]} = 0; "].reject { _1.start_with?("* ") || _1.start_with?("*") })
      ["class Sa\n  def sm(*xs) = xs\nend\nclass Sb < Sa\n  def sm(#{ps})\n    #{pre}super\n  end\nend", *some(3) { "try { Sb.new.sm(#{some(1 + @rng.rand(5)) { int }.join(", ")}) }" }].join("\n")
    else
      body = pick(["a", "[a, 1]", "a.to_s + \"!\"", "self.name"])
      up = pick(["super", "super(...)"])
      "class Sc\n  def self.sf(a) = #{body}\nend\nclass Sd < Sc\n  def self.sf(...) = #{up}\nend\nclass Se < Sd; end\np Sd.sf(#{int}), Sc.sf(#{int}), Se.sf(#{int})"
    end
  end

  # --- 組み込みのクラスの attr_* と `f=` ---

  def attributes
    k = pick(%w[Hash Array Integer Symbol])
    v = { "Hash" => "{ 1 => 2 }", "Array" => "[1]", "Integer" => "5", "Symbol" => ":s" }[k]
    kind = %w[Hash Array].include?(k) ? pick(%w[attr_accessor attr_reader attr_writer]) : "attr_reader"
    uses = some(4) { pick(["o.at = #{int}", "try { o.at }", "try { q.at }", "try { (q.at = #{int}) }", "p o == q", "try { Own.new.at }"]) }
    uses.reject! { _1.include?("at =") } if kind == "attr_reader"
    uses.reject! { _1.include?("at }") } if kind == "attr_writer"
    "class #{k}\n  #{kind} :at\nend\nclass Own\n  attr_reader :at\n  def initialize = @at = 3\nend\no = #{v}\nq = #{v}\n#{uses.join("\n")}\np o"
  end

  # --- `[A, B].each { |k| k.class_eval("…") }`・`itself` ---

  def evaluated
    if @rng.rand(2).zero?
      ks = %w[Integer String NilClass Symbol Array].sample(2, random: @rng)
      body = pick(["def ce = @zz", "def ce(x = 1) = [self, x]", "def ce = raise(ArgumentError, \"ce\")"])
      "[#{ks.join(", ")}].each do |k|\n  k.class_eval(#{body.dump})\nend\n#{ks.map { |k| "try { #{value(k.to_sym)}.ce }" }.join("\n")}"
    else
      "class Object\n  def me2 = itself\nend\nclass It\n  def itself = :own\nend\nclass Jt < It; end\nclass Kt; end\np It.new.me2, Jt.new.me2, Kt.me2, #{value}.me2, It.me2"
    end
  end
end

rng = Random.new(seed)
RandomCompare.compare("plain-form-check", seed, Array.new(count) { PlainFormProgram.new(rng).source })
