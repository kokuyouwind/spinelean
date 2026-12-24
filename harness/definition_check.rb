# frozen_string_literal: true

# 定義の書き方の書き換えの、ランダムな差分テスト（docs/decisions/2026-12-24-dynamic-definitions.md）。
#
#   $CRUBY harness/definition_check.rb [--kind KIND] [--seed N] [--count N]
#
# dynamic: 条件・繰り返し・式・メソッドの中の def と class（source_rewrite_dynamic_defs.rb）、
# names: 組み込みのメソッドと同じ名前のトップレベルの def、前に開いた本体や上のクラスのメソッドの alias（source_rewrite_top_names.rb）、
#        グローバル変数の alias（source_rewrite_global_alias.rb）、クラスの外からの `def C.f`・`class << C`（source_rewrite_forms.rb）。
# 書き換えの前と後を CRuby で動かし、意味論でも動かして、出力と終了のしかたが同じかを比べる。

require "etc"
require "optparse"
require_relative "runners"
require_relative "source_rewrite"
require_relative "rewrite_output"

opts = { kind: "dynamic", seed: 1, count: 300 }
OptionParser.new do |o|
  o.on("--kind KIND", %w[dynamic names]) { opts[:kind] = _1 }
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class RandomDefinitions
  def initialize(rng) = @rng = rng

  def pick(list) = list[@rng.rand(list.size)]
  def chance(p) = @rng.rand < p
  def guard(body) = "begin\n#{body}\nrescue NoMethodError, NameError, ArgumentError => e\np e.class, e.message\nend"
end

class DynamicProgram < RandomDefinitions
  CONDITIONS = ["$n > 1", "$n.even?", "[1, 2].sum == 3", "$n == 0", "ARGV.empty?", "ARGV.size > 3"].freeze
  PARAMS = [["", ""], ["", ""], ["(a)", "a"], ["(a)", "a"], ["(b)", "b"], ["(a, b = 2)", "[a, b]"], ["(*a)", "a"]].freeze

  def source
    @count = 0
    # 名前ごとに、引数の数はだいたいそろえる
    @params = Hash.new { |h, k| h[k] = pick(PARAMS) }
    @classes = ["A"]
    @defined = []
    out = ["$n = 1"]
    out << "class A\n#{Array.new(@rng.rand(0..2)) { method }.join("\n")}\nend"
    if chance(0.6)
      @classes << "B"
      out << "class B < A\n#{Array.new(@rng.rand(0..2)) { chance(0.4) ? wrapped(method) : method }.join("\n")}\nend"
    end
    Array.new(@rng.rand(3..7)) { out << statement }
    "#{out.join("\n")}\n"
  end

  private

  def statement
    case @rng.rand(10)
    when 0..2 then use
    when 3 then "$n += 1"
    when 4, 5 then wrapped(chance(0.5) ? top : "class #{pick(@classes)}\n#{method}\nend")
    when 6 then "class #{pick(@classes)}\n#{chance(0.6) ? wrapped(method) : method}\nend"
    when 7
      n = @count += 1
      "def set#{n}\n#{top}\nend\n#{"set#{n}\n" if chance(0.7)}#{use}"
    when 8
      n = @count += 1
      "z#{n} = #{[-> { "[1, (#{one_class}; 0)]" }, -> { "(#{top}) if #{pick(CONDITIONS)}" }, -> { "-> { #{top} }.call" }][@rng.rand(3)].call}\np z#{n}"
    else fresh
    end
  end

  # 前に定義のない、条件の中のクラス
  def fresh
    name = "C#{@count += 1}"
    "if #{pick(CONDITIONS)}\nclass #{name}\ndef m = #{value}\n#{"def self.s = #{value}\n" if chance(0.3)}end\nend\n#{guard("p #{name}.new.m")}#{"\nclass #{name}\ndef m = #{value}\nend\np #{name}.new.m" if chance(0.4)}"
  end

  def one_class = "class #{pick(@classes)}; #{method}; end"

  def wrapped(body)
    c = pick(CONDITIONS)
    case @rng.rand(8)
    when 0, 1 then "if #{c}\n#{body}\nend"
    when 2 then "unless #{c}\n#{body}\nend"
    when 3 then body.include?("\n") ? "if #{c}\n#{body}\nelse\n$n += 1\nend" : "(#{body}) if #{c}"
    when 4 then "[1, 2].each { |i| #{body.gsub("\n", "; ")} if i == $n }"
    when 5 then "begin\n#{body}\nensure\n$n += 1\nend"
    when 6 then "case $n\nwhen 1 then #{body.gsub("\n", "; ")}\nelse 0\nend"
    else "begin\nraise \"x\" if #{c}\n#{body}\nrescue\n$n += 2\nend"
    end
  end

  def value = pick(["#{@count += 1}", ":v#{@count += 1}", "\"s#{@count += 1}\"", "[$n, #{@count += 1}]"])

  def definition(name, over: false)
    ps, v = @params[name]
    ps, v = pick(PARAMS) if chance(0.15)
    v = "nil" if v.empty?
    body = pick([value, "[#{v}, #{value}]", "(y = #{value}; [y, #{v}])"])
    body = "[super, #{value}]" if over
    @defined |= [name]
    "def #{name}#{ps} = #{body}"
  end

  def method = definition(pick(%w[m m k self.s]), over: chance(0.1))

  def top = definition(pick(%w[f f g]))

  def call(name) = "#{name}#{pick(["", "(1)", "(1)", "(1, 5)"])}"

  # 定義がどこかにある名前だけを呼ぶ（呼ぶところより後のことも、動かないこともある）
  def use
    return "p $n" if @defined.empty?

    name = pick(@defined)
    guard(case name
          when "f", "g" then "p #{call(name)}"
          when "self.s" then "p #{pick(@classes)}.#{call("s")}"
          else "p #{pick(@classes)}.new.#{call(name)}"
          end)
  end
end

class NamesProgram < RandomDefinitions
  NAMES = { "size" => "size(3)", "call" => "call(:a, 1)", "integer?" => "integer?(2)", "fail" => "fail(\"m\")", "puts" => "puts(4)", "loop" => "loop(5)", "succ" => "succ(6)", "open" => "open(\"f\")",
            "throw" => "throw(:t, 8)", "format" => "format(9)" }.freeze

  def source
    @count = 0
    tops = NAMES.keys.sample(@rng.rand(1..3), random: @rng)
    out = ["$a = 1", "$list = []"]
    out << "module M\ndef mix(a = 1) = [:mix, a]\n#{"def base = :module" if chance(0.4)}\nend"
    out << "class A\nLIMIT = 3\nattr_accessor :v\ndef initialize(v = 0) = @v = v\ndef base(a = 2, *r) = [:base, a, r, @v]\n#{"include M" if chance(0.5)}\nend"
    out << "class B < A\n#{"def base(a = 5) = [:sub, a]" if chance(0.4)}\nend"
    tops.each { |t| out << "def #{t}(*a) = [:#{%w[own mine top][@rng.rand(3)]}, a]" }
    out << "def through(x) = #{pick(tops.map { NAMES[_1] })}"
    Array.new(@rng.rand(3..7)) { out << statement(tops) }
    out << "p $a, $list"
    "#{out.join("\n")}\n"
  end

  private

  def statement(tops)
    n = @count += 1
    c = pick(%w[A B])
    case @rng.rand(9)
    when 0, 1 then "p(#{NAMES[pick(tops)]})"
    when 2 then "p through(1)"
    when 3 then "class #{c}\n#{pick(["alias al#{n} base", "alias_method :al#{n}, :base", "alias_method \"al#{n}\", \"v\"", "alias al#{n} v"])}\nend\np #{pick([c, "B"])}.new(7).al#{n}"
    when 4 then "class #{c}\ndef base(a = 0, b = 1) = [:again, a, b, v]\nend\np #{c}.new.base"
    when 5 then "$b#{n} = 5\nalias $c#{n} $b#{n}\n$c#{n} += #{n}\n$list << $b#{n} << \"\#{$c#{n}}\"\n$b#{n} = nil\np $c#{n}"
    when 6 then "def #{c}.f#{n}(a = #{n}) = [name, a, #{pick(["new.v", ":z"])}]\np #{pick([c, "B"])}.f#{n}"
    when 7 then "class << #{c}\ndef g#{n} = [self, #{n}]\n#{"alias h#{n} g#{n}\n" if chance(0.5)}end\np #{pick([c, "B"])}.g#{n}"
    else "o#{n} = #{c}.new(#{n})\ndef o#{n}.only(a) = [a, v]\np o#{n}.only(2), o#{n}.base"
    end
  end
end

make = { "dynamic" => DynamicProgram, "names" => NamesProgram }.fetch(opts[:kind])
rng = Random.new(opts[:seed])
compare_rewrites("definition-check（#{opts[:kind]}）", Array.new(opts[:count]) { make.new(rng).source }, "種 #{opts[:seed]}")
