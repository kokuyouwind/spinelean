# frozen_string_literal: true

# クラス変数・式やループの中の class の本体・`const_missing`・`binding`・リテラルの値（docs/decisions/2026-12-25-class-statements.md）の
# ランダムな差分テスト。
#
#   $CRUBY harness/class_statement_check.rb [--seed N] [--count N]
#
# クラス変数は、1〜3個のクラスとモジュールを継承・include でつなぎ、読む・書く・`||=`・`+=`・`defined?`・多重代入・名前で読み書きする
# メソッドを、値が入る前と後に呼ぶ。

require_relative "random_compare"

seed = 1
count = 160
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/class_statement_check.rb [--seed N] [--count N]"
  end
end

class ClassStatementProgram
  PARTS = %i[variables variables variables loops values missing bindings literals].freeze

  def initialize(rng) = @rng = rng

  def source = Array.new(2) { pick(PARTS) }.uniq.map { send(_1) }.join("\n")

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def int = @rng.rand(6)
  def value = pick([int.to_s, "nil", "false", "[#{int}]", "\"s#{int}\"", "$log.size", ":k#{int}"])

  # --- クラス変数 ---

  def variables
    @made = 0
    @methods = Hash.new { |h, k| h[k] = [] }
    shapes = [["class Ca", "class Cb < Ca"], ["module Ca", "class Cb\n  include Ca"], ["class Ca", "class Cb"], ["class Ca", "class Cb < Ca", "class Cc < Cb"], ["class Ca", "class Ca::Cb"],
              ["class Ca", "class Cb < Ca", "class Ca"], ["module Ca"], ["class Ca"]]
    heads = pick(shapes)
    names = heads.map { _1[/(?:class|module) ([\w:]+)/, 1] }
    bodies = heads.zip(names).map { |h, k| "#{h}\n#{Array.new(2 + @rng.rand(3)) { indent(statement(k)) }.join("\n")}\nend" }
    calls = Array.new(6) { [k = pick(names), *pick([*@methods[k], nil])] }.select { _1.size == 2 }.map { |k, m| "try { #{k}.#{m} }" }
    ["$log = []", "def try\n  p yield\nrescue NameError, TypeError => e\n  puts \"\#{e.class}: \#{e.message.sub(/ for .*/, \"\")}\"\nend", *bodies, *calls].join("\n")
  end

  def indent(s) = s.gsub(/^/, "  ")

  def statement(k)
    v = pick(%w[@@va @@va @@vb])
    case @rng.rand(10)
    when 0..2 then "#{v} = #{value}"
    when 3 then "@@va, @@vb = #{value}, #{value}"
    when 4 then "#{v} ||= #{value}"
    when 5 then "$log << (defined?(#{v}) ? #{v} : :none)"
    else method(k, v)
    end
  end

  def method(k, v)
    m = "m#{@made += 1}"
    @methods[k] << m
    body = pick([v, v, v, "#{v} = #{value}", "#{v} ||= #{value}", "#{v} &&= #{value}", "#{v} += #{int}", "defined?(#{v})", "[#{v}, #{v} = #{int}, #{v}]", "[1, 2].map { |i| #{v} = i; #{v} }",
                 "(@@va, @@vb = @@vb, @@va)", "class_variable_get(:#{v})", "class_variable_set(:#{v}, #{value})", "class_variable_defined?(:#{v})", "(#{v} rescue :unset)", "\"<\#{#{v}}>\""])
    "def self.#{m} = #{body}"
  end

  # --- 式・ループの中の class ---

  def loops
    out = pick(["next", "break", "next if $i == 1", "break if $i == 1", "$out << $i"])
    inner = pick(["$out << :in", "class In1; $out << :deep; #{out}; end", "def lm = 1", "$out << ($i * 2)"])
    last = pick(["$out << :end", "def lz = 2", ""])
    top = pick(["3.times do |i|", "[4, 1, 5].each do |i|", "for i in 0..2 do"])
    "$out = []\n#{top}\n  $out << ($i = i)\n  class Lp\n    #{inner}\n    #{out}\n    #{last}\n  end\n  $out << :after\nend\np $out#{"\np Lp.new.lm" if inner == "def lm = 1"}"
  end

  def values
    body = pick(["1 + #{int}", "@iv = #{int}; @iv + 1", "@@cv = #{int}; @@cv", "def vf = #{int}", "def vf = #{int}; new.vf", "helper(#{int})", "[1, #{int}].map { |x| x * 2 }", "vx = #{int}; vx += 1; vx", "name", "self == Vc", "", ":a; nil",
                 "[#{int}].each { |x| return_of(x) }", "raise \"in body\""])
    before = pick(["class Vc; end", "class Vc; KK = 1; end", "class Vb; end"])
    "#{before}\ndef helper(x) = x + 1\ndef return_of(x) = x\nvx = 40\nbegin\n  vr = (class Vc; #{body}; end)\n  p vr, vx\nrescue => e\n  p e.message\nend"
  end

  # --- const_missing ---

  def missing
    param, shown = pick([["n", "n"], ["*n", "n"]])
    body = pick(["[#{shown}, 1]", "$seen << #{shown}; $seen.size", param == "n" ? "n == :Mb ? 2 : super" : "n.first"])
    before = pick(["", "  Mk = #{int}\n", "  def early = Ma\n"])
    asks = Array.new(4) { pick(%w[Mc::Ma Mc::Mb Mc.new.f Mc.g Md::Ma Md.new.f Md.new.h Mc.const_missing(:Mz)]) }
    <<~RUBY
      $seen = []
      class Mc
      #{before}  def self.const_missing(#{param}) = (#{body})
        def f = Ma
        def self.g = [Mb, 1]
      end
      class Md < Mc
        def h = Mb
      end
      #{asks.map { "begin\n  p #{_1}\nrescue NameError => e\n  puts e.message\nend" }.join("\n")}
    RUBY
  end

  # --- binding ---

  def bindings
    make = pick(["def bm(a) = (t = a * 2; binding)\nbb = bm(#{int})", "def bm(a)\n  t = a + 1\n  $bb = binding\nend\nbm(#{int})", "bb = proc { |a| t = a; binding }.call(#{int})",
                 "class Bc\n  def initialize(a) = @iv = a\n  def bm(a, t = 3) = binding\nend\nbb = Bc.new(1).bm(#{int})"])
    var = make.include?("$bb") ? "$bb" : "bb"
    texts = Array.new(3) { pick(["a", "t", "a + t", "t += 1", "t = a; t", "[a, t].max", "", "@iv", "a.then { |x| x + t }", "self.class", "puts a"]) }
    asks = texts.map { |t| pick(["p eval(#{t.dump}, #{var})", "p #{var}.eval(#{t.dump})", "2.times { p eval(#{t.dump}, #{var}) }"]) }
    "t = 100\na = 50\n#{make}\n#{asks.join("\n")}\np t, a"
  end

  # --- リテラル・定数 ---

  def literals
    pick([
      "\"ab\#{#{int}}c\" =~ /b(\\d)/\nputs $~\nprint $~, \"\\n\"\nputs \"[\#{$~}]\"\n\"z\" =~ /q/\nputs $~\nputs \"[\#{$~}]\"",
      "p \"a\".frozen?, \"a\#{#{int}}\".frozen?, __FILE__.frozen?, \"b\".dup.frozen?",
      "Nk = #{int}\nbegin\n  #{pick(["Nk::Q = 1", "class Nk::Q; end", "nil::Q = 1", "module 3::Q; end"])}\nrescue TypeError => e\n  puts e.message\nend",
      "module Nm; end\np Nm.name\nclass Nn\n  ::Nq = #{int}\nend\np Nq, Object::Nq",
      "class Nx\n  def initialize = @v = #{value.sub("$log.size", "0")}\n  def f = \"<\#@v|\#@w>\"\nend\n$nx = #{int}\np \"\#$nx\", Nx.new.f, :\"s\#$nx\"",
      "def la = #{int}\nalias :\"l\#{\"b\"}\" la\np lb",
      "class Nv; end\nclass Nw; end\nbegin\n  #{pick(["class Nv < Nw; end", "module Nv; end", "class Nv; end"])}\n  puts :fine\nrescue TypeError\n  puts :differs\nend",
      "def lp(&b)\n  yield 1\nensure\n  proc(&b)\nend\nlp { |x| p x }\nbegin\n  lp\nrescue LocalJumpError, ArgumentError => e\n  p e.class\nend"
    ])
  end
end

rng = Random.new(seed)
RandomCompare.compare("class-statement-check", seed, Array.new(count) { ClassStatementProgram.new(rng).source })
