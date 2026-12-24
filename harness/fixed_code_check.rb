# frozen_string_literal: true

# 文面から決まる書き方（docs/decisions/2026-12-25-fixed-code.md）と、`at_exit`・`END`（docs/decisions/2026-12-25-exit-hooks.md）の
# ランダムな差分テスト。
#
#   $CRUBY harness/fixed_code_check.rb [--seed N] [--count N]
#
# `defined?` を、定義の前・後・メソッドの中・条件の中に置いた形、文面の決まった `eval`、終わるときのブロックと例外、条件の `a..b`、
# `/…/o`、`Proc.new(&b)` を、1本に2つずつ入れる。

require_relative "random_compare"

seed = 1
count = 160
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/fixed_code_check.rb [--seed N] [--count N]"
  end
end

class FixedCodeProgram
  PARTS = %i[constants constants names calls evals flip_flops once procs mismatches].freeze

  def initialize(rng) = @rng = rng

  def source
    parts = Array.new(2) { pick(PARTS) }.uniq
    text = parts.map { send(_1) }.join("\n")
    @rng.rand(3).zero? ? hooks(text) : text
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def int = @rng.rand(6)

  # 定数の定義を1つか2つ、その前後と、メソッドの中で `defined?` を聞く
  def constants
    name = pick(%w[Kx Ky])
    other = pick(["Kz", name])
    ask = ["p defined?(#{name})", "p defined?(::#{other})", "p Object.const_defined?(:#{other})", "p(defined?(#{name}) ? #{name}.class : 0)", "p ask_c",
           "p 1 if defined?(#{other}) && #{other}", "p defined?(Mo::Kin), defined?(Mo::#{name})", "p((defined?(#{other}) || 3))", "unless defined?(#{other})\n  p :none\nend",
           "if !defined?(#{name})\n  p :no\nelse\n  p :yes\nend", "p defined?(#{name}.new)", "p defined?(String), defined?([#{other}, 1])"]
    make = ["#{name} = #{int}", "class #{name}; end", "#{name} = #{int} unless defined?(#{name})", "module #{name}; end"]
    head = "def ask_c = defined?(#{name})\nmodule Mo\n  Kin = 1\n  p defined?(Kin), defined?(#{name})\nend"
    [head, pick(ask), pick(ask), pick(make), pick(ask), pick(ask)].join("\n")
  end

  # 変数・グローバル変数・メソッドの名前
  def names
    ask = ["p defined?(vx), defined?($gx), defined?(@ix)", "p defined?(mx), defined?(mx(1)), defined?(self.mx)", "p defined?(puts), defined?(zork), defined?(puts(zork))",
           "p defined?(yield)", "p defined?(vx = 1), defined?(nil), defined?(self), defined?(1 + 1)", "p((defined?(zork) && zork))", "p defined?(@@cx)", "p yx, yx { 1 }"]
    make = ["vx = #{int}", "$gx = #{int}", "@ix = nil", "def mx(a = 1) = a", "$gx, vx = 1, 2"]
    ["def yx = defined?(yield)", pick(ask), pick(make), pick(ask), pick(make), pick(ask)].join("\n")
  end

  # 受け手のある呼び出し。受け手は1段に1度ずつ動く
  def calls
    chain = pick(["obj", "obj.nxt", "obj.nxt.nxt", "obj(#{int})", "obj.bad", "obj.nxt(obj.v)"])
    last = pick(["v", "zork", "v = 1", "nxt", "to_s", "w = 2"])
    <<~RUBY
      class Ob
        attr_accessor :v
        def initialize(v) = @v = v
        def nxt(k = 1) = ($log << :nxt; Ob.new(@v + k))
        def bad = raise("bad")
        def me = [defined?(v), defined?(zork), defined?(self.nxt), defined?(@v), defined?(@w), defined?(nxt(zork))]
        def self.mk = new(1)
      end
      $log = []
      def obj(k = 0) = ($log << :obj; Ob.new(k))
      p defined?(#{chain}.#{last}), $log
      p Ob.new(2).me, defined?(Ob.mk), defined?(Ob.zork)
    RUBY
  end

  def evals
    text = pick(["1 + #{int}", "a + 1", "a = a * 2", "t = a; t + #{int}", "[a, 2].map { |x| x + 1 }", "a > 2 ? :big : :small", "def ev(x) = x + 1", "puts a; nil", "", "a # c", "begin; raise 'x'; rescue => e; e.message; end"])
    where = pick(["p eval(#{text.dump})", "eval(#{text.dump})\np a", "p(eval(#{text.dump}, binding))", "[1, 2].each { |i| p eval(#{text.dump}) }"])
    "a = #{int}\n#{where}\np a"
  end

  def flip_flops
    dots = pick(%w[.. ...])
    cond = "(i #{pick(%w[== > %])} #{int + 1}#{" == 0" if @rng.rand(4).zero?})#{dots}(i == #{int + 1})".gsub(/i % (\d+)(?! ==)/) { "i % #{$1} == 0" }.gsub(/(==|>) (\d+) == 0/) { "#{$1} #{$2}" }
    return "(1..9).each { |i| print i, \" \" if #{cond} }\nputs" if @rng.rand(2).zero?

    "def ff(i)\n  while i < 9\n    print i, \" \" if #{cond}\n    i += 1\n  end\n  puts\nend\nff(0)\nff(#{int})"
  end

  def once
    "[#{int}, #{int}, #{int}].each { |k| p \"a#{int}b\".sub(/[#{'#{k}'}b]/o, \"-\") }"
  end

  def procs
    mk = pick(["Proc.new(&b)", "proc(&b)"])
    "def mkp(&b) = #{mk}\npr = mkp { |x| (x || 0) + #{int} }\np pr.call(#{int}), pr.call\nbegin\n  mkp\nrescue ArgumentError => e\n  puts e.message\nend"
  end

  def mismatches
    first, again = pick([["class", "module"], ["module", "class"], ["class", "class"], ["module", "module"]])
    "#{first} Mis\nend\nbegin\n  #{again} Mis\n    def mis = 1\n  end\n  puts \"fine\"\nrescue TypeError\n  puts \"differs\"\nend"
  end

  # 終わるときのブロック
  def hooks(text)
    body = -> { pick(["puts \"bye #{int}\"", "puts \"last \#{$!.inspect}\"", "puts 1; next; puts 2", "at_exit { puts \"inner\" }; puts \"outer\"", "raise \"in a hook\"", "hv += 1; puts hv"]) }
    make = -> { pick(["at_exit { #{body.call} }", "END { #{body.call} }", "def reg = at_exit { puts \"reg #{int}\" }\nreg", "p at_exit { #{body.call} }.class", "2.times { |i| at_exit { puts i } }"]) }
    # `$!` と、ブロックやメソッドの中の rescue は一緒に読めない
    ending = pick(["", "", "raise ArgumentError, \"end\"", "[1].fetch(9)"])
    "hv = 0\n#{make.call}\n#{text}\n#{make.call}\nhv = #{int}\n#{ending}"
  end
end

rng = Random.new(seed)
RandomCompare.compare("fixed-code-check", seed, Array.new(count) { FixedCodeProgram.new(rng).source })
