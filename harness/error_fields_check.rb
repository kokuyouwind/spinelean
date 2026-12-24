# frozen_string_literal: true

# 例外の `receiver`・`args`・`key` と、受け手が持たないメソッドの呼び出しの書き換えの、ランダムな差分テスト
# （docs/decisions/2026-12-25-error-fields.md）。`e.name` と `BasicObject.new` の値も混ぜる（docs/decisions/2026-12-25-basic-object-new.md）。
#
#   $CRUBY harness/error_fields_check.rb [--seed N] [--count N] [--jobs N]
#
# 控えた呼び出しと、本当に例外を起こした呼び出しがずれやすい形（成功した呼び出しの後の失敗、組み込みのメソッドの中での失敗、
# 入れ子の rescue、起こし直し、手で起こした同じ message の例外）を混ぜたプログラムを作り、CRuby と意味論の出力を比べる。

require_relative "semantics_compare"

class ErrorFieldsCase
  NAMES = %w[foo bar push size fetch update zork keep].freeze
  CORE = ["nil", "1", "2.5", ":s", "\"text\"", "[1, 2]", "{ a: 1 }", "true", "(1..3)", "[1].freeze", "{ a: 1 }.freeze"].freeze

  def initialize(rng) = @rng = rng

  def source
    @mixin = chance(0.3)
    @named = chance(0.5)
    @blank = chance(0.4)
    <<~RUBY
      #{"module Notes\n  def #{pick(NAMES)}(*a) = [:note, a]\nend" if @mixin}
      #{klass("A", nil)}
      #{klass("B", "A")}
      #{klass("C", nil)}
      #{"$blank = BasicObject.new" if @blank}
      def show(v) = #{"v.equal?($blank) ? :blank : " if @blank}v.is_a?(A) || v.is_a?(C)#{" || v.instance_of?(Object)" unless @blank} ? v.class : v
      def tell(e)
        [e.class, (show(e.receiver) rescue $!.message)]
      end
      def try
        p yield
      rescue NoMethodError => e
        p [:none, #{"e.name, " if @named}e.message, show(e.receiver), e.args]
      rescue KeyError => e
        p [:key, e.message, e.receiver, e.key]
      rescue FrozenError => e
        p [:frozen, e.message, e.receiver]
      rescue ArgumentError, TypeError, IndexError => e
        p e.class
      end
      def deep(o, x)
        o.#{pick(NAMES)}(x)
      end
      xs = [#{Array.new(5) { value }.join(", ")}]
      #{Array.new(3) { action }.join("\n")}
    RUBY
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x

  def klass(name, up)
    body = NAMES.reject { |n| n == "zork" }.sample(2, random: @rng).map { |n| pick(["def #{n}(*a) = [\"#{n}\", a]", "def #{n}(x = 0) = x.#{pick(NAMES)}", "attr_accessor :#{n}"]) }
    "class #{name}#{" < #{up}" if up}\n  #{"include Notes\n  " if @mixin && chance(0.4)}#{body.join("\n  ")}\nend"
  end

  def value = @blank && chance(0.3) ? "$blank" : chance(0.5) ? pick(CORE) : pick(["A.new", "B.new", "C.new", @blank ? "BasicObject.new" : "Object.new"])

  def arg = pick(["1", "nil", ":a", "[3]", "\"s\"", "xs.size", "xs[1].class", "xs.first(1).size"])

  def call(r)
    m = pick(NAMES)
    # 凍結した配列にブロックつきで update を呼ぶと、意味論は NoMethodError でなく FrozenError にする（前からある誤り）
    pick(["#{r}.#{m}", "#{r}.#{m}(#{arg})", "#{r}.#{m}(#{arg}, #{arg})", "#{r}&.#{m}(1)", "#{r} << #{arg}", "#{r}[#{pick(%w[0 :a :b])}]", "#{r} + 1", "#{r}.#{m} = 3", "#{r}.fetch(#{pick(%w[:a :b 9])})", "#{r}.#{m == "update" ? "keep" : m} { |y| y }", "#{r}[0] = 5"])
  end

  def action
    o = "xs[#{@rng.rand(5)}]"
    act = pick([
           "xs.each { |x| try { #{call("x")} } }",
           "xs.each { |x| try { deep(x, #{arg}) } }",
           "begin\n  #{call(o)}\nrescue => e\n  p tell(e)\nend",
           "begin\n  #{call(o)}\nrescue => e\n  begin\n    #{call(o)}\n  rescue => f\n    p tell(f)\n  end\n  p tell(e)\nend",
           "begin\n  begin\n    #{call(o)}\n  rescue NoMethodError => e\n    raise e\n  end\nrescue => f\n  p tell(f)\nend",
           "begin\n  begin\n    #{call(o)}\n  rescue NoMethodError\n    raise\n  end\nrescue => f\n  p tell(f)\nend",
           "z = begin; #{call(o)}; rescue => e; e; end\np tell(z) if z.is_a?(NoMethodError) || z.is_a?(KeyError)",
           # message を自分で書いた例外があるファイルの `e.name` は読まない
           @named ? "p xs.size" : "begin\n  xs.size\n  raise NoMethodError, \"undefined method 'size' for an instance of Array\"\nrescue => e\n  p((e.receiver rescue $!.message))\nend",
           "begin\n  1 + 1\n  p [1, nil].#{pick(["sum", "map(&:succ)", "each { |v| v + 1 }", "inject { |a, b| b + a }"])}\nrescue NoMethodError => e\n  p [e.message, e.receiver]\nrescue TypeError\n  p :type\nend",
           "p((#{call(o)} rescue $!.class))",
           "h = { a: [1].freeze }\nbegin\n  h[:a].size\n  h[:a] #{pick(["<< 1", "+= [2]"])}\n  h[:a][0] += 1\nrescue FrozenError => e\n  p e.receiver, e.receiver.equal?(h[:a])\nend"
         ])
    @named ? act.gsub(/p tell\(([ef])\)/, 'p((\1.name if \1.is_a?(NameError)), tell(\1))') : act
  end
end

if $PROGRAM_NAME == __FILE__
  opts = SemanticsCompare.options(ARGV, seed: 1, count: 150)
  SemanticsCompare.run("error-fields-check", opts) { |rng| ErrorFieldsCase.new(rng).source }
end
