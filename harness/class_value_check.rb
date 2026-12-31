# frozen_string_literal: true

# クラスの値への `send`・`include?`・大小の比較、`initialize` の呼び直し、`send` で呼ぶ Object のメソッドと写し（`dup`・`clone`）、
# ASCII でない詰め物の `ljust`・`rjust` の、ランダムな差分テスト（docs/decisions/2026-12-31-class-value-send.md）。
#
#   $CRUBY harness/class_value_check.rb [--seed N] [--count N] [--jobs N]
#
# 名前は、文字で書いたものと、動かすまでわからない変数のものを混ぜる。クラスは、継承したもの・include したもの・`==` を自分で
# 定義したものを混ぜ、値と例外の文面を `p` で出して比べる。

require_relative "semantics_compare"

class ClassValueCase
  OWN = ["def ==(o) = true", "def to_s = \"own\"", "def inspect = \"shown\"", "def eql?(o) = :own", "def equal?(o) = :own", "def dup = :own", "def is_a?(k) = :own"].freeze
  COPY = ["def initialize_copy(o) = (@v = [@v, 1])", "def initialize_dup(o) = @v = [@v, 2]", "def initialize_clone(o) = @v = [@v, 3]"].freeze
  CLASS_NAMES = %w[make tag name to_s inspect superclass itself new size sum nope hash].freeze
  OBJECT_NAMES = %w[v again == eql? === <=> != equal? is_a? kind_of? instance_of? dup clone to_s inspect nil? frozen? itself nope tail].freeze
  KLASSES = %w[A B C D].freeze
  ARGS = ["", ", 1", ", o", ", A", ", nil", ", Inc", ", 1, 2"].freeze

  def initialize(rng) = @rng = rng

  def source
    <<~RUBY
      module Inc; end
      module Off; end
      class A
        def initialize(v = 0, w = 1) = @v = [v, w]
        def v = @v
        def again(*a) = initialize(*a)
        def self.make = [name, new.v]
        def self.tag(x = 3) = [self, x]
        #{some(OWN, 0.3)}
      end
      class B < A
        #{some(COPY, 0.6)}
        #{some(["def initialize(v = 5) = (super(v, v); @w = v)", "def self.tag(x) = [x]"], 0.4)}
      end
      class C; include Inc; attr_reader :v; #{some(OWN, 0.4)} end
      class D < C; end
      def tail(a = 1) = [:tail, a]
      def t
        yield
      rescue NoMethodError, ArgumentError, TypeError, FrozenError => e
        [e.class, e.message.include?("0x") ? :address : e.message]
      end
      #{Array.new(2) { pick([:class_send, :class_send, :order, :included, :object_send, :object_send, :object_send, :again, :pad]).then { send(_1) } }.join("\n")}
    RUBY
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def some(xs, rate) = xs.select { @rng.rand < rate }.join("; ")
  def send_name = pick(%w[send send __send__ public_send])

  # 文字で書いた名前か、配列から取り出した名前
  def name(n) = pick([":#{n.match?(/\A\w+\??\z/) ? n : n.inspect}", n.inspect, "[:x, #{n.inspect}, 0][1]"])

  def class_send
    n = pick(CLASS_NAMES)
    a = pick(["", "", ", 7", ", 7, 8"])
    shown = n == "new" ? ".v" : n == "hash" ? ".class" : ""
    pick(["p t { #{pick(KLASSES)}.#{send_name}(#{name(n)}#{a})#{shown} }",
          "[#{KLASSES.shuffle(random: @rng).first(2).join(", ")}].each { |k| p t { k.#{send_name}(#{name(n)}#{a})#{shown} } }",
          "p t { [B, A].map(&:#{n})#{".size" if %w[new hash].include?(n)} }"])
  end

  def order
    op = pick(%w[< <= > >= <=> == !=])
    r = pick(KLASSES + %w[Inc Off Integer 3 nil])
    pick(["[A, B, D].each { |k| p t { k #{op} #{r} } }", "p t { [#{pick(KLASSES)}][0].send(:#{op}, #{r}) }"])
  end

  def included
    m = pick(%w[Inc Inc Off Comparable Kernel Enumerable A 3 nil] + ["\"s\""])
    "[A, B, C, D, Integer].each { |k| p t { k.#{pick(["include?(#{m})", "send(:include?, #{m})"])} } }"
  end

  def object_send
    n = pick(OBJECT_NAMES)
    o = pick(["A.new", "B.new(2)", "C.new", "D.new", "A.new.freeze", "B.new.freeze"])
    made = %w[dup clone itself].include?(n) ? ".then { |x| [x.class, x.v, x.frozen?] }" : ""
    "[#{o}].each { |o| p t { o.#{send_name}(#{name(n)}#{pick(ARGS)})#{made} } }"
  end

  def again
    k = pick(%w[A B])
    call = pick(["o.again(#{pick(["", "7", "7, 8", "7, 8, 9"])})", "o.send(:initialize#{pick(["", ", 7", ", 7, 8", ", 7, 8, 9"])})", "o.public_send(:initialize, 1)", "o.initialize(1)"])
    "[#{k}.new#{pick(["", ".freeze"])}].each { |o| t { o.v << 1 }; p t { #{call} }, o.v }"
  end

  def pad
    s, w = pick(['"abc"', '"é"', '""', '"ab"']), pick(['"hé"', '"é"', '"xy"', '"xyé"'])
    "x = #{s}.#{pick(%w[ljust rjust center])}(#{@rng.rand(8)}, #{w}); p x, x.ascii_only?, x.size, { x => 1 }[x.dup]"
  end
end

if $PROGRAM_NAME == __FILE__
  opts = SemanticsCompare.options(ARGV, seed: 1, count: 150)
  SemanticsCompare.run("class-value-check", opts) { |rng| ClassValueCase.new(rng).source }
end
