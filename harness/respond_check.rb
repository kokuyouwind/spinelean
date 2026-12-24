# frozen_string_literal: true

# `respond_to?`・initialize の super・`Object.new`・クラス自身への `instance_variable_get` の書き換えの、ランダムな差分テスト
# （docs/decisions/2026-12-24-respond-to.md）。
#
#   $CRUBY harness/respond_check.rb [--seed N] [--count N] [--jobs N]
#
# クラスとモジュールの並び・可視性・自分で定義した `respond_to?` と `respond_to_missing?`・組み込みの値を混ぜたプログラムを作り、CRuby と意味論の出力を比べる。

require_relative "semantics_compare"

class RespondCase
  NAMES = %i[foo bar baz qux].freeze
  # 組み込みのクラスの値に尋ねる名前。public のもの・private のもの・ないものを混ぜる
  BUILTIN = %i[to_s puts call size each upcase begin raise initialize members to_h message full_message keys dup format key? + == push respond_to_missing? match start_time lambda? arity rewind numerator real
               name new allocate instance_methods define_method private include attr_reader superclass try_convert compile now].freeze
  VALUES = ["1", "2.5", "\"s\"", ":a", "nil", "true", "[1]", "{ a: 1 }", "(1..3)", "->(x) { x }", "proc { 1 }", "2r", "1i", "/a/", "\"ab\".match(/b/)", "S.new(1)", "D.new(x: 1)", "Set[1]", "[1].each", "A", "S",
            "StandardError.new(\"m\")", "KeyError.new(\"k\")", "(raise \"boom\" rescue $!)", "Time.at(0)", "String"].freeze

  def initialize(rng) = @rng = rng

  def source = pick(%i[classes classes values owns supers objects variables].map { method(_1) }).call

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def many(n) = Array.new(n) { yield }.join("\n") + "\n"

  def flag = pick(["", ", true", ", false", ", nil", ", $on", ", !$on"])
  def name(xs = NAMES) = chance(0.8) ? ":#{pick(xs)}" : "\"#{pick(xs)}\""

  def member
    m = pick(NAMES)
    pick(["def #{m} = 1", "def #{m} = 1", "private def #{m} = 2", "protected def #{m} = 3", "attr_reader :#{m}", "attr_accessor :#{m}", "def self.#{m} = 4", "private", "public", "private_class_method def self.#{m} = 5",
          "def zed = 1; alias #{pick(NAMES)} zed", "class << self; def #{m} = 6; end"])
  end

  def body(n) = Array.new(@rng.rand(n + 1)) { member }.uniq { _1[/def (?:self\.)?\w+|:\w+/] || _1 }.map { "  #{_1}\n" }.join

  def hierarchy
    early = chance(0.3) ? "p Early.respond_to?(:foo)\n" : ""
    top = many(@rng.rand(2)) { "def #{pick(NAMES)}(*) = 9" }
    <<~RUBY
      $on = true
      #{top if chance(0.5)}
      class Early; def self.foo = 1; end
      #{early}
      module M
      #{chance(0.3) ? "  module_function\n  def bar = 7\n" : body(2)}
      end
      class A
      #{"  include M\n" if chance(0.5)}#{"  extend M\n" if chance(0.2)}#{body(4)}
      end
      class B < A
      #{"  include Comparable\n  def <=>(o) = 0\n" if chance(0.3)}#{"  def initialize = @i = 1\n" if chance(0.3)}#{body(3)}
      end
      class C < #{pick(%w[B A])}
      #{body(2)}
      end
    RUBY
  end

  def classes
    values = %w[A.new B.new C.new A B C 3 "s" nil]
    asks = many(5) do
      pick(["p #{pick(values)}.respond_to?(#{name}#{flag})", "xs.each { |x| print x.respond_to?(#{name}#{flag}), \" \" }", "xs.each { |x| ns.each { |n| print x.respond_to?(n#{flag}), \" \" } }", "p ask(#{pick(values)}, #{name})"])
    end
    "#{hierarchy}def ask(x, n) = x.respond_to?(n#{flag})\nxs = [#{Array.new(3) { pick(values) }.join(", ")}]\nns = [#{Array.new(3) { name(NAMES + (chance(0.1) ? %i[respond_to_missing?] : %i[initialize])) }.join(", ")}]\n#{asks}puts\n"
  end

  def values
    <<~RUBY
      $on = #{pick(%w[true false])}
      S = Struct.new(:foo)#{" { def bar = 1 }" if chance(0.4)}
      D = Data.define(:x)
      module M; def foo = 1; end
      class A; def foo = 1; end
      #{"def qux = 1" if chance(0.4)}
      xs = [#{Array.new(4) { pick(VALUES) }.join(", ")}]
      ns = [#{Array.new(5) { name(BUILTIN + NAMES) }.join(", ")}]
      xs.each { |x| p ns.map { |n| x.respond_to?(n#{flag}) } }
      p xs.map { |x| x.respond_to?(#{name(BUILTIN)}#{flag}) }
      p #{pick(%w[String Integer A S D M Comparable Math Kernel KeyError])}.respond_to?(#{name(BUILTIN)}#{flag})
    RUBY
  end

  # 自分で定義した respond_to? と respond_to_missing?
  def owns
    all = pick([", all = false", ", all"])
    test = pick(["n == :foo", "n.to_s.start_with?(\"b\")", "%i[foo qux].include?(n)", "n.to_sym == :bar || n.to_s.end_with?(\"x\")", "true", "nil"])
    own = pick(["def respond_to_missing?(n, all) = #{test} || super", "def respond_to_missing?(n, all = false) = #{test}", "def respond_to?(n#{all.sub(/\A, all\z/, ", all = true")}) = #{test} || super",
                "def respond_to?(n, all = false) = (#{test}) ? true : super(n, all)"])
    <<~RUBY
      $on = true
      class A
        def bar = 1
        #{own}
        private def baz = 1
        def ask(n) = respond_to?(n)
      end
      class B < A
        def qux = 1
        #{"def respond_to_missing?(n, all = false) = n == :baz || super" if own.include?("missing") && chance(0.5)}
      end
      class C; def foo = 1; end
      xs = [A.new, B.new, C.new, 3, "s"]
      xs.each { |x| #{"%i[foo bar baz qux zed]"}.each { |n| print x.respond_to?(n) ? 1 : 0, x.respond_to?(n, true) ? 1 : 0, " " } }
      puts
      p A.new.ask(#{name}), B.new.ask(#{name}), A.new.respond_to?(#{name}#{flag.sub("nil", "false")})
    RUBY
  end

  def supers
    call = ->(names) { pick(["super", "super()", "super(#{names[0]})", "super(#{names.join(", ")})", "super(*#{names[0]})"]) }
    form = lambda do |s|
      pick(["#{s}\n    @b = 1", "@b = (#{s} rescue $!.message)", "@b = 1\n    #{s}", "#{s} if x\n    @b = 2", "@b = [1].map { (#{s} rescue $!.class) }", "(x ? #{s} : nil)\n    @b = 3", "#{s} rescue @b = $!.message", "@b = (x && #{s})"])
    end
    params = pick(["x", "x, y = 2", "x, *r", "*x"])
    names = params.include?(",") ? ["x", params.include?("*") ? "*r" : "y"] : ["x"]
    s = call.(names)
    s = "super()" if s == "super(*x)" && params != "*x"
    <<~RUBY
      class A
        def initialize(#{pick(["", "a", "a = 0", "*a", "a, b = 1"])})
          @a = :a
          :value
        end
      end
      class B#{" < A" if chance(0.6)}
        def initialize(#{params})
          #{form.(s)}
        end
        def show = p(@a, @b)
      end
      class C < B; end
      [B, C].each do |k|
        begin
          #{pick(["k.new(1).show", "k.new(1, 2).show", "k.new.show", "k.new(nil).show"])}
        rescue ArgumentError => e
          puts e.message
        end
      end
      def top(x) = #{pick(["super", "super(x)", "super()"])}
      begin; top(note = 1); rescue NoMethodError => e; puts e.message; end
      p note
    RUBY
  end

  def objects
    uses = ["p o.class", "p o.class == Object, o.class.name", "puts \"\#{o.class}\"", "p [1, o].map(&:class)", "p xs.map { |x| x.class }", "p o.instance_of?(Object), 3.instance_of?(Object)", "begin; o.zork; rescue NoMethodError => e; puts e.message; end",
            "begin; 1 + o; rescue TypeError => e; p e; end", "p((o.zork rescue $!.message))", "k = o.class; p k, k.to_s, { k => 1 }", "p xs.include?(o), o == o, o.is_a?(Object), Object === o", "p xs.group_by(&:class).keys",
            "case o.class when Object then 1 end\np 2", "p o.nil?, o.respond_to?(:foo), o&.class", "p(p(o.class))", "h = { o => 1 }; p h[o], h.size", "x = [p(3, 4), p()]; p x", "def kind(v) = v.class\np kind(o), kind(3), kind(\"\")",
            "begin; [1][o]; rescue TypeError => e; p e.message, e.class; end", "begin; Integer(o); rescue TypeError => e; puts e; end"]
    "class W; attr_accessor :v; end\no = Object.new\nxs = [o, 1, \"s\", W.new]\n#{many(4) { pick(uses) }}"
  end

  # クラス・モジュール自身のインスタンス変数を名前で読み書きする
  def variables
    v = -> { pick(%w[@a @b @c]) }
    key = -> { chance(0.7) ? ":#{v.call}" : "\"#{v.call}\"" }
    call = lambda do |r|
      pick(["p #{r}instance_variable_get(#{key.call})", "p #{r}instance_variable_defined?(#{key.call})", "p #{r}instance_variable_set(#{key.call}, #{pick(["nil", "5", "[1]"])})"])
    end
    <<~RUBY
      class A
        #{v.call} = #{pick(%w[nil 1 :x])}
        #{v.call} = 2
        def self.look = (#{call.("")})
        class << self; def store(x) = #{v.call} = x; end
        def initialize = #{v.call} = :inside
        def look = (#{call.("")})
      end
      class B < A; end
      module M; #{v.call} = 3; end
      #{many(4) { call.(pick(%w[A. B. M.])) }}
      A.store(6)
      B.look; A.look; A.new.look; B.new.look
      [A, B, A.new].each { |k| #{call.("k.")} }
      #{many(3) { call.(pick(%w[A. B. M. A.new.])) }}
      begin; A.instance_variable_get(#{pick(["\"a\"", ":b", "\"@\""])}); rescue NameError => e; puts e.message; end
    RUBY
  end
end

if $PROGRAM_NAME == __FILE__
  opts = SemanticsCompare.options(ARGV, seed: 1, count: 350)
  SemanticsCompare.run("respond-check", opts) { |rng| RespondCase.new(rng).source }
end
