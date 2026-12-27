# frozen_string_literal: true

# 組み込みのクラスとモジュールの名前を書いて呼ぶ形（`Complex.polar`・`Regexp.linear_time?`・`Kernel.puts` など）、クラスの木を聞く形
# （`C.ancestors`・`C.subclasses`）、include もするモジュールの値、クラスの別名、`RUBY_VERSION` などの、ランダムな差分テスト
# （docs/decisions/2026-12-27-core-calls.md）。
#
#   $CRUBY harness/core_call_check.rb [--seed N] [--count N] [--jobs N]

require_relative "semantics_compare"

class CoreCallCase
  HEAD = <<~RUBY
    def try
      p yield
    rescue NameError, TypeError, ArgumentError, FrozenError, RangeError, FloatDomainError, Math::DomainError => e
      puts "\#{e.class}: \#{e.message}"
    end

    def note(x)
      print "<", x.inspect, ">"
      x
    end

  RUBY
  VALUES = %w[nil true false 0 1 7 -3 48 2.5 -0.5 0.0 "ab" "" :ab [] [1,2] [[1,2]] [[1]] [[1,2,3]] {} {a:1} (1..3) 3r 1i].freeze
  CORE = %w[Integer String Array Hash Comparable Enumerable Kernel Object StandardError ArgumentError Struct Float].freeze

  def initialize(rng) = @rng = rng

  def source = HEAD + pick([method(:calls), method(:calls), method(:tree), method(:tree), method(:tree), method(:modules), method(:names), method(:hosts), method(:later), method(:later)]).call

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def times(n, &) = Array.new(n, &).join("\n")

  def value
    v = pick(VALUES)
    chance(0.2) ? "note(#{v})" : chance(0.2) ? "[#{v}, 1][T]" : v
  end

  # --- 組み込みのクラスのメソッド ---

  def number = pick(%w[0 1 2 -3 2.5 0.0 -0.0 3r 1/3r Math::PI Math::PI/2 1i nil "1"])
  PARTS = ['a', 'b+', '(a)', '(?:ab)*', '[a-z]', '\\d', '\\w+', '\\1', '(?<n>x)', '(?=a)', '(?!b)', '(?=(a))', '(?<=a)', '(?>a+)', 'a{2}', 'a{2,}', '|', '^', '$', '(?:a|b)', '(a|(b))', '.*', '\\A', '\\z', 'a??', '[^b]', '(?=(?=a))', '(?=(?!a)b)', '(?<=(a))', '(?=b*a)', '(?>a?+)', '(?=(?<=a)b)'].freeze

  def pattern = "/#{Array.new(1 + @rng.rand(4)) { pick(PARTS) }.join}/"

  def call
    case @rng.rand(20)
    when 0 then "Integer.sqrt(#{pick([value, "Float::INFINITY", "Float::NAN", "10**#{@rng.rand(40)}", "#{@rng.rand(10**6)}"])})"
    when 1 then "Complex.#{pick(%w[rect rectangular])}(#{[number, *(number if chance(0.7))].join(", ")})"
    when 2 then "Complex.polar(#{[pick(%w[0 1 2 -3 0.0 1.5]), *(pick(%w[0 0.0 Math::PI Math::PI/2 1 2.5 -1]) if chance(0.8))].join(", ")})"
    when 3, 4 then "Regexp.linear_time?(#{pattern})"
    when 5 then "Regexp.linear_time?(#{pick(["\"a+\"", "\"(a)\\\\1\"", "nil", "3", ":a"])})"
    when 6 then "Array[#{pick(["1, *[2, 3]", "*[]", "*#{pick(%w[[1] (1..3) nil])}, 4", "", "nil"])}]"
    when 7 then "#{pick(%w[Array Hash String Regexp])}.try_convert(#{value})"
    when 8 then "Hash[#{pick(%w[[[1,2]] {a:1} [[1]] [] [[1,2],[3,4]]])}]"
    when 9 then "#{pick(%w[Integer Float Symbol NilClass TrueClass Rational Complex])}.allocate"
    when 10 then "Encoding.find(#{pick(%w["utf-8" "UTF-8" "ascii" "binary" "US-ASCII" "nope" nil 3 "ASCII-8BIT"])})"
    when 11 then "Encoding.default_#{pick(%w[external internal])}"
    when 12 then "#{pick(["", "::"])}Warning[#{pick(%w[:deprecated :experimental :performance :nope 1 nil "deprecated"])}]"
    when 13 then "(Warning[#{pick(%w[:deprecated :experimental :performance :nope 1])}] = #{value})"
    when 14 then "Kernel.#{pick(["Integer(#{value})", "Float(#{value})", "String(#{value})", "Array(#{value})", "format(\"%d-%s\", 3, #{value})", "puts(#{value})", "print(1, #{value})", "p", "p(#{value}, 2)", "raise(ArgumentError, \"x\")", "Rational(1, 2)", "catch(:a) { throw :a, 3 }", "proc { 3 }.call", "sprintf(\"%05.1f\", 2.25)"])}"
    when 15 then "Array.new(#{@rng.rand(3)}, #{pick(["[]", "{}", "[1]", "{a: 1}", "note([])"])}).tap { |a| a.first&.clear }"
    when 16 then "Math.#{pick(%w[lgamma frexp])}(#{pick(["1 + 2", "note(2.5)", "3.0 * 2"])})"
    when 17 then "Random.urandom(#{pick(%w[2**64 -1 "a" nil 0 10**30 -2**70])})"
    when 18 then pick(["[*$stdout].size", "Array[*$stdout]"])
    else "Warning.categories.#{pick(["size", "frozen?", "map { |c| c.to_s }", "include?(:deprecated)", "push(:x)"])}"
    end
  end

  # 同じ名前のメソッドを自作のクラスが持つことがある
  def calls
    own = pick(["", "", "class Own\n  def #{pick(%w[puts format Integer sqrt to_ary to_str polar p])}(*a) = :own\n  def run = Kernel.puts(1)\nend\nOwn.new.run\n",
                "class Row\n  def to_ary = [1, 2]\nend\ntry { Array.try_convert(Row.new) }\ntry { Hash[[Row.new]] }\n", 
                # 組み込みのものを変えると、書き換えてはいけなくなる形
                "def Kernel.#{pick(%w[Integer format puts])}(*a) = :own\n", "class Seq\n  extend Enumerable\n  def self.each = yield(3)\nend\ntry { Seq.include?(3) }\ntry { Seq.first }\n",
                "w = [Warning, 1][T]\nw[:deprecated] = true\n", "Encoding.default_internal, x = #{pick(%w[nil Encoding::UTF_8])}, 1\n",
                "class Row; end\ntry { Row.eql?(Row) }\ntry { Row.eql?(3) }\n"])
    "T = 0\n#{own}#{times(6) { "try { #{call} }" }}\n"
  end

  # --- クラスの木 ---

  def tree
    @mods = []
    @classes = []
    @errors = []
    parts = Array.new(4 + @rng.rand(4)) { definition }
    parts << "S = Struct.new(:a)#{" do\n  include #{pick(@mods)}\nend" if @mods.any? && chance(0.5)}" if chance(0.2)
    @classes << "S" if parts.last.start_with?("S =")
    parts = parts.flat_map { |x| chance(0.05) && @classes.any? ? [x, "try { #{ask} }"] : [x] }
    parts.insert(@rng.rand(parts.size + 1), "def look(k) = #{pick(["k.ancestors", "k.subclasses", "k.ancestors.first(2)", "k.superclass"])}") if chance(0.3)
    looks = parts.any? { _1.start_with?("def look") } ? "try { look(#{pick(@classes + @mods + %w[Integer 3])}) }\n" : ""
    "#{parts.join("\n")}\n#{times(6) { "try { #{ask} }" }}\n#{looks}"
  end

  def definition
    if @classes.any? && chance(0.08)
      return "class #{pick(@classes)}\n  #{pick(%w[include include prepend])} #{pick(@mods + ["Comparable"])}\nend" if chance(0.6)

      return "#{pick(@classes)}.include #{pick(@mods + ["Enumerable"])}"
    end
    if @mods.size < 3 && chance(0.4)
      n = "M#{@mods.size}"
      body = @mods.any? && chance(0.1) ? "  include #{pick(@mods)}\n" : ""
      @mods << n
      return "module #{n}\n#{body}end"
    end
    n = "C#{@classes.size}"
    up = pick([nil, *@classes, *@classes, "StandardError", "ArgumentError", "IndexError"].compact) if chance(0.6)
    mixed = @mods.any? && !up.to_s.end_with?("Error") && !@errors.include?(up) && chance(0.6) ? "  include #{@mods.sample(1 + @rng.rand(2), random: @rng).join(", ")}\n" : ""
    @classes << n
    @errors << n if up.to_s.end_with?("Error") || @errors.include?(up)
    return "#{n} = Class.new#{"(#{up})" if up}" if chance(0.04)

    "class #{n}#{" < #{up}" if up}\n#{mixed}end"
  end

  def ask
    k = pick(@classes + @classes + @mods + CORE)
    x = pick(@classes + @mods + %w[Object Kernel Comparable Enumerable StandardError])
    pick(["#{k}.ancestors", "#{k}.ancestors.take(3)", "#{k}.ancestors.first", "#{k}.ancestors.include?(#{x})", "#{k}.ancestors.map(&:name)", "#{k}.ancestors.map { |a| a.to_s }.join(\",\")",
          "#{k}.ancestors.index(#{x})", "#{k}.ancestors - [#{x}]", "#{k}.ancestors.size", "#{pick(@classes + ["Object"])}.subclasses#{pick(["", ".size", ".map(&:name)", ".sort_by(&:name)"])}", "#{k}.included_modules",
          "#{k}.include?(#{x})", "#{k}.include?([#{x}, 1][0])", "#{k}.include?(#{pick(%w[nil 3 String])})", "#{k}.superclass", "#{k}.ancestors.map { |a| a.class }"])
  end

  # --- include もするモジュールの値 ---

  def modules
    fs = chance(0.2) ? "  def self.make = :made\n" : ""
    <<~RUBY
      module Loud
        def speak = "LOUD"
      #{fs}end
      module Soft; end
      class Base
        def speak = "base"
      end
      class Kid < Base
        #{pick(["include", "prepend"])} Loud
      #{"  include Comparable\n  def <=>(o) = 0\n" if chance(0.3)}#{"  extend Soft\n" if chance(0.03)}end
      #{pick(["class Other\n  include Soft\nend", "class Other; end"])}
      xs = [Base.new, Kid.new, Other.new, 3, "s", nil, Kid]
      ks = [Loud, Soft, #{pick(%w[Comparable Kernel Enumerable Base])}]
      #{"o = Base.new\no.extend(Soft)\nxs << o\n" if chance(0.03)}#{times(7) { "try { #{module_use(fs)} }" }}
    RUBY
  end

  def module_use(fs)
    return pick(["Loud == Loud", "Loud.to_s + \"!\"", "ks.map { |x| x.class }", "ks[0].hash == Loud.hash", "ks[1].new", "ks[0].speak", "Kernel.class == Module"]) if chance(0.04)

    m = pick(%w[Loud Soft Comparable Kernel])
    k = pick(["ks[#{@rng.rand(3)}]", m])
    uses = ["xs.map { |x| #{k} === x }", "xs.map { |x| x.is_a?(#{m}) }", "xs.grep(#{k}).size", "ks.map(&:name)", "ks.inspect", "ks[#{@rng.rand(3)}] == #{pick(%w[Loud Soft Base])}", "#{k}.class", "#{m}.class == Module",
            "ks.index(#{m})", "xs.map { |x| case x when #{m} then 1 when Base then 2 else 3 end }", "xs.any?(#{k})", "{ #{m} => 1 }[#{k}]", "ks.uniq.size",
            "Kid.include?(#{k})", "ks.map { |x| x.frozen? }"]
    uses << "Loud.make" << "ks[0].make" unless fs.empty?
    pick(uses)
  end

  # --- 別名と `K.send(:f)` ---

  def names
    up = pick(["Foo", "Foo", "Integer", "String", "1.class", "\"\".class", "Mid"])
    recv = { "Foo" => "Foo.new", "Mid" => "Foo.new", "Integer" => "3", "1.class" => "3" }.fetch(up, '"s"')
    hidden = "  #{pick(["private_class_method :build", "private"])}\n" if chance(0.15)
    <<~RUBY
      class Foo
        def self.build(*a, k: 0) = [:build, a, k]
        def self.each_two = yield(1, 2)
        def initialize(x = 1) = @x = x
        attr_reader :x
        def inspect = "#<\#{self.class} \#{@x.inspect}>"
      #{hidden}end
      class Sub < Foo; end
      Mid = Foo
      Other = #{up}
      class Other
        def added = [:added, #{pick(["self.class", "Other", "1"])}]
      end
      try { #{recv}.added }
      try { Other }
      try { Other.equal?(#{pick(%w[Foo Integer String])}) }
      #{times(4) { "try { #{pick([*%w[Foo Sub Foo] * 5, "Integer"])}.#{pick(%w[send __send__ public_send])}(#{pick(["*[:build, 1]", ":build, 1", ":build, note(1), k: 2", "\"build\"", ":new", ":name", ":nope", ":puts, 1", "[:build, :new][0]"])})#{".then { |x| x.is_a?(Foo) ? x.x : x }" if chance(0.5)} }" }}
    RUBY
  end

  # --- 動く時・場所・まわりの定義で、答えの変わる形 ---

  def later
    ask = pick(["A.ancestors.first(3)", "B.ancestors.size", "B.ancestors.include?(N)", "A.subclasses", "A.superclass", "B.superclass", "A.include?(N)", "A.included_modules.first", "A.ancestors.map(&:name)"])
    late = pick(["def later = #{pick(["Object.include?(N)", "(Object <= N)", "Object.ancestors.include?(N)"])}\ntry { later }",
                 "class Array\n  def #{pick(["size = 40", "first(n = 0) = [:f, n]", "include?(x) = 5", "map = 6", "inspect = \"IN\""])}\nend", "class Module\n  def #{pick(%w[name to_s inspect])} = \"MM\"\nend",
                 "#{pick(%w[puts p format print])} = 5", "class Yy\n  RUBY_ENGINE = \"own\"\nend\ntry { [RUBY_ENGINE, Yy::RUBY_ENGINE] }"])
    tree = ["module M; end", "class A; include M; end", "class B < A; end", *(pick(["A", "B"]) + ".define_singleton_method(:#{pick(%w[superclass ancestors subclasses])}) { 9 }" if chance(0.2)),
            *(pick(["Foo = A\nmodule Foo; end", "Foo = M\nmodule Foo; def self.x = 1; end\ntry { Foo.x }"]) if chance(0.1)), "module N; end", "class A; include N; end", "class Z < A; end"]
    tree.insert(@rng.rand(1..tree.size), late)
    calls = ["Kernel.puts -1", "Kernel.puts [1], 2", "Kernel.p *[1, 2]", "Kernel.print -3, \"\\n\"", "Kernel.puts(Kernel.format \"%d\", 3)"]
    "#{tree.join("\n")}\n#{times(4) { pick([-> { "try { #{ask} }" }, -> { pick(calls) }]).call }}\n"
  end

  # --- 処理系の名前と版 ---

  def hosts
    n = pick(%w[RUBY_ENGINE RUBY_VERSION RUBY_PLATFORM RUBY_DESCRIPTION RUBY_ENGINE_VERSION RUBY_PATCHLEVEL RUBY_RELEASE_DATE RUBY_COPYRIGHT RUBY_REVISION])
    uses = ["#{n}", "#{n}.class", "#{n}.frozen?", "::#{n} == #{n}", "Object::#{n}.to_s.size", "defined?(#{n})", "defined?(::#{n})", "Object.const_get(:#{n})", "Object.const_defined?(\"#{n}\")", "#{n}.equal?(#{n})", "#{n}.dup.to_s + \"x\"",
            "RUBY_ENGINE == \"ruby\" ? 1 : \"x\"", "RUBY_VERSION >= \"3.4\"", "RUBY_VERSION.split(\".\").map(&:to_i)", "RUBY_ENGINE << \"x\"", "RUBY_PLATFORM =~ /linux/", "case RUBY_ENGINE when \"jruby\" then 1 when RUBY_ENGINE then 2 end", "Shim.look", "\"\#{RUBY_VERSION}-\#{RUBY_ENGINE}\"", "RUBY_ENGINE.encoding"]
    "module Shim\n#{"  RUBY_ENGINE = \"mine\"\n" if chance(0.3)}  def self.look = RUBY_ENGINE\nend\n#{times(6) { "try { #{pick(uses)} }" }}\n"
  end
end

opts = SemanticsCompare.options(ARGV, seed: 1, count: 300)
SemanticsCompare.run("core-call-check", opts) { |rng| CoreCallCase.new(rng).source }
