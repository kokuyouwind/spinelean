# frozen_string_literal: true

# 入れ子のクラスの名前の表示・別のモジュールの中の同名の定数・モジュールの append_features と initialize・何度も通る Class.new・
# 本体の定数が作る自分のオブジェクト（docs/decisions/2026-12-28-class-body-forms.md）のランダムな差分テスト。
#
#   $CRUBY harness/class_form_check.rb [--seed N] [--count N] [--kind names]

require_relative "random_compare"

seed = 1
count = 200
kind = nil
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--kind" then kind = args.shift.to_sym
  else abort "usage: harness/class_form_check.rb [--seed N] [--count N] [--kind names|homes|features|inits|made|objects]"
  end
end

class ClassFormProgram
  TRY = "def try\n  p yield\nrescue NameError, TypeError, ArgumentError => e\n  puts \"\#{e.class}: \#{e.message}\"\nend"
  KINDS = %i[names homes features inits made objects].freeze

  def initialize(rng, kind) = (@rng, @kind = rng, kind)

  def source = "#{TRY}\n#{send(@kind || pick(KINDS))}\n"

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def some(xs, n) = xs.shuffle(random: @rng).take(n)
  def int = @rng.rand(9)
  def maybe(s) = @rng.rand(2).zero? ? s : ""
  # 書き換えが断るはずの書き方。たまに入れる
  def rare(xs) = @rng.rand(12).zero? ? pick(xs) : ""

  # --- 入れ子のクラスの名前 ---

  def names
    values = ["Na::Ca", "Na::Ca.me", "Da.me", "Na::Ca.all", "Da.all", "xs", "x", "Na::Xa", "x.name", "\"\#{x}\"", "nil", int.to_s, "Na::Ca.new.k", "[x, [Na]]", "{ x => 1 }", "Da", ":s", "Na::Ca.new"]
    uses = [
      -> { "puts #{some(values, 1 + @rng.rand(3)).join(", ")}" },
      -> { "print #{some(values, 1 + @rng.rand(3)).join(", ")}, \"\\n\"" },
      -> { "puts \"a\#{#{pick(values)}}b\#{#{pick(values)}}\"" },
      -> { "puts format(\"%s|#{pick(["%s", "%p"])}\", #{some(values, 2).join(", ")})" },
      -> { "puts \"#{pick(["%s", "<%s>", "%p", "%9s"])}\" % [#{pick(values)}]" },
      -> { "p #{pick(values)}.to_s.size" },
      -> { "puts [#{some(values, 2).join(", ")}].join(\"/\")" },
      -> { "$stdout.#{pick(%w[puts print write])} #{pick(values)}, \"\\n\"" },
      -> { "s = +\"q\"; s << #{pick(values)}.to_s; puts s" },
      -> { "v = puts(#{pick(values)}); p v" },
      -> { "puts(*xs)" },
      -> { "case #{pick(values)} when Class then puts x when Array then puts xs end" },
      -> { "try { raise ArgumentError, \"bad \#{#{pick(values)}}\" }" },
      -> { "try { #{pick(values)}.nope }" },
    ]
    body = some(["def self.me = self", "puts self", "puts name", "p self", "puts \"in \#{self}\"", "def self.nn = name", "def self.reg = (@r ||= []) << self", "Ka = self"], 1 + @rng.rand(2))
    # xs などが読めるように、使う関数はいつも置く
    body |= ["def self.me = self", "def self.all = [self, #{int}]", "def k = self.class"]
    <<~RUBY
      module Na
        class Ca#{rare([" < Struct.new(:q)", " < StandardError"])}
          #{body.join("\n    ")}
          #{rare(["def self.name = \"zz\"", "def to_s = \"T\"", "def self.to_s = \"U\"", "def to_ary = [1]"])}
        end
        Xa = #{pick(["Ca", "3", "3", "Float::INFINITY"])}
      end
      class Da < Na::Ca; end
      x = #{pick(["Na::Ca", "Na::Ca.me", "Da", "Na::Ca.all[0]"])}
      xs = [x, #{pick(values.first(5))}, [nil, x]]
      #{Array.new(3) { pick(uses).call }.join("\n")}
    RUBY
  end

  # --- 別のモジュールの中の同名の定数 ---

  def homes
    # 読める形が残るように、珍しい置き方と読み方は、たまにだけ混ぜる
    odd = ->(xs) { @rng.rand(10).zero? ? pick(xs) : "" }
    use = lambda do
      s = odd.(["::Base", "Base::Deep", "Object::Base", "Hb::Zed", "Helper", "String::Helper.g"])
      s.empty? ? pick(["Base", "Base.new.f", "Other", "Ha::Base.new.f", "Hb::Base", "Ha::Other", "Kc::Base", "Ha::Base"]) : s
    end
    up = @rng.rand(5).zero?
    tops = [
      "module Ha\n  class Base\n    def f = #{int}\n  end\n  Other = #{int}\n  def self.b = Base.new.f\nend",
      "module Hb\n  #{odd.(["include Ha", "extend Ha", "Ha.then { |m| include m }", "class << self; include Ha; end"])}\n  def self.g = #{use.call}\n  def self.h(n) = n > 3 ? #{use.call} : n\n  class In\n    def f = #{use.call}\n  end\nend",
      "class Kc#{" < Kz" if up}\n  #{odd.(["include Ha", "include Hb"])}\n  def f = #{use.call}\n  def self.s = #{use.call}\nend",
    ]
    tops.shuffle!(random: @rng) if @rng.rand(4).zero?
    tops << "class String::Helper\n  def self.g = #{int}\n  def self.t = to_s\nend" if tops.any?(/Helper/) || @rng.rand(6).zero?
    tops.unshift("class Kz\n  #{maybe("Other = #{int}\n  ")}#{maybe("class Base\n    def f = 70\n  end\n")}end") if up
    tops.insert(1 + @rng.rand(tops.size), pick(["include Ha", "class Base\n  def f = 80\nend", "Hc = Ha", "Hb.include(Ha)", "class Hs < String\n  def f = Helper.g\nend"])) if @rng.rand(4).zero?
    dead = pick(["module Hb\n  puts 1\n  class Dead < Base\n    puts 2\n  end\n  puts 3\nend", "class Dead < Hb::Base\n  puts 2\nend"])
    asks = ["Hb.g", "Hb.h(#{int})", "Hb::In.new.f", "Kc.new.f", "Kc.s", "Ha.b", use.call].map { |s| "try { #{s} }" }
    [*tops, *some(asks, 5), *(@rng.rand(3).zero? ? [dead, "puts :end"] : [])].join("\n")
  end

  # --- モジュールの append_features ---

  def features
    after = Array.new(@rng.rand(3)) { pick(["b.extend(Fk)", "puts \"in \#{b}\"", "b.set(#{int})", "p b.name", "p b.include?(self)", "p b.new.respond_to?(:z)"]) }
    body = pick([["super", *after], ["super(b)", *after], ["super", *after], ["nil"], ["b.extend(Fk)", "super"], ["puts 1", "super"], after + ["super"]])
    mix = pick(["include Fm", "include Fm, Fn", "include Fn, Fm", "include Fn\n  include Fm", "include Fm", "include Fm", rare(["extend Fm", "include Fm\n  include Fm"]).then { _1.empty? ? "include Fm" : _1 }])
    <<~RUBY
      module Fk
        def kk = #{int}
      end
      module Fn
        def nn = #{int}
        #{maybe("def z = 90")}
      end
      module Fm
        def self.append_features(b)
          #{body.join("\n    ")}
        end
        def z = #{int}
      end
      class Fa
        def self.set(n) = @s = n
        def self.s = @s
        #{maybe("puts :before")}
        #{mix}
        #{rare(["def z = super + 1"])}
        #{maybe("puts :after")}
      end
      class Fb < Fa
        #{maybe("include Fm")}
      end
      #{some(["Fa.new.z", "Fb.new.z", ("Fa.kk" if body.any?(/extend/)), "Fa.s", "Fa.include?(Fm)", ("Fa.new.nn" if mix.include?("Fn")), "Fb.new.is_a?(Fm)", "Fa.new.respond_to?(:z)", ("Fb.kk" if body.any?(/extend/))].compact, 4).map { "try { #{_1} }" }.join("\n")}
    RUBY
  end

  # --- モジュールの initialize ---

  def inits
    head, body = pick([["(n = #{int})", "@n = n"], ["(n)", "@n = n"], ["(n, *r, k: 2)", "@n = [n, r, k]"], ["", "@n = #{int}"], ["(n = 1)", "super(); @n = n"], ["(n = 1)", "@n = n; @n = yield(n) if block_given?"], ["(n = 1)", "@n = help(n)"], ["(n = 1)", "@n = [n, Ix]"], ["(n = 1)", "raise ArgumentError, \"zero\" if n == 0; @n = n"]])
    own = ->(s) { maybe(pick(["def initialize(z) = @n = z.to_s * 2", "def initialize(z = 3) = @n = [z]", "def initialize = @n = 1", "def initialize(z = 1)\n    super\n    @m = z\n  end", "def initialize(z = 1)\n    super(z)\n    @n = [@n]\n  end", "def initialize = @n = :own"]) + s) }
    <<~RUBY
      Ix = #{int}
      module Im
        def initialize#{head}
          #{body}
        end
        def help(n) = [n, self.class]
        #{rare(["Ix = 77", "@@v = 1", "def self.included(b) = puts(b)", "private def q = 1"])}
      end
      class Ib
        #{rare(["def initialize(z = 1) = @n = z\n"])}
        attr_reader :n
      end
      class Ia#{maybe(" < Ib")}
        attr_reader :n
        #{["include Im", own.("")].shuffle(random: @rng).join("\n  ")}
      end
      class Ic < Ia
        #{"include Im\n  " if @rng.rand(6).zero?}#{own.("")}
      end
      #{maybe("class Ia\n  def initialize(q) = @n = -q\nend\n")}#{Array.new(5) { "try { #{pick(%w[Ia Ic Ib Ia Ic])}.new#{pick(["", "", "(0)", "(1)", "(3)", "(1, 2)", "(4, 5, k: 6)", "(2) { |x| x * 3 }"])}.n }" }.join("\n")}
    RUBY
  end

  # --- 何度も通る Class.new ---

  def made
    times = pick([2, 3, 3, 5, 8, 2, 3, 9])
    form = pick(["Class.new(Ma)", "Class.new(Ma)", "Class.new", "Class.new(Mb)", "Class.new(StandardError)"])
    odd = ["ks[0].hash == ks[1].hash", "ks[1].instance_methods(false)", "ks[0].to_s.size", "ks[0].allocate.f", "ks[0].ancestors.include?(Ma)", "ks[0].new.class == ks[0]"]
    ask = ["ks.uniq.size", "ks[0] == ks[1]", "ks[0].new.is_a?(ks[1])", "ks[0].superclass", "ks[1] < Ma", "ks[0].new.f", "ks[0].name", "ks.map { |k| k.new.f }", "h[ks[1]]", "ks[1].v", "ks.include?(Ma)"]
    <<~RUBY
      class Ma
        def f = #{int}
        def self.v = @v ||= #{int}
        #{rare(["def self.inherited(k)\n    super\n    puts \"sub\"\n  end"])}
      end
      class Mb < Ma
        def f = super + 1
      end
      def mk(n = 0) = #{form}
      ks = #{pick(["#{times}.times.map { mk }", "Array.new(#{times}) { |i| mk(i) }", "[mk, mk]", "[1, 2, 3].map { |i| #{form} }"])}
      h = { ks[0] => 1, ks[1] => 2 }
      #{rare(["def (ks[0]).w = 1\n", "ks[0].define_method(:f) { 50 }\n"])}#{some(ask, 4).push(*rare(odd).then { _1.empty? ? nil : _1 }).map { "try { #{_1} }" }.join("\n")}
      try { mk.new.f }
    RUBY
  end

  # --- 本体の定数が作る自分のオブジェクト ---

  def objects
    news = ["new(#{int})", "Oa.new(#{int})", "[new(1), new(2)]", "{ a: new(#{int}) }.freeze", "mk(#{int})", "[3, 4].map { |i| new(i) }", "new(LIM)", "new(OUT)", "new(A.n + 1)", "new(new(1).n)", "(new(1) rescue 5)", "[A, new(2)]", rare(["helper(#{int})", "new(self)", "[new(1), name, to_s]", "self.new(1)"]).then { _1.empty? ? "new(#{int})" : _1 }, "make(#{int})"]
    defs = ["def initialize(n) = @n = n", "def initialize(n) = @n = n", "def initialize(n) = @n = dbl(n)", "def dbl(n) = [n, n]", "def dbl(n) = n.to_s", "def self.mk(n) = new(n * 2)", "def self.mk(n) = [n]", "def self.make(n) = [new(n), self]", "attr_reader :n", "LIM = #{int}", "def ==(o) = o.is_a?(Oa)", "def to_s = \"O\#{@n}\"", "def f = A", "def self.all = [A, B]", "p A", "puts A", "p defined?(B)", "p self", "private", "public", "@c = 1", "z = 3", "p A.n", "include Comparable", rare(["def self.new(*) = :mine", "class In; def v = 1; end", "p n", "private_class_method :new"])]
    consts = ["A = #{pick(news)}", "B = #{pick(news)}"]
    parts = ["attr_reader :n", "def initialize(n) = @n = n", *some(defs, 3)].shuffle(random: @rng)
    parts = ["attr_reader :n", "def initialize(n) = @n = n", *some(defs, 3)] if @rng.rand(2).zero?
    consts.each { |c| parts.insert(1 + @rng.rand(parts.size), c) }
    head, tail, path = pick([["", "", ""], ["", "", ""], ["module Om\n  LIM = 60\n", "end\n", "Om::"]])
    <<~RUBY
      OUT = #{int}
      def helper(n) = n + 100
      #{head}class Oa#{maybe(" < Op")}
        #{parts.join("\n  ")}
      end
      #{tail}
    RUBY
      .sub("def helper", "class Op\n  #{maybe("LIM = 70\n  ")}def dbl(n) = n * 5\nend\ndef helper") +
      Array.new(4) { "try { #{pick(["#{path}Oa::A", "#{path}Oa::A.n", "#{path}Oa::B.n", "#{path}Oa::B", "#{path}Oa.all.size", "#{path}Oa::A.equal?(#{path}Oa::A)", "#{path}Oa.new(1).f", "#{path}Oa::B.class", "#{path}Oa::A.dbl(2)"]).sub(/::[AB]\z/, "\\0.class")} }" }.join("\n")
  end
end

rng = Random.new(seed)
RandomCompare.compare("class-form-check", seed, Array.new(count) { ClassFormProgram.new(rng, kind).source })
