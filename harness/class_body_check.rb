# frozen_string_literal: true

# 値にしたクラスの定数・どこにもない定数・本体の文の中で定義する定数・each のない Enumerable・<=> のない Comparable・`===` などの undef
# （docs/decisions/2026-12-27-class-bodies.md）のランダムな差分テスト。
#
#   $CRUBY harness/class_body_check.rb [--seed N] [--count N]

require_relative "random_compare"

seed = 1
count = 160
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/class_body_check.rb [--seed N] [--count N]"
  end
end

class ClassBodyProgram
  TRY = "def try\n  p yield\nrescue NameError, TypeError, ArgumentError => e\n  puts \"\#{e.class}: \#{e.message}\"\nend"
  PARTS = %i[values values missing writes mixins mixins undefs].freeze

  def initialize(rng) = @rng = rng

  def source = [TRY, *Array.new(1 + @rng.rand(2)) { pick(PARTS) }.uniq.map { send(_1) }].join("\n")

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def some(xs, n) = xs.shuffle(random: @rng).take(n)
  def int = @rng.rand(9)
  def maybe(s) = @rng.rand(2).zero? ? s : ""
  # 書き換えが断るはずの書き方。たまに入れる
  def rare(xs) = @rng.rand(16).zero? ? pick(xs) : ""

  # --- 値にしたクラスの定数 ---

  # モジュールを混ぜ、継承したクラスを、定数の一部を定義しながら並べる
  def values
    names = %w[Va Vb Vc Vd]
    mods = %w[Ma Mb].map { |m| "module #{m}\n#{consts}end" }
    classes = names.each_with_index.map do |k, i|
      up = maybe(" < #{names[@rng.rand(i)]}") if i.positive?
      mix = maybe("  #{pick(%w[include prepend])} #{pick(%w[Ma Mb])}\n")
      own = [consts, mix].shuffle(random: @rng).join
      "class #{k}#{up}\n#{own}#{maybe("  def f = self.class::KA\n")}#{rare(["  def ==(o) = true\n", "  def raise(*) = 7\n", "  def self.include(*) = nil\n", "  def class = Va\n", "  include Comparable\n  def <=>(o) = 0\n", "  define_method(\"raise\") { |*xs| 7 }\n"])}#{maybe("  def self.g = self::KB\n")}end"
    end
    look = pick(["def look(k) = k::KA", "def look(k)\n  k::KB\nend", "def look(k) = [k::KA, 1]", "def look(k) = k.const_get(:KA)", "def look(k) = (defined?(k::KA) ? k::KA : :none)", "def look(k) = k::KB + 1"])
    parts = [*mods, *classes]
    # 途中で呼んでも、後で定義するクラスの名前は読まない
    parts.insert(2 + @rng.rand(parts.size - 1), look)
    at = parts.index(look)
    early = parts[0..at].filter_map { _1[/\Aclass (\w+)/, 1] }
    # 値を渡した後で、開き直して定数を足す
    parts.push("try { look(#{k = pick(names)}) }", "class #{k}\n#{consts}end", "try { look(#{k}) }") if @rng.rand(6).zero?
    # 別の名前で開き直して、定数を足す
    parts.push("Vz = #{k = pick(names)}\nclass Vz\n#{consts}end", "try { look(Vz) }", "try { look(#{k}) }") if @rng.rand(4).zero?
    parts.insert(at + 1, "try { look(#{pick(early)}) }") if early.any? && @rng.rand(2).zero?
    asks = Array.new(4) { "try { #{pick(["look(#{pick(names)})", "look(#{pick(names)})", "look(#{pick(["3", "nil", "\"s\"", ":y", "1.5", "Va.new"])})", "[#{some(names, 2).join(", ")}].map { |k| k::KB }", "Va.new.f", "Vb.g", "look(#{pick(%w[Ma Mb])})"])} }" }
    [*parts, *asks].join("\n")
  end

  def consts = [maybe("  KA = #{int}\n"), maybe("  KB = #{int}\n")].join

  # --- どこにもない定数 ---

  def missing
    use = -> { pick(["Nope", "Nope.new(#{int})", "Nope::Deep", "[1, Nope]", "Nope.f { 1 }", "\"a\#{Nope}\"", "Ka::Nope", "Ka::Kb::Nope", "::Nope", "x = Nope", "#{int} + Nope", "p(1, Nope)", "Nope && 1", "Ka::Late", "Nope.f(1) { |c| c.g }.h", "Nope.f(z = 1)", "Later"]) }
    head = pick(["class Kd < Nope", "class Kd < Ka::Nope", "class Kd < Later"])
    <<~RUBY
      module Ka
        class Kb
          def f = #{use.call}
          #{rare(["def raise(*) = 7", "define_method(\"raise\") { |*xs| 7 }"])}
          def self.g = #{use.call}
          class << self
            def h = #{pick(["Nope", "[Nope]", "Kb"])}
          end
        end
        def self.k(x) = x.positive? ? #{use.call} : x
      end
      try { Ka::Kb.new.f }
      try { Ka::Kb.g }
      try { Ka::Kb.h }
      try { Ka.k(#{int}) }
      try { #{use.call} }
      begin
        #{head}
          puts :body
        end
      rescue NameError => e
        puts e.message
      end
      class Later; end
      p Later.new.is_a?(Later)
      try { #{pick(["defined?(Nope)", "defined?(Nope::A) || 1", "Kd", "Later.name"])} }
    RUBY
  end

  # --- 本体の文の中で定義する定数 ---

  def writes
    kind = pick(%w[class module])
    rhs = pick(["1, \"b\", :c", "[1, 2]", "[#{int}, nil, [3]]", "7", "nil", "[4, 5].map { |x| x * #{int} }", "pair(#{int})"])
    left = pick(["WA, WB", "WA, *WB", "*WA, WB", "WA, (WB, *)", "WA, WB, WC", "@iv, WB", "$gv, WB"])
    more = pick(["p(WD = #{int})", "WD = (WE = #{int}) + 1", "WD ||= #{int}", "p [WD = #{int}, 2]", "puts((WD = [#{int}]).size)", "p((WD = #{int}), Wk::WD)", "p(show(WD = #{int}))", "$gx = (WD = \"s\")"])
    names = %w[WA WB WC WD WE].select { |n| (left + more).include?(n) }
    <<~RUBY
      def pair(n) = [n, n + 1]
      def show(x) = defined?(Wk::WD) ? [x, Wk::WD] : x
      #{kind} Wk
        #{left} = #{rhs}
        #{more}
        def self.all = [#{names.join(", ")}]
      end
      p Wk.all, #{names.map { "Wk::#{_1}" }.join(", ")}
    RUBY
  end

  # --- each のない Enumerable・<=> のない Comparable ---

  def mixins = pick([:enumerable, :comparable]).then { send(_1) }

  def enumerable
    calls = ["to_a", "map { |x| x }", "first", "count", "sort", "min", "sum", "include?(1)", "each_with_index { |x, i| x }", "reduce { |a, b| a }", "to_a.size", "each { |x| x }", "each_slice(2) { |x| x }", "zip([1])", "select { true }", "entries", "inject(:+)"]
    <<~RUBY
      class Ea
        include Enumerable
        def f = #{pick(["first", "map { |x| x }", "to_a", "3"])}
      end
      class Eb < Ea#{maybe("\n  def each\n    yield 1\n    yield 3\n  end")}
      end
      #{some(calls, 4).map { |c| "try { #{pick(%w[Ea Eb])}.new.#{c} }" }.join("\n")}
      try { #{pick(%w[Ea Eb])}.new.f }
      try { [*#{pick(%w[Ea Eb])}.new] }
    RUBY
  end

  def comparable
    eq = pick(["", "", "  def ==(o) = true\n", "  def ==(o) = o.is_a?(Ca) && @n == o.n\n"])
    ops = ["a < b", "a <= a", "a >= b", "a > a", "a == b", "a == a", "a != b", "a.between?(a, a)", "a.between?(b, a)", "a.clamp(a, a).equal?(a)", "a.clamp(b, b).equal?(a)", "a < 1", "a == 1", "a <=> b", "a <=> a", "[a, b].min.equal?(a)", "[a, a].max.equal?(a)", "c < a", "a <= c", "c == a"]
    <<~RUBY
      class Ca
        include Comparable
        attr_reader :n
        def initialize(n) = @n = n
      #{eq}end
      class Cb < Ca#{maybe("; def <=>(o) = n <=> o.n")}; end
      a = Ca.new(1)
      b = Ca.new(#{pick([1, 2])})
      c = Cb.new(#{int})
      #{some(ops, 7).map { "try { #{_1} }" }.join("\n")}
    RUBY
  end

  # --- undef ---

  def undefs
    m, call = pick([["===", "case 1; when u then :hit; else :no; end"], ["===", "u === 1"], ["dup", "u.dup.v"], ["clone", "u.clone.v"], ["==", "u == 1"], ["to_s", "\"\#{u}\".size"]])
    own = maybe("  def #{m}(#{%w[=== ==].include?(m) ? "o" : ""}) = #{pick(%w[true false self])}\n")
    <<~RUBY
      class Ua
        def v = 3
      #{own unless m == "to_s"}end
      u = Ua.new
      #{maybe("try { #{call} }") unless m == "to_s"}
      class Ua
        #{pick(["undef_method :#{m}", "undef #{m}"])}
      end
      try { #{call} }
      p u.v
    RUBY
  end
end

rng = Random.new(seed)
RandomCompare.compare("class-body-check", seed, Array.new(count) { ClassBodyProgram.new(rng).source })
