# frozen_string_literal: true

# harness/core_reopen_check.rb が使う、ランダムなプログラムの作り方の続き（docs/decisions/2026-12-27-core-reopen-forms.md）。
module CoreReopenProgram
  # 作り方の共通部分
  class Forms
    def initialize(rng) = @rng = rng

    private

    def chance(x) = @rng.rand < x
    def pick(xs) = xs.sample(random: @rng)
    def some(xs, n) = Array.new(n) { pick(xs) }
    def tried(call) = "begin; p(#{call}); rescue StandardError => e; puts e.class; puts e.message.sub(/0x\\h+/, \"\"); end"
  end

  # 組み込みの例外クラスの initialize の置き換え（harness/source_rewrite_error_inits.rb）
  class ErrorInits < Forms
    KLASSES = %w[StandardError ArgumentError TypeError RuntimeError IndexError RangeError FrozenError KeyError ZeroDivisionError].freeze
    INITS = ["(m = \"d\") = super(\"T[\#{m}]\")", "(m = nil)\n    super(m.to_s + \"T\")\n  end", "(m = :none) = super", "(m = \"d\", n = 3) = super(\"\#{m}T\#{n}\")", "(m = nil)\n    x = m.to_s * 2\n    super(x)\n  end",
             "(m = \"d\") = super()", "(*) = super(\"T\")", "(m) = super(\"T\#{m}\")"].freeze
    RAISES = ["raise \"one\"", "raise K", "raise K, \"two\"", "raise K.new(\"three\")", "raise K.new", "raise ArgumentError, \"four\"", "raise(K.new(\"five\", 7))", "Integer(\"zz\")", "[1].fetch(9)", "{ a: 1 }.fetch(:b)",
              "\"a\" + 1", "1 / 0", "nil + 1", "\"a\".freeze << \"b\"", "[1].first(-1)", "raise TypeError.new(\"six\")", "raise e2 = K.new(\"seven\")", "raise K, \"eight\" if x", "Float(\"q\")"].freeze
    CATCHES = ["=> e", "K => e", "StandardError => e", "ArgumentError, TypeError => e", "ArgumentError => e\n    puts \"a\"\n    p e.message\n  rescue IndexError => e"].freeze

    def source
      @k = pick(KLASSES)
      parts = ["def boom(n, x = true)\n  case n\n#{some(RAISES, 5).each_with_index.map { |r, i| "  when #{i} then #{named(r)}\n" }.join}  end\nend"]
      parts << go if chance(0.4)
      @rng.rand(1..2).times { |i| parts << "class #{i.zero? ? @k : pick(KLASSES)}\n  def initialize#{pick(INITS)}\nend" }
      parts << go
      parts << "begin\n  begin\n    boom(#{@rng.rand(5)})\n  rescue #{named(pick(CATCHES[0, 3]))}\n    #{pick(["raise", "raise e", "puts e.message; raise", "begin; boom(#{@rng.rand(5)}); rescue => f; p f.message; end; raise"])}\n  end\nrescue => e3\n  p e3.class, e3.message\nend" if chance(0.6)
      parts << "p #{@k}.new(\"z\").message, (#{@k}.new.message rescue :none)" if chance(0.4)
      parts << "p((boom(#{@rng.rand(5)}) rescue :mod))" if chance(0.4)
      "#{parts.join("\n")}\n"
    end

    private

    def named(s) = s.gsub(/\bK\b/, @k)
    def go = "5.times do |i|\n  begin\n    boom(i)\n  rescue #{named(pick(CATCHES))}\n    puts e.class, e.message\n  rescue StandardError => e\n    puts \"other \#{e.message}\"\n  end\nend"
  end

  # 組み込みのクラスの inspect・to_s の置き換えと、組み込みが中で呼ぶところ（harness/source_rewrite_implicit.rb）
  class Shown < Forms
    VALUES = ["1", "nil", ":a", "\"s\\n\"", "2.5", "[]", "[1, [nil, :b]]", "{ a: 1 }", "{ \"k\" => [2], nil => 1 }", "1..3", "(nil..2)", "Own.new", "[Own.new, 1]", "S.new(1, [2])", "true", "{ b: { c: [] } }", "xs", "v"].freeze
    USES = ["p V", "p V, V", "puts V", "puts V.inspect", "puts V.to_s", "puts \"<\#{V}>\"", "puts [V, V].join(\"-\")", "print V, \"\\n\"", "puts [V, [V]].inspect", "puts \"x\" + V.inspect", "x = p(V)", "puts String(V)", "puts [V].to_s", "p([V].map(&:inspect))", "p([V].map(&:to_s))", "$stdout.puts V",
            "puts({ V => V }.inspect)"].freeze
    BODIES = { "Array" => ["\"A(\#{size})\"", "\"A\" + map(&:inspect).join(\" \")", "\"A\" + map(&:to_s).join(\" \")"], "Hash" => ["\"H(\#{size})\"", "\"H\" + keys.inspect", "map { |k, v| \"\#{k}:\#{v}\" }.join"],
               "Integer" => ["\"i\#{self + 0.5}\"", "\"int\""], "NilClass" => ["\"NIL\""], "Symbol" => ["\"sym\" + size.to_s", "\":\#{name}\""], "String" => ["\"'\" + self + \"'\""], "TrueClass" => ["\"yes\""], "Float" => ["\"f\" + floor.to_s"], "Range" => ["\"r\" + first.to_s"] }.freeze

    def source
      parts = ["S = Struct.new(:a, :b)", "class Own; def initialize = @x = 1; def to_s = \"own\"; def inspect = \"own\"; end", "xs = [3, [nil]]", "v = { k: [1] }"]
      parts.concat(uses(1)) if chance(0.3)
      k = pick(BODIES.keys)
      parts << "class #{k}\n#{[%w[inspect], %w[to_s], %w[inspect to_s]][@rng.rand(3)].map { |m| "  def #{m} = #{pick(BODIES[k])}\n" }.join}end"
      parts.concat(uses(@rng.rand(2..5)))
      "#{parts.join("\n")}\n"
    end

    private

    def uses(n) = some(USES, n).map { |u| u.gsub("V") { pick(VALUES) } }
  end

  # クラスの関数・定数の置き換え、private のメソッド、@x の写し、Class・Module への追加、include するモジュール、名前を書いた send
  # （harness/source_rewrite_core_singleton.rb・_core_constants.rb・_core_mixins.rb・_literal_sends.rb・_core_ivars.rb）
  class Additions < Forms
    MAKERS = { "Array" => [["new", "Array.new(2)", "Array.new", "Array.new(1, 5)"], ["[]", "Array[1, 2]", "Array[]"]], "Hash" => [["new", "Hash.new", "Hash.new(3)"], ["[]", "Hash[[[1, 2]]]"]],
               "String" => [["new", "String.new", "String.new(\"q\")"]], "Range" => [["new", "Range.new(1, 4)"]] }.freeze
    VALUES = ["5", "nil", ":s", "[1, 2]", "{ a: 1 }", "\"st\"", "1..3", "Own.new", "Own", "String", "Tools", "2.5", "true"].freeze

    def source
      @used = []
      parts = ["module Tools; def tooled = [:tool, self.class.to_s]; def both(x = 1) = [x, tooled]; end", "class Own; def initialize = @x = 1; def tag = :own; def to_s = \"o\"; def inspect = \"own\"; end", "vs = [#{some(VALUES, 4).join(", ")}]"]
      @rng.rand(1..3).times do
        parts << send(pick(%i[makers constants hidden slots classes mixins sends]))
        parts.concat(some(@used, 2).map { tried(_1.gsub("V") { pick(VALUES) }) }) if @used.any?
      end
      "#{parts.compact.join("\n")}\n"
    end

    private

    def once(name)
      return if (@seen ||= {})[name]

      @seen[name] = true
      yield
    end

    def makers
      once(:makers) do
        k = pick(MAKERS.keys)
        m, *calls = pick(MAKERS[k])
        @used.concat(calls, ["#{k}.made(1)"])
        "class #{k}\n  def self.#{m}(*a) = #{pick(["[:made, a]", "a.size", "(p :called; nil)"])}\n  def self.made(x) = [x, name]\nend"
      end
    end

    def constants
      once(:constants) do
        k = pick(%w[Integer String Array Hash Math Comparable])
        @used.push("#{k}::LIMIT", "#{k}.limit")
        "#{%w[Math Comparable].include?(k) ? "module" : "class"} #{k}\n  LIMIT = #{pick(["3", "[1, 2].freeze", "\"lim\"", "1 + 2"])}\n  def self.limit = [LIMIT, #{k}::LIMIT]\nend"
      end
    end

    def hidden
      once(:hidden) do
        k = pick(%w[Object Integer Array String])
        @used.push("V.open_one", "V.secret", "[3, \"a\", [1]].map { |x| x.open_one rescue :no }", "V.respond_to?(:open_one)")
        "class #{k}\n  def open_one = [secret, 1]\n  private#{pick(["\n\n", " "])} def secret = :sec\nend"
      end
    end

    def slots
      once(:slots) do
        k, v, more = pick([["Array", "[1, nil]", %w[y.compact y+[] y.map(&:to_s)]], ["Hash", "{ a: nil }", ["y.merge", "y.merge(b: 1) { 3 }", "y.compact", "y.to_h", "y.select { true }"]], ["String", "+\"s\"", ["y + \"\"", "y.upcase", "y.strip"]]])
        @used.push("(y = #{v}; y.mark(1); [y.marked, y.dup.marked])", *more.map { |m| "(y = #{v}; y.mark(1); [(#{m}).marked, y.marked])" }, "(y = #{v}; y.mark(2); z = y.dup; z.mark(3); [y.marked, z.marked, y == z])")
        "class #{k}\n  def mark(v) = (@mark = v)\n  def marked = @mark\nend"
      end
    end

    def classes
      once(:classes) do
        k = pick(%w[Class Module])
        @used.push("Own.born", "Tools.born", "Own.new.class.born(2)", "Integer.born", "V.born", "vs.map { |x| x.born rescue :no }", "vs.map { |x| x.respond_to?(:born) }", "Tools.pair", "V.pair")
        "class #{k}\n  def born(a = 1) = \"\#{name}\#{a}\"\n  def pair = [name, #{pick(["born", "to_s", "1"])}]\nend"
      end
    end

    def mixins
      once(:mixins) do
        ks = %w[String Integer Array Hash Own NilClass].sample(@rng.rand(1..3), random: @rng)
        @used.push("V.tooled", "V.both(3)", "vs.map { |x| x.both rescue :no }")
        ks.map { |k| "class #{k}\n  include Tools\nend" }.join("\n")
      end
    end

    def sends
      once(:sends) do
        @used.push("V.public_send(:twice) { |x| [x] }", "V.send(:twice, &:to_s)", "V.__send__(:label, 1)", "V.send(\"label\", 2)", "vs.map { |x| x.public_send(:label, 3) }")
        "class Object\n  def twice = [yield(self), yield(self)]\n  def label(n) = [n, #{pick(["self.class.to_s", "nil?", "n + 1"])}]\nend"
      end
    end
  end
end
