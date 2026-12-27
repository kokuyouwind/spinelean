# frozen_string_literal: true

# harness/core_reopen_check.rb が使う、ランダムなプログラムの作り方の続き（docs/decisions/2026-12-28-core-calls-review.md）。
module CoreReopenProgram
  # 組み込みのクラスを開いて足すいろいろな定義と、その値を使うところ。使うところの X は値、C はクラスになる
  class Bodies < Forms
    VALUES = { "Integer" => %w[3 (-2) 0], "String" => ['"ab"', '""'], "Symbol" => [":s"], "Array" => ["[1, 2]", "[]", "[[1], nil]"], "Hash" => ["{ a: 1 }", "{}"], "NilClass" => ["nil"], "TrueClass" => ["true"], "FalseClass" => ["false"],
               "Float" => %w[1.5 0.0], "Range" => ["(1..3)"], "Object" => ["5", "nil", '"z"', "[1]", "String"], "Comparable" => ["5", '"z"', "[1]"], "Enumerable" => ["[3, 1]", "{ b: 2 }", "(1..4)"], "Kernel" => ["5", "nil", ":k", "self"],
               "StandardError" => ['StandardError.new("m")', 'ArgumentError.new("q")'], "Exception" => ["RuntimeError.new"], "Class" => %w[String Class], "Module" => %w[Comparable String], "Proc" => ["proc { 1 }"], "Rational" => ["1r"], "Set" => ["Set[1, 2]"] }.freeze
    BODIES = [
      ["K = 7\n  def kk = K", ["X.kk", "C::K", "(K rescue 0)"]],
      ["def ea; yield self; end", ["X.ea { |q| q }", "X.ea", "X.ea { break 5 }", "[X, X].map { |q| q.ea { |z| z.class } }"]],
      ["def oo(a, b = a, *c, d: 4, **e) = [a, b, c, d, e]", ["X.oo(1)", "X.oo(1, 2, 3, d: 5, z: 1)", "X.oo", "X.oo(*[1, 2], **{ d: 3 })"]],
      ["def +(o) = [:plus, o]", ["X + 1", "X.+(2)", "(x = X; x += 1; x)", "[X].sum(X)"]],
      ["def ==(o) = :eq", ["X == 1", "X != 1", "[X].include?(9)", "[X] == [9]"]],
      ["def [](i) = [:at, i]", ["X[1]", "X[]", "X.dig(0)", "(x = X; x[3])"]],
      ["def -@ = :neg\n  def ! = :nott\n  def ~ = :til", ["-X", "!X", "~X", "(not X)", "X ? 1 : 2", "!(1..3)"]],
      ["def <=>(o) = 0", ["X <=> 1", "[X, X].max", "[X, X].sort"]],
      ["def to_s = 'TS'", ["X.to_s", "\"\#{X}\"", "[X].join('-')", "puts(X)", "X.inspect"]],
      ["def inspect = 'IN'", ["X.inspect", "[X]", "X", "{ X => 1 }", "puts([X].inspect)"]],
      ["def to_proc = proc { |q| [q, 1] }", ["[1].map(&X)", "[1].map(&StandardError.new(\"m\"))"]],
      ["def to_ary = [4, 5]", ["(a, b = X; [a, b])", "[[X]].flatten", "[X].each { |a, b| p [a, b] }"]],
      ["def to_a = [6]", ["[*X]", "Array(X)", "X.to_a"]],
      ["def to_hash = { a: 1 }", ["{ **X }", "Hash(X)", "{}.merge(X)"]],
      ["def coerce(o) = [o, 3]", ["1 + X", "2.5 * X", "X.coerce(1)"]],
      ["def deconstruct = [1]", ["(case X; in [x] then x; else 0; end)", "X.deconstruct"]],
      ["def deconstruct_keys(k) = { a: 5 }", ["(case X; in { a: } then a; else 0; end)"]],
      ["def f1 = f2\n  private\n  def f2 = 6", ["X.f1", "X.f2", "X.send(:f2)", "X.respond_to?(:f2)"]],
      ["alias sz to_s\n  alias_method :nn, :inspect", ["X.sz", "X.nn"]],
      ["def self.mk = [name, 1]", ["C.mk", "C.respond_to?(:mk)"]],
      ["def rr = is_a?(C) ? self.class : 0", ["X.rr"]],
      ["def rr = [1].map { |z| [self, z] }", ["X.rr"]],
      ["def freeze = 5\n  def dup = 6", ["X.freeze", "X.dup"]],
      ["def nil? = zork\n  def size = 40", ["X.nil?", "X.size", "p(*[X].map(&:size))"]],
      ["def map = 11\n  def first = 12\n  def between?(a, b) = 13", ["X.map { |q| q }", "X.first", "X.between?(X, X)"]],
      ["include Comparable\n  def <=>(o) = 1", ["(X < X)", "X.between?(X, X)", "C.include?(Comparable)", "C.ancestors.include?(Comparable)"]]
    ].freeze

    def source
      c = pick(VALUES.keys)
      bodies = BODIES.sample(@rng.rand(1..2), random: @rng)
      parts = bodies.map { |b, _| "#{space(c)}\n  #{b.gsub(/\bC\b/, c)}\nend" }
      uses = bodies.flat_map { _1[1] }.sample(@rng.rand(2..4), random: @rng)
      uses.each do |u|
        v = pick(chance(0.12) ? VALUES.values.flatten : VALUES[c])
        parts << tried(u.gsub(/\bX\b/) { v }.gsub(/\bC\b/, c))
      end
      "#{parts.join("\n")}\n"
    end

    private

    def space(c) = "#{%w[Comparable Enumerable Kernel].include?(c) ? "module" : "class"} #{c}"
  end

  # 開いたクラスの中と外での、ない名前の呼び出し。例外のクラスと、受け手の書き方（main・nil・class String）が見える
  class Names < Bodies
    INSIDE = ["zork", "zork()", "zork(1)", "self.zork", "size", "name", "[size, 1]", "new", "upcase", "secret", "self.secret"].freeze
    OUTSIDE = ["f", "f()", "self.f", "X.f", "X.f", "X.f", "X.f(1)", "secret", "self.secret", "X.secret", "self.other", "X.other", "X.g"].freeze

    def source
      c = pick(VALUES.keys)
      d = pick([c, c, "Kernel", "Object", "Comparable", "Class"])
      parts = ["#{space(c)}\n  def f = #{pick(INSIDE)}\nend"]
      parts << "#{space(d)}\n  #{pick(["def secret = :two", "private def secret = :sec", "def g = f", "def g = 1"])}\nend"
      parts << "module Extra\n  def other = #{pick(INSIDE[0, 4])}\nend\n#{pick(["class Own; extend Extra; end", "class NilClass; include Extra; end"])}" if chance(0.3)
      parts << between if chance(0.3)
      @rng.rand(2..4).times do
        v = pick(chance(0.3) ? VALUES.values.flatten : VALUES[c])
        parts << tried(pick(OUTSIDE).gsub(/\bX\b/) { parts.any? { |t| t.include?("class Own;") } && chance(0.3) ? "Own" : v })
      end
      "#{parts.join("\n")}\n"
    end

    private

    # モジュールのメソッドが、入れた先のクラスのどれかだけが持つ名前を呼ぶ
    def between
      far = pick(["def far(x = 1) = 8", "private def far(x = 1) = 8", "private\n  def far(x = 1) = 8", "attr_reader :far", "protected def far = 8"])
      ["module Mid\n  def mid = #{pick(%w[far far far() far(1) self.far])}\nend", "class Has\n  include Mid\n  #{far}\nend", "class Under < Has; end", "class Lacks; include Mid; end",
       *%w[Has Under Lacks].map { |k| tried("#{k}.new.mid") }].join("\n")
    end
  end
end
