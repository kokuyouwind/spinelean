# frozen_string_literal: true

# 小さな書き方（値の変わる定数・initialize の途中の return・`$_`・`$VERBOSE`・`$\`・`{ x: }`・`s[i, n] += v`・`for $g in xs`・入れ子の多重代入・
# rescue のある redo・オブジェクトの extend・後に書いた def を def の中から呼ぶ形・nil との `=~`）の、ランダムな差分テスト
# （docs/decisions/2026-12-29-short-forms.md）。
#
#   $CRUBY harness/short_form_check.rb [--seed N] [--count N] [--jobs N]

require_relative "semantics_compare"

class ShortFormCase
  HEAD = <<~RUBY
    def try
      p yield
    rescue NameError, TypeError, ArgumentError, IndexError, FrozenError, RuntimeError => e
      puts "\#{e.class}: \#{e.message}"
    end
  RUBY

  def initialize(rng) = @rng = rng

  def source = pick([method(:constants), method(:constants), method(:returns), method(:returns), method(:last_lines), method(:flags), method(:words), method(:nested), method(:redos), method(:extends), method(:extends), method(:early), method(:early), method(:nils)]).call

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def times(n, &) = Array.new(n, &)
  def some(xs, n) = times(n) { pick(xs) }
  def lines(xs) = xs.join("\n")

  # --- 値の変わる定数 ---

  def constants
    first = pick(["1", "0", "nil", "\"a\"", "[1]", "false", "2.5"])
    ops = ["A += 1", "A ||= 7", "A &&= 8", "A = 3", "A = [A, 2]", "A, z = 5, 6", "M::X += 2", "M::X ||= 9", "M::X = 4", "q, M::X = 1, 2", "p A", "p M::X", "p a_of", "p K.new.a", "p K.new.x", "p M.x",
           "p((A += 1))", "2.times { |i| A = i }", "p [1, 2].map { |v| [v, A] }", "p(A.missing(A = 5)) rescue p $!.class", "case 3 when A then p :same else p :other end"]
    rare = ["class K; A = :own; end; p K.new.a", "p K::A", "p Object::A", "p defined?(A)", "class L < K; def l = A; end; p L.new.l", "module M; X = 6; end", "p M.constants", "class K; include M; end; p K.new.x"]
    HEAD + <<~RUBY
      #{"p A rescue p $!.class\n" if chance(0.1)}A = #{first}
      module M
        X = #{pick(%w[0 10 nil])}
        def self.x = X
        #{pick(["Y = X", "A = :inner", "", ""])}
      end
      class K
        def a = A
        def x = #{pick(["M::X", "A"])}
      end
      def a_of = A
      #{lines(times(8) { |_| s = pick(chance(0.05) ? rare : ops); s.start_with?("p ") || s.include?("=") && !s.include?("A += ") && !s.include?("X += ") ? s : "begin; #{s}; rescue NoMethodError, TypeError => e; puts e.message; end" })}
      p A, M::X
    RUBY
  end

  # --- initialize の途中の return ---

  def returns
    stop = -> { "return#{pick(["", "", " 5", " 1, 2", " (@n = 9)"])}#{pick([" if x == 1", " unless x", " if x.nil? || x == 2", ""])}" }
    steps = ["@a = x", "@b = [x]", "@n = (@n || 0) + 1", "[1, 2].each { |v| @n = v; #{stop.call} }", "while true; @n = 3; break; end", "[1, 2].each { |v| next if v == 1; @b = v }", "raise \"r\" if x == 3",
             "log { @a = 5 }", "1.times { break if x }", "begin; @a = 1; #{stop.call}; ensure; @c = 2; end", "case x when 1 then return else @c = 1 end"]
    body = times(3) { chance(0.4) ? stop.call : pick(steps) } + [pick(steps)]
    tail = pick(["", "", "rescue => e\n    @b = e.message\n    #{stop.call}\n    @c = 0", "ensure\n    @d = 1"])
    HEAD + <<~RUBY
      class K
        attr_reader :a, :b, :c, :n
        def initialize(x = nil)
          #{body.join("\n    ")}
        #{tail}
        end
        def log = yield
        def all = [@a, @b, @c, @n, @d]
      end
      class Sub < K
        def initialize(x)
          #{pick(["super", "super(x)", "super()"])}
          #{pick(["return if x == 2", "@s = 1", "@a = 0"])}
          @s = 7
        end
        def all = super + [@s]
      end
      [nil, 1, 2, 3].each { |x| try { K.new(x).all }; try { Sub.new(x).all } }
      try { K.new.class }
    RUBY
  end

  # --- $_ と print ---

  def last_lines
    steps = ["$_ = \"#{pick(%w[ab bcd xyz])}\\n\"", "$_ = nil", "print", "$stdout.print", "p $_", "puts \"hit\" if /b/", "puts \"miss\" unless /b(.)/", "p(/c/ ? $~[0] : 0)", "p f(\"q\")", "p f(\"b\"), $_", "[\"ab\", \"z\"].each { |l| $_ = l; puts l if /a/ && $_ }",
             "p(~/b/)", "$_ += \"!\" if $_", "p g", "p g(1)", "p((/z/ or /b/) ? 1 : 2)"]
    HEAD + <<~RUBY
      def f(s)
        $_ = s
        return :b if /b/
        $_
      end
      def g(x = ($_ = "dflt"), y = $_) = [x, #{pick(["$_", "y", "($_ = 3)"])}]
      #{lines(times(8) { pick(steps) })}
    RUBY
  end

  # --- $VERBOSE・$\ ---

  def flags
    steps = ["$VERBOSE = nil", "$VERBOSE = true", "old = $VERBOSE", "$VERBOSE = old if defined?(old) || true", "$VERBOSE = 3", "p $VERBOSE", "p $-v, $-w", "$DEBUG = 1", "p $DEBUG, $-d", "p(($VERBOSE = nil))", "p(($-w = 5))", "warn \"w\"", "p quiet { $VERBOSE }"]
    steps.reject! { |s| s.include?("defined?") }
    prints = ["$\\ = \"|\\n\"", "$\\ = nil", "$\\ = \"!\"", "print \"a\"", "print \"b\", 1", "$stdout.print \"d\"", "puts \"p\"", "p print(\"z\")", "p $\\", "2.times { |i| print i }"]
    HEAD + <<~RUBY
      def quiet
        was = $VERBOSE
        $VERBOSE = nil
        yield
      ensure
        $VERBOSE = was
      end
      old = nil
      #{"$LOAD_PATH.unshift(\"lib\")\n$: << File.join(\"a\", \"b\")" if chance(0.3)}
      #{lines(times(6) { pick(chance(0.6) ? steps : prints) })}
      #{lines(some(prints, 4)) if chance(0.5)}
    RUBY
  end

  # --- { x: }・s[i, n] op= v・for・BEGIN ---

  def words
    steps = ["h = { x:, y: }\np h", "p({ y:, z: 1 })", "p take(x:, y:)", "s[0, 2] += \"!\"\np s", "s[1, 1] *= 2\np s", "s[at(1), at(2)] += \"-\"\np s", "s[9, 1] ||= \"q\"\np s", "s[0, 1] &&= \"w\"\np s", "xs[0, 2] += [7]\np xs", "xs[1, 1] ||= 0\np xs",
             "for $g in [1, 2]; p $g; end", "for $g, q in [[1, 2], [3, 4]]; p [$g, q]; end", "for a, $h in { b: 1 }; p a, $h; end\np $h", "p $g", "t.each { |w| w => { v: }; p v }", "p [x, y].then { |x, y| { x:, y: } }"]
    HEAD + <<~RUBY
      def take(x:, y: 0) = [x, y]
      def at(i) = (print(i, " "); i)
      x = 1
      y = "two"
      s = +"hello"
      xs = [1, 2, 3]
      t = [{ v: 1 }]
      #{lines(times(6) { "begin\n#{pick(steps)}\nrescue TypeError, NoMethodError, IndexError => e\n  puts e.class\nend" })}
      #{"BEGIN { puts :first }" if chance(0.4)}
      #{"BEGIN { puts :second }" if chance(0.2)}
      p x, y, s, xs
    RUBY
  end

  # --- 入れ子の多重代入と to_ary ---

  def nested
    lefts = ["(a, b), c", "a, (b, c)", "((a, b), c), d", "a, b", "(a, b), (c, d)"] + (chance(0.15) ? ["a, (*b, c), d", "(a, *b), c"] : [])
    values = ["Pair.new(Pair.new(1, 2), 3)", "Pair.new([7, 8], 9)", "Plain.new", "1, Pair.new(4, 5)", "Pair.new(Pair.new(Pair.new(1, 2), 3), 4)", "[Pair.new(1, 2), 5]", "nil", "Pair.new(None.new, 2)", "Bad.new", "mk"]
    HEAD + <<~RUBY
      class Pair
        def initialize(a, b) = (@a, @b = a, b)
        def to_ary = #{pick(["[@a, @b]", "(puts(:to_ary); [@a, @b])"])}
        def inspect = "P"
      end
      class Plain; def inspect = "plain"; end
      class None; def to_ary = nil; def inspect = "none"; end
      class Bad; def to_ary = 5; end
      def mk = Pair.new(Pair.new(9, 10), 11)
      a = b = c = d = nil
      #{lines(times(5) { v = pick(values); l = pick(lefts); chance(0.2) && !v.start_with?("1,") ? "try { r = (#{l} = #{v}); r }" : "try { #{l} = #{v}; [a, b, c, d] }" })}
      p a, b, c, d
    RUBY
  end

  # --- redo ---

  def redos
    body = pick(["p [x, n]", "n > 5 ? break : p(x)", "next x if n > 2; p n", "raise \"r\" if x == 2; p x"])
    HEAD + <<~RUBY
      n = 0
      r = #{pick(["[1, 2]", "2.times", "[3, 2, 1]"])}.#{pick(%w[each map])} do |x|
        n += 1
        #{pick(["x = 9 if n == 1", "x += 1", "y = (y || 0) + 1; p y"])}
        redo if #{pick(["n < 3", "n == 2", "n.odd? && n < 6"])}
        #{body}
      #{pick(["", "rescue => e\n  p e.message", "rescue RuntimeError\n  next 5\nensure\n  p :done"])}
      end
      p r.class, n
    RUBY
  end

  # --- オブジェクトの extend ---

  def extends
    uses = ["o.tag", "q.tag", "o.extra", "q.extra", "o.is_a?(M)", "q.is_a?(M)", "o.is_a?(N)", "o.look", "q.look", "o.kind_of?(K)", "K.new.is_a?(M)", "[o, q].map { |v| v.is_a?(M) }", "o.bump", "o.bump", "o.respond_to?(:extra)", "o.class", "Up.new.is_a?(M)", "o.arg(1, k: 2)"]
    rare = ["M === o", "o.singleton_methods", "o.dup.extra", "case o when M then 1 else 2 end", "o.inspect.size > 0"]
    seq = ["o.extend(M)", "o.extend(N)", "q.extend(N)", "o.extend(M)"].sample(1 + @rng.rand(2), random: @rng)
    HEAD + <<~RUBY
      module M
        def tag = "m"
        def extra = [:extra, tag#{pick(["", ", self.class"])}]
        def bump = (@n = (@n || 0) + 1)
        def arg(x, k: 0) = [x, k]
      end
      module N
        def tag = "n"
      end
      module Unused; def tag = [super]; end
      class Up; def tag = "up"; def mine? = is_a?(M); end
      class K < Up
        #{"def tag = \"k\"" if chance(0.6)}
        #{"include N" if chance(0.2)}
        def look = [tag, mine?]
      end
      o = K.new
      q = #{pick(["K.new", "Up.new", "K.new"])}
      #{lines(times(3) { "try { #{pick(uses.grep_v(/extra|bump|arg/))} }" })}
      #{seq[0]}
      #{lines(times(3) { "try { #{pick(chance(0.05) ? rare : seq[0].include?("o.extend(M)") ? uses.grep_v(/q\.extra/) : uses.grep_v(/extra|bump|arg/))} }" })}
      #{seq[1]}
      #{lines(times(5) { "try { #{pick(seq.include?("o.extend(M)") ? uses.grep_v(/q\.extra/) : uses.grep_v(/extra|bump|arg/))} }" })}
    RUBY
  end

  # --- 後に書いた def を、def の中から呼ぶ ---

  def early
    go = chance(0.1)
    calls = ["a", "a2(1)", "K.new.f", "K.g", "b", "b2", "yield_a { 1 }", "[1].map { a }", "a3", "Sub.new.f"]
    HEAD + <<~RUBY
      def a = later
      def a2(x) = [x, later#{pick(["", "?", "", ""])}]
      def a3(x = later) = x
      def b = a
      def b2 = [1].map { |v| later }
      def yield_a = [yield, a]
      class K
        def f = later
        def self.g = #{pick(["later", "new.f"])}
        #{"def go(c) = [c.name, a]" if go}
      end
      class Sub < K; end
      #{"try { K.new.go(K) }" if go}
      #{lines(times(4) { "try { #{pick(calls)} }" })}
      #{pick(["def later = :now", "def later(x = 5) = x", "def later\n  [:body]\nend"])}
      def later? = :asked
      #{lines(times(4) { "try { #{pick(calls)} }" })}
    RUBY
  end

  # --- nil と =~ ---

  def nils
    subjects = ["nil", "s", "t", "xs[0]", "xs[1]", ":cb", "find(\"b\")", "find(\"q\")", "\"abc\""]
    HEAD + <<~RUBY
      def find(x) = ["abc", "b"].find { |v| v == x }
      def look(v) = (("xyz" =~ /(y)/); [#{pick(["v =~ /(b)/", "v !~ /(b)/", "(v =~ /b(.)/ ? $1 : 0)"])}, $1])
      s = nil
      t = "ab"
      xs = [nil, "bc"]
      #{lines(times(5) { "\"abc\" =~ /(a)/\np(#{pick(subjects)} #{pick(%w[=~ !~])} /(#{pick(%w[b z c])})/, $~ && $1)" })}
      p look(nil), look("abc"), look("z")
    RUBY
  end
end

opts = SemanticsCompare.options(ARGV, seed: 1, count: 300)
SemanticsCompare.run("short-form-check", opts, least: 6) { |rng| ShortFormCase.new(rng).source }
