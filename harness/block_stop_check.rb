# frozen_string_literal: true

# 引数・ブロック・列挙と、ファイル・スレッドの書き換えが、読むのをやめる条件を狭めた所の、条件の境目の両側を作るランダムな差分テスト
# （docs/decisions/2026-12-30-block-and-file-stops.md）。
#
#   $CRUBY harness/block_stop_check.rb [--seed N] [--count N] [--jobs N]

require_relative "semantics_compare"

class BlockStopCase
  HEAD = <<~RUBY
    def try
      p yield
    rescue NameError, TypeError, ArgumentError, IndexError, RuntimeError, FiberError, LocalJumpError => e
      puts "\#{e.class}: \#{e.message}"
    end
    def say(x) = (puts "say \#{x}"; x)
  RUBY

  KINDS = %i[enumerators blind_enumerators yielder_values module_inspects proc_blocks optional_blocks twice_named alias_supers block_supers block_order bare_enumerables
             module_inits range_changes constants_at_birth ignored_blocks fibers_across fiber_variables poured_queues first_writes object_files shown_paths].freeze

  def initialize(rng) = @rng = rng

  def source
    kind = pick(KINDS)
    head = HEAD
    # Fiber を使わないファイルの `rescue FiberError` は読めない
    head = head.sub(", FiberError", "") unless kind == :fibers_across
    kind == :yielder_values ? send(kind) : head + send(kind)
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def lines(n, &) = Array.new(n, &).join("\n")
  def some(xs, least = 1) = xs.sample(least + @rng.rand(xs.size - least + 1), random: @rng)

  # --- to_enum を返す each。空なら写しを返すもの、本体が何かを変えるもの ---

  def enumerators
    <<~RUBY
      class C
        include Enumerable
        def initialize(a) = @a = a
        #{pick(["", "", "def initialize_copy(o) = puts(\"copy\")"])}
        def each
          return #{pick(%w[to_enum enum_for])}(:each) unless block_given?
          return #{pick(%w[self.dup clone dup self])} if @a.empty?
          #{pick(["", "", "puts \"walk\"", "@n = 1"])}
          @a.each { |x| yield x }
          self
        end
      end
      c = C.new(#{pick(["[1, 2, 3]", "[1, 2, 3]", "[]", "[:a, 5]"])})
      out = []
      #{pick(["", "gen = Enumerator.new { |y| y << 4; y << 5 }\np gen.take(1), gen.to_a", "gen = Enumerator.new { |y| y = []; y << 4 }"])}
      e = c.each
      #{lines(4) { pick(["p e.next", "p e.to_a", "p c.map { |x| x }", "p c.each { |x| out << x }.equal?(c)", "p e.class", "p c.each.with_index.to_a", "p e.take(1), e.drop(1)"]) }}
      p out
    RUBY
  end

  # --- ブロックに渡す値の数が文面からわからない Enumerator ---

  def blind_enumerators
    <<~RUBY
      class Box
        def initialize(h) = @h = h
        def pick = [@h, 1].first
        def #{m = pick(%w[select reject keep])}(*args, &block)
          return #{pick(%w[to_enum enum_for])}(:#{m}) unless block_given?
          pick.tap { |hash| hash.#{pick(%w[select! reject! keep_if delete_if])}(*args, &block) }
        end
      end
      b = Box.new({"a" => 1, "b" => 5})
      e = b.#{m}
      #{lines(3) { pick(["p b.#{m}.class", "p b.#{m} { |k, v| v > 3 }", "p e.is_a?(Enumerator)", "p e.nil?", "p e.to_a", "p e.each { |k, v| v == 1 }"]) }}
    RUBY
  end

  # --- `y << v` の値が、本体の値の配列に入る Enumerator ---

  def yielder_values
    <<~RUBY
      def mk(f) = f ? Enumerator.new { |y| #{pick(["puts \"a\"; ", ""])}#{pick(["[y.yield(1), y << 3]", "[y.yield(1, 2), y << 3]", "[0, [y << 3]]", "[y << 1, y << 2]", "y << 1", "y << 1 << 2", "(y << 1; 5)"])} } : 5
      r = mk(true).each { |a, b| #{pick(["[a, b]", "p a; a", "puts [a, b].inspect; 7"])} }
      begin
        #{pick(["p r.size", "p r.class", "p r[0]", "p r[1].nil?", "p r[0].class", "p r == 5", "raise \"boom\""])}
      rescue => e
        puts e.message
      end
      #{pick(["p r.first", "puts 1", "p mk(true).to_a", "puts r[1]", "r[1] << 4"])}
    RUBY
  end

  # --- モジュールに書いた、省ける引数のある inspect ---

  def module_inspects
    <<~RUBY
      module Shown
        def inspect#{pick(["(depth = 1)", "(depth = 1, x = depth + 1)", "", "(*r)", "(depth)", "(depth = 1, k: 2)"])} = "\#{self.class.name}/#{pick(["", "\#{depth}"])}"
      end
      class M
        include Shown
      end
      class K < M; end
      class O
        include Shown
        #{pick(["", "def inspect = \"own\"", "def inspect(n = 3) = \"own\#{n}\""])}
      end
      #{lines(5) { "try { #{pick(%w[M K O])}.new#{pick(["", ".inspect", ".inspect(4)", ".inspect(1, 2)", ".then { |x| [x] }", ".then { |x| {a: x} }"])} }" }}
    RUBY
  end

  # --- ブロックを受け取る Proc に、Symbol や Proc を渡す ---

  def proc_blocks
    made = [["->(&b)", ""], ["lambda { |&b| ", "}"], ["proc { |&b| ", "}"]]
    body = pick(["[1, 2, 3].select(&b)", "[1, 2].map(&b)", "{a: 1}.map(&b)", "b ? b.call(4) : :none", "b.class", "b&.lambda?", "b&.arity", "(1..3).each(&b)", "[[1, 2], [3, 4]].map(&b)"])
    head, tail = pick(made)
    <<~RUBY
      f = #{tail.empty? ? "#{head} { #{body} }" : "#{head}#{body} #{tail}"}
      b = 5
      #{lines(5) { "try { f.#{pick(["call(&:odd?)", "call(&:succ)", "(&:to_s)", "call { |x| x }", "call { |x, y| [y, x] }", "call", "call(&nil)", "call(&:size)", "call(&->(x) { x })", ("call(&:nope)" if chance(0.3))].compact)} }" }}
      p b
    RUBY
  end

  # --- 省ける引数のあるブロックと、ほかのメソッドを Method の値にするファイル ---

  def optional_blocks
    <<~RUBY
      def run(a) = (yield(a); #{pick(["yield", "yield(a, 2)", "yield a"])})
      def pass(a, &b) = run(a, &b)
      def give = proc { |t = 7| t }
      def other(x = 1) = [x]
      try { #{pick(["run", "pass"])}(3) { |t = 4| p t; t } }
      try { #{pick(["run", "pass"])}(3) { |t = 4, u = 5| p [t, u]; u } }
      g = give
      try { [g.call, g.call(1), g.call(1, 2)] }
      #{pick(["try { method(:other).call }", "try { method(:other).call(3) }", "try { method(\"other\").to_proc.call(2) }", "try { method(:run).call(2) { |t = 1| t } }", "try { method(:give).call.call }", "n = :run\ntry { method(n).arity }"])}
    RUBY
  end

  # --- 同じ名前の引数が2つある Proc ---

  def twice_named
    list = [pick(["_, _", "a, _, _", "_"]), pick(["_ = 1", "b = 2", nil]), pick(["*_", nil]), pick(["_:", "k:", nil]), pick(["_: 2", nil]), pick(["**_", nil]), pick(["&_", nil])].compact.join(", ")
    <<~RUBY
      l = #{pick(["->(#{list}) { 1 }", "proc { |#{list}| 1 }", "lambda { |#{list}|\n  p 1\n}"])}
      p l.parameters
      p l.arity#{pick(["", ", l.lambda?"])}
      #{pick(["", "", "", "try { l.call(1, 2) }"])}
    RUBY
  end

  # --- alias で付けた名前のメソッドを呼ぶ super ---

  def alias_supers
    <<~RUBY
      module Tr
        def b(n#{pick(["", ", m = 2"])}) = "b\#{n}#{pick(["", "\#{yield(n)}", "\#{__method__}"])}"
        #{pick(["alias a b", "alias_method :a, :b"])}
        #{pick(["", "alias c b", "def c(n) = \"c\#{n}\"", "def b(n) = \"late\#{n}\"", "def a(n) = \"over\#{n}\""])}
      end
      class P
        def g(n) = "g\#{n}"
        alias h g
      end
      class C < P
        #{pick(["include Tr", "include Tr", "extend Tr\n  include Tr"])}
        #{some(["def a(n) = \"A\" + super", "def b(n) = \"B\" + super(n + 1)", "def h(n) = \"H\" + super", "def g(n) = \"G\" + super", "def a(n)\n    return super if n > 1\n    :small\n  end"]).join("\n  ")}
      end
      class D < C
        #{pick(["", "def a(n) = \"D\" + super.to_s", "def h(n) = [super]"])}
      end
      #{lines(6) { "try { #{pick(%w[C D])}.new.#{pick(%w[a b g h])}(#{@rng.rand(3)})#{pick(["", " { |x| x * 2 }"])} }" }}
    RUBY
  end

  # --- 計算のある引数とブロックを渡す super ---

  def block_supers
    <<~RUBY
      class A
        def m(n, k = 0)
          #{pick(["yield n, k", "yield(n)", "block_given? ? yield(n, k) : [n, k]"])}
        end
        def self.s(n) = yield(n)
      end
      def twice(x) = yield(x) * 2
      class B < A
        def m(n, k = 1)
          super
        end
        def self.s(n) = super(n + 1)
      end
      class C < B
        def m(n)
          #{pick(["super(n * 2)", "super(twice(n) { |x| x + 1 })", "super(say(n), say(9))", "super(*[n, 3].map { |x| x + 1 })", "super(n, say(1)) { |a, b| [a, b, :own] }", "super(n + 1, &nil)", "super(n.succ) { |a| yield(a) }"])}
        end
      end
      def run(o) = o.m(3) { |x, y| [x, y] }
      try { run(B.new) }
      try { run(C.new) }
      try { B.s(4) { |x| -x } }
      class A
        def m(n, k = 0) = yield(n.to_s, k)
      end
      try { run(C.new) }
      try { C.new.m(1) }
    RUBY
  end

  # --- キーワードと、後から計算するブロック ---

  def block_order
    <<~RUBY
      class T
        def initialize(n) = @n = n
        def to_proc = (puts "to_proc"; n = @n; proc { |x| [n, x] })
      end
      class W
        attr_reader :v
        def initialize(#{pick(["a, k: 0", "a, k:", "a, k: 0, **r"])}, &b) = (@v = [a, k, b && b.call(9)])
      end
      class Q; def f(a, k: 1, &b) = [a, k, b&.call(2)]; end
      class R; def f(a, k = {}, &b) = [a, k, b&.call(2)]; end
      x = 1
      h = {k: 5}
      [W].each do |c|
        #{lines(3) { "try { c.new(#{pick(["x", "say(1)"])}, #{pick(["k: x", "k: say(x)", "k: 3", "**h"])}, &(#{pick(["x += 1; ", "puts \"b\"; ", "c = nil; ", "h[:k] = 0; "])}#{pick(["T.new(1)", "proc { |q| q }", "nil", "->(q) { q }"])})).v }" }}
      end
      [Q.new, R.new].each do |o|
        #{lines(2) { "try { o.f(#{pick(["x", "say(1)"])}, #{pick(["k: x", "k: say(x)", "k: 3"])}, &(#{pick(["x += 1; ", "puts \"b\"; "])}#{pick(["T.new(1)", "proc { |q| q }", "nil"])})) }" }}
      end
      p x
    RUBY
  end

  # --- each のない Enumerable のオブジェクトと、Set の演算 ---

  def bare_enumerables
    ops = ["s | b", "s + b", "s.union(b)", "s & b", "s - b", "s ^ b", "s.merge(b)", "s.merge([4], b)", "s.subtract(b)", "Set.new(b)", "s.disjoint?(b)", "s.intersect?(b)", "s.subset?(b)", "s.superset?(b)", "s == b", "s <=> b", "s === b",
           "b.to_set", "s.replace(b)", "Set[] & b", "Set[] - b", "[1].to_set | b", "s.include?(b)", "b.map { |x| x }", "b.first", "b.to_a", "b.sort", "b.include?(1)", "[3] | b", "s.difference(b)"]
    <<~RUBY
      class Bag
        include Enumerable
      end
      class Kid < Bag
        #{pick(["def each = yield(1)", ""])}
      end
      b = #{pick(["Bag", "Bag", "Kid"])}.new
      s = Set[1, 2]
      #{lines(6) { "try { #{pick(ops)} }" }}
      p s
    RUBY
  end

  # --- モジュールの initialize を呼ぶ super ---

  def module_inits
    args = pick(["a", "a, b = 2", "*r", ""])
    <<~RUBY
      module Init
        def initialize(#{args})
          @a = #{args.start_with?("a") ? "a" : 7}
          #{pick(["", "helper", "super()", "say(1)"])}
        end
        def helper = @h = 5
        def show = [@a, @h, @c]
      end
      class P
        #{pick(["", "def initialize = @c = :p"])}
      end
      class A#{pick(["", "", " < P"])}
        include Init
        def initialize(#{own = pick(["x", "x = 1", "x, y = 3", ""])})
          @c = 1
          #{pick(["super", "super()", "super(1)", "super(1, 2)", "x = super(3) if true", "super(&nil)"])}
        end
      end
      class B
        include Init
      end
      class D < A
        #{pick(["", "def initialize(q) = super(q)", "def initialize = super"])}
      end
      #{lines(5) { "try { #{pick(%w[A B D])}.new#{pick(["", "(1)", "(1, 2)", ("(1, 2, 3)" if own != "")].compact)}.show }" }}
    RUBY
  end

  # --- 式の中で Range#each を変える文と、next ---

  def range_changes
    change = ->(v) { pick(["class Range\n  def each\n    yield #{v}\n    yield #{v + 1}\n  end\nend", "class Range\n  undef each\nend", "class Range\n  def each\n    puts \"e\"\n    yield #{v}\n  end\nend"]) }
    <<~RUBY
      class Range
        def each
          yield 9
          yield 8
        end
      end
      e = (1..3).#{pick(%w[map partition select])}
      #{lines(4) do
        pick(["p e.next", "p e.peek", "try { (1..3).count(begin\n  #{change.call(4)}\n  9\nend) }", "if true\n  #{change.call(5)}\nend", change.call(6), "try { (1..3).to_a }", "try { (1..2).map { |x| x + 1 } }",
              "v = (#{change.call(2)})\np v", "[1].each do\n  #{change.call(3)}\nend"])
      end}
    RUBY
  end

  # --- クラスの本体の先頭で入れる定数を、上のクラスの self::K から読む ---

  def constants_at_birth
    <<~RUBY
      class W
        KIND = "base"
        #{pick(["", "", "def self.inherited(k) = (super; puts k::KIND)"])}
        def self.label = "\#{name}/\#{self::KIND}"
        #{chance(0.3) ? "def kind = self.class::KIND" : "def kind = KIND"}
      end
      class V < W
        #{pick(["KIND = \"v\"", "def x = 1\n  KIND = \"v\"", "puts label\n  KIND = \"v\"", "KIND = label + \"!\"", "x = 1\n  KIND = \"v\"", ""])}
      end
      #{pick(["", "", "puts V.label"])}
      class U < V
        #{pick(["KIND = \"u\"", "def kind = \"own\""])}
      end
      class V
        #{pick(["def y = 2", "KIND2 = 3"])}
      end
      #{lines(4) { pick(["[W, V, U].each { |k| puts k.label }", "puts V.label", "p U.new.kind", "p [V, W].map { |k| k.new.kind }", "p V.new.kind"]) }}
    RUBY
  end

  # --- values_at に渡す、使われないブロック ---

  def ignored_blocks
    <<~RUBY
      d = Hash.new { |#{pick(["_", "h"])}, k| #{pick(["k.to_s * 2", "puts \"key \#{k}\"; 9"])} }
      d[1] = "one"
      x = 3
      #{lines(4) { "try { #{pick(["d", "d", "[4, 5, 6]"])}.values_at(#{[pick(["1", "1, 2", "say(1), say(0)", nil]), pick(["&nil", "&:x", "&(puts \"b\"; nil)", "&proc { 1 }", "&->(z) { z }", "&(puts \"b\"; 3)", "&x"])].compact.join(", ")}) }" }}
      p d
    RUBY
  end

  # --- ほかのスレッドの Fiber ---

  def fibers_across
    act = -> { pick(["f.resume", "f.transfer", "f.alive?", "f.resume(3)"]) }
    <<~RUBY
      f = Fiber.new { |x| #{pick(["y = Fiber.yield(1); [x, y]", "2", "Thread.new { begin; f.resume; rescue FiberError => e; e.message; end }.value", "Fiber.yield 1; Fiber.yield 2; 3"])} }
      #{lines(5) { pick(["try { #{act.call} }", "Thread.new { try { #{act.call} } }.join", "p f.alive?", "Thread.new { Thread.new { try { #{act.call} } }.join }.join"]) }}
      r = Fiber.current
      #{pick(["", "Thread.new { try { r.resume } }.join", "Thread.new { try { r.transfer } }.join"])}
      g = Thread.new { k = Fiber.new { Fiber.yield 5; 6 }; #{pick(["", "k.resume; "])}k }.value
      try { g.resume }
      p g.alive?
    RUBY
  end

  # --- Fiber の中で変える、繰り返しのブロックの引数と、`$!`・caller という名前 ---

  def fiber_variables
    <<~RUBY
      caller = 3
      f = Fiber.new do
        2.times { |i| #{pick(["g = Fiber.new { i += 5; Fiber.yield i; i * 2 }; Fiber.yield g.resume; Fiber.yield g.resume", "l = -> { i += 1 }; Fiber.yield [l.call, l.call]", "Fiber.yield i; i += 1; Fiber.yield i",
                                "gs = 2.times.map { proc { i += 5 } }; Fiber.yield gs.map(&:call)"])} }
        :done
      end
      #{lines(3 + @rng.rand(3)) { "try { f.resume }" }}
      #{pick(["try { (raise \"x\" rescue $!.message) }", "p caller", "caller += 1\np caller"])}
      begin
        raise "q"
      rescue
        h = Fiber.new { Fiber.yield 1; #{pick(["(raise \"in\" rescue 5)", "7", "7", "$!.inspect"])} }
        p h.resume, h.resume, $!.message
      end
    RUBY
  end

  # --- いくつかのスレッドが入れて、main が数を決めて取り出す Queue ---

  def poured_queues
    n = 2 + @rng.rand(3)
    m = pick([n, n, n, n - 1])
    <<~RUBY
      q = #{pick(["Queue.new", "Thread::Queue.new"])}
      ts = #{n}.times.map { |i| Thread.new { q #{pick(["<< i", "<< i * 2", "<< \"x\#{i}\""])} } }
      #{pick(["", "ts.each(&:join)"])}
      #{pick(["p #{m}.times.map { q.pop }.#{pick(%w[sort sum min max size length])}", "p #{m}.times.map { q.pop }", "s = 0\n#{m}.times { s += q.pop }\np s", "s = 0\n#{m}.times { s += q.pop.size }\np s"])}
      ts.each(&:join)
      p q.size
    RUBY
  end

  # --- いくつかのスレッドが `@x ||= v` をするオブジェクト ---

  def first_writes
    <<~RUBY
      class C
        def initialize = #{pick(["@s = [1]", "nil", "@s = false"])}
        def s = @s ||= #{pick(["[1]", "\"a\"", "2"])}
        def reset = @s = nil
      end
      c = C.new
      #{pick(["c.s", "", "c.s\nc.reset"])}
      a = 3.times.map { Thread.new { c.s } }.map(&:value)
      p a
      p c.s
    RUBY
  end

  # --- Object に足したメソッドと、ファイルのオブジェクト ---

  def object_files
    <<~RUBY
      require "tmpdir"
      class Object
        #{some(["def me = self", "def tag = \"t\#{1 + 1}\"", "def pair(n) = [n, n * 2]", "def size2 = 4", "def path = \"own\"", "def flush = :own", "def then2 = yield(self)"], 6).join("\n  ")}
      end
      Dir.mktmpdir do |d|
        n = File.join(d, "a.txt")
        File.write(n, "ab\\ncd\\n")
        File.open(n#{pick(["", ", \"r+\""])}) do |f|
          #{lines(5) { "try { f.#{pick(["me.class", "tag", "pair(3)", "size2", "me.gets", "read", "then2 { |x| x.gets }", "path.end_with?(\"a.txt\")", "me.eof?", "flush.class"])} }" }}
        end
        try { [5.tag, n.me.end_with?("txt"), nil.size2] }
      end
    RUBY
  end

  # --- 一時ファイルの名前が入るかもしれない値の表示 ---

  def shown_paths
    <<~RUBY
      require "tmpdir"
      Dir.mktmpdir do |d|
        Dir.mkdir(File.join(d, "sub"))
        File.write(File.join(d, "sub", "b.rb"), "x")
        File.write(File.join(d, "a.rb"), "yy")
        n = File.join(d, "a.rb")
        #{lines(5) { pick(["p Dir.glob(\"*.rb\", base: d).sort", "p Dir.glob(\"**/*.rb\", base: d).sort", "p Dir.children(d).sort", "p n.end_with?(\"a.rb\")", "p n.end_with?(\"b.rb\", \".rb\")", "p File.basename(n)", "puts File.basename(n)", "p File.size(n)", ("p n.end_with?(\"9.rb\")" if chance(0.3)), ("p n == d" if chance(0.2)), ("p n" if chance(0.1))].compact) }}
      end
    RUBY
  end
end

opts = SemanticsCompare.options(ARGV, seed: 1, count: 400)
SemanticsCompare.run("block-stop-check", opts, least: 6) { |rng| BlockStopCase.new(rng).source }
