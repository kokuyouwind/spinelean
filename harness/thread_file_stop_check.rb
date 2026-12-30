# frozen_string_literal: true

# ファイル・スレッド・Fiber・ソケット・IO::Buffer・システムコールの例外と、to_enum の書き換えが、読むのをやめる条件をさらに狭めた所の、
# 条件の境目の両側を作るランダムな差分テスト（docs/decisions/2026-12-30-file-thread-block-stops.md）。
#
#   $CRUBY harness/thread_file_stop_check.rb [--seed N] [--count N] [--jobs N]

require_relative "semantics_compare"

class ThreadFileStopCase
  HEAD = <<~RUBY
    def try
      p yield
    rescue NameError, TypeError, ArgumentError, IndexError, RuntimeError, StopIteration, IOError => e
      puts "\#{e.class}: \#{e.message}"
    end
  RUBY

  KINDS = %i[awaited_files thread_methods fiber_methods caught_yields core_enumerators own_enumerators own_opens handed_dirs block_paths
             error_values error_reads buffer_methods socket_names own_monitors public_blocks].freeze

  def initialize(rng) = @rng = rng

  def source = HEAD + send(pick(KINDS))

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def lines(n, &) = Array.new(n, &).join("\n")
  def some(xs, least = 1) = xs.sample(least + @rng.rand(xs.size - least + 1), random: @rng)

  # --- すぐに待つスレッドの中のファイル。待たないものや、2つ並べて待つものは、読まない ---

  def awaited_files
    awaited = ["p Thread.new { f.gets }.value", "Thread.new { p f.gets }.join", "t = Thread.new { f.read(2) }\np t.value", "Thread.new { File.write(\"b.txt\", \"zz\") }.join\np File.read(\"b.txt\")",
               "p f.gets", "p f.eof?", "Thread.new { p f.pos; f.rewind }.join", "x = Thread.new(f) { |g| g.gets.to_s.chomp }.value\np x",
               "p Thread.new { File.exist?(\"b.txt\") }.value", "p 5.instance_eval { self + 1 }"]
    apart = ["a = Thread.new { f.gets }\nb = Thread.new { f.gets }\np [a.value, b.value].size", "u = Thread.new { f.gets }\np 1\nu.join"]
    <<~RUBY
      require "tmpdir"
      Dir.mktmpdir do |d|
        Dir.chdir(d) do
          File.write("a.txt", "a\\nbb\\nc\\n")
          f = File.open("a.txt")
          #{lines(4) { @rng.rand < 0.06 ? pick(apart) : pick(awaited) }}
          f.close
          try { Thread.new { #{pick(["f.gets", "f.closed?", "1"])} }.value.class }
        end
      end
    RUBY
  end

  # --- Thread と Fiber に足したメソッド ---

  def thread_methods
    <<~RUBY
      class Thread
        def lab(x) = "\#{x} \#{value}"
        #{some(["def each_v; yield value; end", "def twice = [value, value]", ("private def hid = 1" if @rng.rand < 0.1), "def me = self", "def name2 = \"n\"", ("def value = 9" if @rng.rand < 0.05)].compact).join("\n  ")}
      end
      t = Thread.new { #{pick(["3", "\"s\"", "nil", "raise \"boom\" if t.nil? && [].empty? && false; 4"])} }
      #{lines(4) { "try { #{pick(["t.lab(1)", "t.lab(2).size", "t.twice", "t.hid", "t.me.equal?(t)", "t.name2", "t.each_v { |x| [x] }", "[1, 2].map { |i| Thread.new { i * 2 } }.map { |u| u.lab(0) }", ("Thread.new { 7 }.me.value" if @rng.rand < 0.1), "t.respond_to?(:lab)"].compact)} }" }}
    RUBY
  end

  def fiber_methods
    <<~RUBY
      class Fiber
        #{some(["def twice = [resume, resume]", "def lab = alive? ? \"live\" : \"dead\"", "def me = self", "private def hid = 1", "def drain; xs = []; xs << resume while alive?; xs; end"]).join("\n  ")}
      end
      #{pick(["", "module Tag\n  def tag(x) = [x, alive?]\nend\nFiber.include(Tag)"])}
      f = Fiber.new { |a| b = Fiber.yield(a); Fiber.yield([b]); :end }
      #{lines(4) { "try { #{pick(["f.twice", "f.lab", "f.me.equal?(f)", "f.hid", "f.alive?", "f.tag(2)", "Fiber.new { Fiber.yield 1; 2 }.drain", "f.alive? && f.resume(5)"])} }" }}
    RUBY
  end

  # --- だれも投げない catch の中の Fiber.yield ---

  def caught_yields
    body = -> { pick(["Fiber.yield(i)", "a = Fiber.yield(i); next :two if a == 2; a", "Fiber.yield(i); break :b", "Fiber.yield(:x); Fiber.yield(:y)", "next 3", "[Fiber.yield(i)]", ("throw :t, 5" if @rng.rand < 0.2)].compact) }
    <<~RUBY
      f = Fiber.new do |i|
        xs = []
        #{lines(2) { pick(["xs << catch(:t) { #{body.()} }", "2.times { |i| xs << catch(:t) { #{body.()} } }", "catch(:t) { #{body.()} }", "v = catch(:t) { |tag| #{body.()} }\nxs << v"]) }}
        xs
      end
      8.times { |n| break unless f.alive?; p f.resume(n) }
      p f.alive?
    RUBY
  end

  # --- 開き直した組み込みのクラスの中の to_enum ---

  def core_enumerators
    name = pick(%w[to_enum enum_for self.to_enum])
    c, defs, uses = pick([
      ["Integer", ["def a = #{name}(:times)", "def b(n) = #{name}(:upto, n)", "def c; return #{name}(:c) unless block_given?; yield self; yield self + 1; end"],
       ["3.a.to_a", "0.a.next", "2.b(4).map { |x| x * 2 }", "2.b(\"x\").to_a", "3.c.to_a", "3.a.with_index.to_a", "3.a.class", "3.c { |x| x }", "3.a.size"]],
      ["Array", ["def a = #{name}(:each_slice, 2)", "def b(n) = #{name}(:each_with_index).to_a.take(n)", "def c = #{name}(#{pick(["", ":each", ":map"])})"],
       ["[1, 2, 3].a.to_a", "[].a.to_a", "[4, 5].b(1)", "[1, 2].c.next", "[1, 2].c.with_index { |x, i| x * i }", "[].c.next", "[[1, 2]].c.map { |x, y| y }"]],
      ["String", ["def a = #{name}(:each_char)", "def b(n) = #{name}(:each_byte).first(n)", "def c = #{name}(:each_line)"],
       ["\"abc\".a.to_a", "\"\".a.next", "\"abc\".b(2)", "\"a\\nb\".c.to_a", "\"あい\".a.next"]],
    ])
    <<~RUBY
      class #{c}
        #{defs.join("\n  ")}
      end
      #{lines(4) { "try { #{pick(uses)} }" }}
    RUBY
  end

  # --- 外から進める Enumerator と、書き換えられる値を回すほかの Enumerator が一緒にあるファイル ---

  def own_enumerators
    <<~RUBY
      class W
        def initialize(a) = @a = a
        def walk
          return #{pick(%w[to_enum enum_for])}(:walk) unless block_given?
          #{pick(["@a.each { |x| yield x }", "i = 0\nwhile i < @a.size\n  yield @a[i]\n  i += 1\nend", "puts \"w\"\n@a.each { |x| yield x }", "def helper = 5\n@a.each { |x| yield x }", ("yield @a.shift until @a.empty?" if @rng.rand < 0.1)].compact)}
          #{pick(["self", "@a.size", "nil"])}
        end
        def step
          return #{pick(%w[to_enum enum_for])}(:step) unless block_given?
          #{pick(["yield 1\nyield 2", "[4, 5].each { |x| yield x }", "2.times { |i| yield i }", "walk { |x| yield x }", "@a.each { |x| yield x }"])}
        end
        #{@rng.rand < 0.2 ? pick(["def push(x) = (@a << x; self)", "def push(x) = (@a += [x]; self)"]) : "def push(x) = self"}
      end
      w = W.new([1, 2])
      e = #{pick(["w.step", "w.step", "w.step", "W.new([3]).step", "w.walk"])}
      #{pick(["e = w.step", "", "", ""])}
      #{lines(5) { "try { #{pick(["e.next", "e.next", "w.walk.to_a", "w.push(3).walk.map { |x| [x] }", "w.walk { |x| x }.class", "w.walk.with_index.to_a", "w.step.next", "w.step.to_a", "w.step.peek", ("[1].each.next" if @rng.rand < 0.1)].compact)} }" }}
    RUBY
  end

  # --- open という名前のメソッドを持つクラス ---

  def own_opens
    <<~RUBY
      require "tmpdir"
      class Door
        #{some(["def self.open(x) = \"o\#{x}\"", "def open(x) = \"i\#{x}\"", ("def shut = open(4)" if @rng.rand < 0.1), "def self.new2 = new.open(3)"].compact, 2).join("\n  ")}
      end
      Dir.mktmpdir do |d|
        n = File.join(d, "a")
        File.write(n, "abc")
        #{lines(4) { "try { #{pick(["Door.open(1)", "Door.new.open(2)", "Door.new.shut", "Door.new2", "File.open(n) { |f| f.read }", "[Door, Door.new].map { |o| o.open(\"q\") }", "File.open(n, \"a\") { |f| f << 1; 5 }", "File.size(n)"])} }" }}
      end
    RUBY
  end

  # --- Dir.chdir に渡したブロック ---

  def handed_dirs
    <<~RUBY
      require "tmpdir"
      root = File.join(Dir.tmpdir, "sr_dirs_\#{Process.pid}")
      Dir.mkdir(root)
      def a(dir, &block) = Dir.chdir(dir, &block)
      def b(dir, &block) = Dir.chdir(dir) { |p| block.call(p) }
      def c(dir, &block) = a(dir, &block)
      def d(dir) = a(dir) { |x| yield x }
      #{lines(3) { "try { #{pick(%w[a b c d])}(root) { |q| #{pick(["q == root", "File.basename(q) == File.basename(root)", "File.write(\"x\", \"1\"); Dir.children(\".\")", "q.size > 3", "[1, 2]", "raise \"in\"", ("q" if @rng.rand < 0.1), "nil"].compact)} } }" }}
      Dir.children(root).each { |f| File.delete(File.join(root, f)) }
      Dir.rmdir(root)
      p Dir.exist?(root)
    RUBY
  end

  # --- 一時フォルダの名前やプロセス番号を返すブロック ---

  def block_paths
    v = pick(["File.join(Dir.tmpdir, \"a\")", "\"a\#{Process.pid}\"", "\"abc\"", "File.join(\"x\", \"a\")"])
    <<~RUBY
      require "tmpdir"
      def f = (x = yield; #{shown = pick(["x == \"abc\"", "x.class", "File.basename(x)", "x.end_with?(\"a\")", "p x", "puts x", "puts \"<\#{x}>\"", "x.size"])})
      def g(&b) = (x = b.call; #{shown})
      #{pick(["alias aka f", "def aka(&b) = send(:g, &b)", "def aka(&b) = keep(b)\ndef keep(q) = (x = q[]; #{shown})", "def aka(&b) = [1].each { x = b.(); #{shown} }", "define_singleton_method(:aka) { |&b| x = b.call; #{shown} }", "def aka(&b) = f(&b)"])}
      pr = proc { #{v} }
      #{lines(2) { "try { #{pick(["f { #{v} }", "g { #{v} }", "f(&pr)", "pr.call.class", "g(&pr)", "aka { #{v} }", "aka(&pr)"])} }" }}
    RUBY
  end

  # --- システムコールの例外を値として渡す ---

  def error_values
    names = %w[ENOENT EPIPE EACCES EEXIST]
    a, b = names.sample(2, random: @rng)
    <<~RUBY
      def make(k, *a) = k.new(*a)
      def show
        yield
        puts "none"
      rescue SystemCallError => e
        p e.class, e.message#{pick(["", ", e.errno"])}
      end
      k = #{pick(["Errno::#{a}", "[Errno::#{a}, Errno::#{b}].last", "{ x: Errno::#{a} }[:x]", "[Errno::#{a}, ArgumentError].first"])}
      #{lines(4) { pick(["show { raise k }", "show { raise k, \"m\" }", "show { raise k.new(\"z\") }", "show { raise k.new }", "show { raise make(k) }", "show { raise make(k, \"w\") }", "show { raise k, nil }",
                         "show { raise Errno::#{b}, \"q\" }", "show { File.read(\"/sr/none\") }", "p k == Errno::#{b}, k.name, k", "begin\n  raise k, \"r\"\nrescue Errno::#{b}, IOError => e\n  p [1, e]\nrescue => e\n  p [2, e]\nend",
                         "p k.ancestors.include?(SystemCallError)", "p k < StandardError", "p k.new(\"m\").is_a?(Errno::#{b})"]) }}
    RUBY
  end

  def error_reads
    <<~RUBY
      N = 3
      #{lines(5) { pick(["p Errno::ENOENT::Errno", "p Errno::EPIPE.to_s, Errno::EPIPE.name", "p Errno::ENOENT.inspect", "try { Process.clock_gettime(Process::CLOCK_MONOTONIC).class }", "try { Process.clock_gettime(Process::CLOCK_REALTIME, :millisecond).positive? }",
                         "try { [Process::CLOCK_MONOTONIC].size }", "try { Process.clock_getres(Process::CLOCK_MONOTONIC) > 0 }", "begin; File.open(\"/sr/none\"); rescue Errno::ENOENT => e; p e.class::Errno; end",
                         "begin; raise Errno::EACCES, #{pick(%w["f" nil 3 true])}; rescue => e; p e.message; end", "p N"]) }}
    RUBY
  end

  # --- IO::Buffer と BasicSocket に足したメソッド ---

  def buffer_methods
    <<~RUBY
      class IO::Buffer
        #{some(["def twice = size * 2", "protected def hid = 3", "def ask(o) = o.hid", "private def low = 5", "def low2 = low", "def none? = empty?", ("def size = 99" if @rng.rand < 0.3), ("private def size = 99" if @rng.rand < 0.1)].compact, 2).join("\n  ")}
      end
      b = IO::Buffer.new(#{pick([4, 8, 1])})
      #{lines(5) { "try { #{pick(["b.twice", "b.hid", "b.ask(b)", "b.low", "b.low2", "b.none?", "b.size", "b.empty?", "b.respond_to?(:hid)", "IO::Buffer.method_defined?(:hid)", "IO::Buffer.private_method_defined?(:low)", "b <=> IO::Buffer.new(4)", "b.get_value(:U8, 0)", "b.set_value(:U8, 0, 7); b.get_value(:U8, 0)", "b.resize(16); b.size"])} }" }}
    RUBY
  end

  def socket_names
    <<~RUBY
      require "socket"
      #{pick(["class BasicSocket\n  def a1(x) = x + 1\n  private def a2 = 5\n  def a3 = a2\nend", ""])}
      module Cable
        class #{pick(%w[Socket TCPServer Wire])}
          def x = 1
          def self.open(y) = [y]
        end
        def self.m = #{pick(["name", "self", "1", "[2]", ("Socket.new.x" if @rng.rand < 0.2)].compact)}
      end
      s = TCPServer.new("127.0.0.1", 0)
      #{lines(4) { "try { #{pick(["s.a1(2)", "s.a2", "s.a3", "s.respond_to?(:a1)", "Cable.m", "Cable::Socket.new.x", "Cable::Socket.open(2)", "Cable::Socket", "s.closed?", "Cable::Wire.new.x", "s.class"])} }" }}
      s.close
      p s.closed?
    RUBY
  end

  # --- `class Thread::Monitor` のような、組み込みとは別の定数 ---

  def own_monitors
    <<~RUBY
      #{pick(["require \"monitor\"", ""])}
      class Thread::Monitor
        def initialize(x = 1) = @x = x
        def enter = "enter\#{@x}"
        def synchronize = [yield]
      end
      #{lines(3) { "try { #{pick(["Thread::Monitor.new(2).enter", "Thread::Monitor.new.synchronize { 3 }", "Thread::Monitor", "Mutex.new.synchronize { 4 }", "Monitor.new.synchronize { 5 }", "Thread::Mutex.new.locked?", "Monitor == Thread::Monitor"])} }" }}
    RUBY
  end

  # --- ブロックを書いた public_send ---

  def public_blocks
    <<~RUBY
      class C
        def pub(x = 1) = block_given? ? yield(x) : x
        private def low(x = 2) = block_given? ? yield(x) : x
        protected def mid = yield
      end
      #{lines(4) { "try { C.new.public_send(#{pick([":pub", ":low", ":mid", ":pub, 3", ":low, 4", "\"pub\"", ("[:pub, :low].#{pick(%w[first last])}" if @rng.rand < 0.05)].compact)}) { |v| #{pick(["[v]", "v", "7"])} } }" }}
      try { [3, 1].public_send(#{pick(%w[:map :sort_by :each])}) { |x| -x } }
    RUBY
  end
end

opts = SemanticsCompare.options(ARGV, seed: 1, count: 400)
SemanticsCompare.run("thread-file-stop-check", opts, least: 6) { |rng| ThreadFileStopCase.new(rng).source }
