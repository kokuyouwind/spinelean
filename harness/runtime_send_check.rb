# frozen_string_literal: true

# 名前が実行時に決まる `o.send(m, …)`・`__send__`・`public_send` と、値としての `Symbol#to_proc` のランダムな差分テスト
# （docs/decisions/2026-12-24-runtime-send.md）。
#
#   $CRUBY harness/runtime_send_check.rb [--seed N] [--count N] [--spinel]
#
# 受け手（組み込みの値、クラスとその子、トップレベルの関数）、名前の作り方（リテラルの表・式展開・`+`）、引数とブロックの渡し方を
# 組み合わせたプログラムを作り、CRuby と意味論（CRuby モード）の出力を比べる。--spinel で、Spinel と意味論（Spinel モード）も比べる。
# 5本に2本は、中身のわからない Proc を、名前も実行時に決まる呼び出しに渡す形（ForwardProgram）、5本に1本は、渡したブロックが
# その先でさらに渡る形（HandedProgram。どちらも docs/decisions/2026-12-27-runtime-calls.md）。

require "etc"
require_relative "runners"

seed = 1
count = 300
spinel = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--spinel" then spinel = true
  else abort "usage: harness/runtime_send_check.rb [--seed N] [--count N] [--spinel]"
  end
end

class RuntimeSendProgram
  HEAD = <<~RUBY
    class A
      attr_accessor :v
      attr_reader :log
      def initialize(v)
        @v = v
        @log = []
      end
      def add(x, y = 1) = @v + x + y
      def on_a(x) = [:a, x]
      def on_b(*xs) = [:b, xs]
      def each_v = yield(@v)
      def held(x = 0, &b) = b ? b.call(x) : :none
      def size = -1
      def level=(x)
        @log << x
        @v = x
        :set
      end
      def ==(other) = other == @v
      def run(m, *a) = send(m, *a)
      def pub(m, *a) = public_send(m, *a)
      private
      def secret(x = 0) = x + 100
    end
    class B < A
      def add(x, y = 2) = super(x, y) * 10
      def on_c = :c
    end
    def twice(x) = x * 2
    def note(x)
      print "<", x, ">"
      x
    end
  RUBY
  # 名前 => 渡す引数。受け手が持たない名前も混ぜる
  CALLS = {
    "A" => { "add" => ["note(1)", "note(1), note(2)", ""], "v" => [""], "v=" => ["note(7)"], "level=" => ["note(8)"], "==" => ["3", "note(4)"], "on_a" => ["1", ""], "on_b" => ["", "1", "note(1), 2"], "size" => [""], "secret" => ["", "1"], "twice" => ["3"],
             "each_v" => [""], "held" => ["", "4"], "upcase" => [""], "puts" => ["1", "\"z\", 2"], "is_a?" => ["A"], "nil?" => [""], "class" => [""] },
    "[]" => { "size" => ["", "1"], "map" => [""], "first" => ["", "2"], "push" => ["note(9)"], "sort" => [""], "include?" => ["2"], "select" => [""], "at" => ["0"], "sum" => [""], "upcase" => [""], "fetch" => ["0", "9"],
              "twice" => ["1"], "join" => ["\"-\""], "reverse" => [""], "nil?" => [""] },
    "{}" => { "size" => [""], "fetch" => [":a", ":z"], "key?" => [":a"], "map" => [""], "keys" => [""], "select" => [""], "to_a" => [""] },
    "s" => { "size" => [""], "upcase" => ["", "1"], "include?" => ["\"b\""], "center" => ["6", "6, \"*\""], "sub" => ["\"a\", \"q\""], "map" => [""], "nil?" => [""], "to_sym" => [""] },
    "1" => { "+" => ["2", "note(1)", "1, 2"], "==" => ["5"], "<" => ["note(3)"], "abs" => [""], "succ" => [""], "pow" => ["2"], "times" => [""], "twice" => ["4"], "upcase" => [""], "clamp" => ["2, 5"], "zero?" => [""] },
  }.freeze
  OBJECTS = { "A" => ["A.new(3)", "B.new(4)"], "[]" => ["[3, 1, 2]", "[]"], "{}" => ["{ a: 1, b: 2 }", "{}"], "s" => ["\"abc\"", "\"\""], "1" => ["5", "-2", "0"] }.freeze
  BLOCKS = [" { |x| p x }", " { |x| x }", " { |x| break 8 if x == 1; x.to_s }", " { |x| [x, o] }"].freeze
  YIELDS = %w[map select each_v held times fetch].freeze
  SENDS = %w[send __send__ public_send].freeze
  ERRORS = "ArgumentError, TypeError, NoMethodError, KeyError, IndexError, FrozenError, LocalJumpError"

  def initialize(rng) = @rng = rng

  def source = "#{@rng.rand < 0.3 ? HEAD : HEAD.sub("  private\n", "")}#{body}"

  private

  def body
    kind = pick(CALLS.keys)
    names = Array.new(2) { pick(CALLS[kind].keys) }
    args = pick(CALLS[kind][names[0]])
    s = pick(SENDS)
    blk = YIELDS.include?(names[0]) && @rng.rand < 0.7 ? pick([*BLOCKS, :pass, :pass]) : nil
    # `[3, 1].sum { |x| break 8 if x == 1; x.to_s }` は、CRuby では 1 つ目で TypeError、意味論では 8 になる（send と関係のない意味論の誤り）
    blk = nil if names.include?("sum") && blk.is_a?(String) && blk.include?("break")
    # 出力するブロックを渡した sort は、比べる順が CRuby と違うので、意味論は並べ終えてから対象外で止める（先に出した行は CRuby と違う）
    blk = nil if names.include?("sort") && blk == BLOCKS[0]
    listed = [args, *("&k" if blk == :pass)].reject(&:empty?)
    made = names.map { |n| name(n) }.join(", ")
    call = case @rng.rand(8)
           when 0 then "v.#{s}(m, *[#{args}]#{", &k" if blk == :pass})#{blk if blk.is_a?(String)}"
           when 1 then "v.#{s}(*[m, #{args}]#{", &k" if blk == :pass})#{blk if blk.is_a?(String)}"
           when 2 then kind == "A" ? "v.#{pick(%w[run pub])}(#{["m", *(args unless args.empty?)].join(", ")})" : "m.to_sym.to_proc.call(#{["v", *(args unless args.empty?)].join(", ")})"
           when 3 then "m.to_sym.to_proc.call(#{["v", *(args unless args.empty?)].join(", ")})"
           else "v.#{s}(#{["m", *listed].join(", ")})#{blk if blk.is_a?(String)}"
           end
    <<~RUBY
      def run_case(v, m, k, o)
        r = #{call}
        p(r.is_a?(Enumerator) ? :enum : r.is_a?(A) ? r.class : r)
        p v.v if v.is_a?(A)
      rescue #{ERRORS} => e
        p e.class
      end
      [#{made}].each { |m| [#{OBJECTS[kind].join(", ")}].each { |v| run_case(v, m, #{pick(["nil", "proc { |x| [x] }", "lambda { |x| x }", ":to_s"])}, 1) } }
    RUBY
  end

  # 名前 n になる式
  def name(n)
    a, b = n[0, 3], n[3..].to_s
    return ":#{n}" if @rng.rand < 0.5 || b.empty?

    pick(["#{n.dump}", "#{a.dump} + #{b.dump}", "\"\#{#{a.dump}}#{b}\""])
  end

  def pick(xs) = xs[@rng.rand(xs.size)]
end

# 受け手・名前・引数・渡す Proc・渡し方がどれも実行時に決まる呼び出しと、`Symbol#to_proc` の Proc、`@x` を名前で読み書きする形。
class ForwardProgram
  HEAD = <<~RUBY
    class Box
      attr_reader :a
      def initialize(a) = @a = a
      def each
        yield @a
        yield 2
        self
      end
      def two(x = 0) = yield(x, [x, @a])
      def held(x = 0, &b) = b ? b.call(x) : :none
      def none(x) = x
      private
      def hid(x = 0) = x + 1
    end
    def pass_on(o, m, *a, &b) = o.__send__(m, *a, &b)
    def pub_on(o, m, *a, &b) = o.public_send(m, *a, &b)
    def kept(o, m, a, b) = o.send(m, *a, &b)
  RUBY
  RECEIVERS = ["[3, 1, 2]", "[[1, 2], [3, 4]]", "[]", "{ a: 1, b: 2 }", "(1..4)", "4", "2.5", "\"ab c\"", ":abc", "nil", "true", "Box.new(5)", "Box.new([6, 7])"].freeze
  NAMES = %w[map select reject each each_with_index each_slice each_cons inject find find_index any? all? count sum min_by sort_by group_by
             partition flat_map each_with_object zip take_while drop_while filter_map to_h fetch dig delete key? transform_values each_pair
             times upto downto step + - * < == <=> size length first last upcase center sub gsub index to_s to_sym nil? is_a? frozen? hash_of
             two held none hid a push pop unshift insert delete_if map! then itself tally uniq sort minmax reverse rotate combination].freeze
  ARGS = ["[]", "[]", "[1]", "[2, 3]", "[\"b\"]", "[:a]", "[nil]", "[[1, 2]]", "[0, 1, 2]"].freeze
  PROCS = ["nil", "proc { |x| [x] }", "proc { |x, y| [y, x] }", "lambda { |x| x }", "lambda { |x, y| [x, y] }", ":to_s", ":succ", ":first", ":nope",
           "proc { |x| x.to_s > \"2\" }", "3"].freeze
  CALLERS = %w[pass_on pub_on kept].freeze
  SYMBOLS = %w[to_s succ + upcase first nope hid held size fetch].freeze

  def initialize(rng) = @rng = rng

  # Enumerable を足した版と、private のない版も混ぜる（読める形が変わる）
  def head
    h = @rng.rand < 0.2 ? HEAD.sub("  attr_reader", "  include Enumerable\n  attr_reader") : HEAD
    @rng.rand < 0.3 ? h : h.sub("  private\n", "")
  end

  # Symbol#to_proc を値にする形は、`*a` を受け取る関数と一緒だと読めないので、分ける
  def source
    symbols = @rng.rand < 0.15
    "#{symbols ? head.lines.reject { _1.start_with?("def ") }.join : head}#{Array.new(5) { |i| guarded(i, symbols ? symbol : @rng.rand < 0.8 ? forward : ivar) }.join}"
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]

  def guarded(i, body)
    <<~RUBY
      begin
        o#{i} = #{pick(RECEIVERS)}
        r#{i} = #{body.gsub("@o", "o#{i}")}
        p(r#{i}.is_a?(Enumerator) || r#{i}.is_a?(Box) ? :skip : r#{i})
        p(o#{i}.is_a?(Box) ? o#{i}.a : o#{i})
      rescue StandardError => e
        p e.class
      end
    RUBY
  end

  def forward
    m = pick(NAMES)
    name = @rng.rand < 0.5 ? ":\"#{m}\"" : "#{m[0, 1].dump} + #{m[1..].dump}"
    args = pick(ARGS)
    by = pick(CALLERS)
    by == "kept" ? "kept(@o, #{name}, #{args}, #{pick(PROCS)})" : "#{by}(@o, #{name}, *#{args}, &#{pick(PROCS)})"
  end

  def symbol
    f = ":#{pick(SYMBOLS)}.to_proc"
    case @rng.rand(4)
    when 0 then "[#{f}].map { |g| g.call(#{["@o", *pick(["", "1", "2, 3"]).split(", ")].join(", ")}) }"
    when 1 then "[#{f}].map { |g| [g.arity, g.lambda?, g.parameters, g == #{f}] }"
    when 2 then "[#{f}].map { |g| [1, 2].map(&g) }"
    else "[#{f}].map { |g| g.call }"
    end
  end

  def ivar
    n = pick(["\"@\" + \"a\"", "\"@\" + \"b\"", ":@a", "\"a\" + \"\""])
    case @rng.rand(3)
    when 0 then "pass_on(@o, \"instance_variable_\" + \"get\", #{n})"
    when 1 then "[pass_on(@o, \"instance_variable_\" + \"set\", #{n}, #{pick(%w[1 nil :z])}), pass_on(@o, \"instance_\" + \"variables\")]"
    else "pub_on(@o, \"instance_variable_\" + \"defined?\", #{n})"
    end
  end
end

# ブロックを渡した先で、ブロックがさらに別の呼び出しへ渡る形。小さなプログラムに分け、1 つの形ごとに読めるかが決まるようにする。
class HandedProgram
  PROCS = ["proc { |x| [x] }", "proc { |x, y| [x, y] }", "proc { |*r| r }", "lambda { |x| x }", "lambda { |x, y| [x, y] }", ":to_s", ":message", ":size", ":nope", "nil"].freeze
  XS = ["[3, 1, 2]", "[[1, 2], [3, 4]]", "[]", "[nil, \"a\"]"].freeze

  def initialize(rng) = @rng = rng

  def source = send(pick(%i[symbol_proc own_exec exec_super each_values struct_zip own_names shown_name set_blocks]))

  private

  def pick(xs) = xs[@rng.rand(xs.size)]

  def guarded(*calls) = calls.map { |c| "begin\n  p(#{c})\nrescue StandardError => e\n  puts e.class\nend\n" }.join

  # `:m.to_proc` の Proc に、ブロックも渡して呼ぶ
  def symbol_proc
    m = pick(%w[map select each_slice then held size])
    block = pick([" { |x| [x] }", "", " { |x, y| y }"])
    <<~RUBY + guarded("f.call(#{pick(XS)})#{block}", "f.call(H.new)#{block}", "H.new.public_send([:#{pick(%w[size secret initialize])}, 0][0])", "ask(&NAMED)", "H.new.send(:#{pick(%w[nil? size frozen?])})")
      class H
        def held = block_given? ? yield(1) : :none
        def size = 7
        #{pick(["", "", "private\n  def secret = 8", "private def secret = 8"])}
        #{pick(["", "", "", "define_method(\"se\" + \"nd\") { |*a| a.size }", "attr :send"])}
      end
      NAMED = :#{pick(%w[size secret])}
      def ask = yield(H.new)
      f = [:#{m}, 0][0].to_proc
      #{pick(["", "", "g = lambda { |x| x }\n#{pick([1, 9])}.times { f = f >> g }"])}
    RUBY
  end

  # 自作の instance_exec と、その super
  def own_exec
    name = pick(%w[instance_exec instance_eval])
    args = name == "instance_exec" ? pick(["1", "1, 2", ""]) : ""
    body = pick(["[:own, super]", "super", "[:own, super(*a, &b)]", "b ? b.call(9) : :none", "[:own, @v]", "[__method__, @v]"])
    <<~RUBY + guarded(*%w[A B C].map { |k| "run(#{k}.new#{", #{args}" unless args.empty?}) { |x, y| [x.is_a?(Integer) ? x : 0, y, @v] }" }, "C.new.#{name} { 4 }", *("A.new.instance_exec(k: 7) { |x = 0, k: 5| [x, k, @v] }" if name == "instance_exec" && @rng.rand < 0.3))
      #{pick(["", "", "p(1.#{name} { 2 })", "def early = 1.#{name} { 2 }\np early"])}
      class A
        def initialize = @v = 3
        #{pick(["def #{name}(*a, &b) = #{body}", "def #{name}(*a, &b) = #{body}", *("def #{name}(x = 0, k: 5, **o) = [x, k]" if name == "instance_exec"), ""])}
      end
      class B < A
        #{pick(["def #{name}(*a, &b) = [:below, super]", ""])}
      end
      class C
        def initialize = @v = 5
      end
      def run(o, *a, &b) = o.#{name}(#{"*a, " if name == "instance_exec"}&b)
    RUBY
  end

  # 自作の instance_exec が、渡されたブロックを書いたとおりに super へ渡す形
  def exec_super
    own = ["def instance_exec(x, &b) = super(x, &b)", "def instance_exec(x, &b) = super(#{pick(%w[9 x+1 [x,2]])}, &b)", "def instance_exec(x) = [:own, x]"]
    blocks = [" { |x| [x, @v] }", " { @v }", " { |x, y| [x, y, @v] }"]
    <<~RUBY + guarded("A.new.fw#{pick(blocks)}", "B.new.fw#{pick(blocks)}", "B.new.instance_exec(1)#{pick(blocks)}")
      class A
        def initialize = @v = 3
        #{"private\n  " if @rng.rand < 0.1}#{pick(["", *own])}
        def fw(&b) = self.instance_exec(1, &b)
      end
      class B < A
        #{pick(["", own[0].sub("super(x, &b)", "[:below, super(x, &b)]")])}
      end
    RUBY
  end

  # 値を渡さないことや、組を渡すことがある each を持つ Enumerable のクラス
  def each_values
    yields = pick(["yield", "yield 1\n    yield", "yield [1, 2]", "yield 1"])
    calls = Array.new(3) { "g(E.new, #{pick(PROCS)}) { |o, k| o.#{pick(%w[map select each_with_index.map flat_map sort_by min_by group_by partition count find reject sum filter_map each_entry to_a.map])}(&k) }" }
    <<~RUBY + guarded(*calls)
      class E
        include Enumerable
        def each
          #{yields}
          self
        end
      end
      def g(o, k)
        r = yield(o, k)
        r.is_a?(E) || r.is_a?(Enumerator) ? :skip : r
      end
    RUBY
  end

  def struct_zip
    <<~RUBY + guarded("z(S.new(1, 2), #{pick(PROCS)})", "z(#{pick(XS)}, #{pick(PROCS)})", "a(#{pick(XS)}, #{pick(PROCS)})")
      S = Struct.new(:a, :b)
      def z(o, k) = o.zip([7, 8], &k)
      def a(o, k) = o.#{pick(%w[slice_after slice_before slice_when chunk_while])}(&k).to_a
    RUBY
  end

  # 組み込みのメソッドと同じ名前の自作のメソッドを、Symbol で渡す
  def own_names
    m = pick(%w[size first to_s message succ])
    <<~RUBY + guarded("[N.new, #{pick(["3", "\"ab\"", "[1]"])}].map(&:#{m})", "one(N.new, &:#{m})", "one(#{pick(["3", "\"ab\"", "[1]"])}, &:#{m})", "h(*[N.new], &#{pick(["proc { |x, y = 5| [x.#{m}, y] }", ":#{m}"])})")
      class N
        #{"p :body\n  " if @rng.rand < 0.2}#{"private\n  " if @rng.rand < 0.3}def #{m} = :own
      end
      def one(x) = yield(x)
      def h(*xs, &b) = xs.map(&b)
    RUBY
  end

  def shown_name
    <<~RUBY
      class K
        def self.name = #{pick(["\"Shown\"", "\"a b\""])}
      end
      class L < K; end
      class M
      #{"  def self.to_s = \"No\"" if @rng.rand < 0.3}
      end
      def ask(o, m) = o.public_send(m)
      [K.new, L.new, M.new].each do |o|
        ask(o, #{pick([":zip", "\"up\" + \"case\"", ":inject"])})
      rescue NoMethodError => e
        puts e.message
      end
    RUBY
  end

  def set_blocks
    m = pick(%w[to_set select reject map partition group_by each delete_if any? map!])
    guarded("(k = #{pick(PROCS)}; Set.new(#{pick(XS)}).#{m}(&k).to_a)", "#{pick(XS)}.to_set { |x| #{pick(["[x]", "x.to_s", "1"])} }.to_a",
            "(s = Set.new([1, 2, 3]); s.map! { |x| #{pick(["x * 2", "x % 2", "[x]"])} }; s.to_a)")
  end
end

rng = Random.new(seed)
kinds = [RuntimeSendProgram, ForwardProgram, RuntimeSendProgram, ForwardProgram, HandedProgram]
sources = Array.new(count) { |i| kinds[i % kinds.size].new(rng).source }
build = File.join(ROOT, "build", "runtime_send_check")
FileUtils.mkdir_p(build)
jobs = [Etc.nprocessors, 4].min
pipes = Array.new(jobs) do |j|
  r, w = IO.pipe
  pid = fork do
    r.close
    out = sources.each_with_index.filter_map do |s, i|
      next unless i % jobs == j

      path = File.join(build, "#{seed}_#{i}.rb")
      File.write(path, s)
      begin
        json = JSON.generate(SpinelAst.program(s, path), max_nesting: 0)
      rescue SpinelAst::Unsupported => e
        next [i, :unread, e.message]
      end
      runs = [[run_cruby(path, timeout: 30), run_lean(json, "cruby", timeout: 60)]]
      runs << [run_spinel(path, build, timeout: 60), run_lean(json, "spinel", timeout: 60)] if spinel
      bad = runs.find do |want, got|
        got.exc == "LeanOutOfModel" ? !want.stdout.start_with?(got.stdout) : want.to_h != got.to_h
      end
      next [i, :bad, "期待: #{bad[0].show}\n実際: #{bad[1].show}"] if bad

      [i, runs[0][1].exc == "LeanOutOfModel" ? :cut : :same]
    end
    w.write(Marshal.dump(out))
    w.close
    exit!(0)
  end
  w.close
  [pid, r]
end
results = pipes.flat_map { |pid, r| Marshal.load(r.read).tap { Process.wait(pid) } }.sort_by(&:first)
if (i, _, why = results.find { _1[1] == :bad })
  puts sources[i].delete_prefix(RuntimeSendProgram::HEAD), why
  abort "runtime-send-check: #{i} 本目で違う出力になりました（--seed #{seed}）"
end
n = results.map { _1[1] }.tally
by_kind = results.group_by { |i, *| kinds[i % kinds.size] }.transform_values { |rs| rs.map { _1[1] }.tally }
by_kind.each { |k, t| puts "  #{k}: 一致 #{t[:same] || 0} 本、途中で対象外 #{t[:cut] || 0} 本、読めない #{t[:unread] || 0} 本" }
none = by_kind.reject { |_, t| t[:same] }.keys
abort "runtime-send-check: 最後まで比べられたものがありません（#{none.join("、")}）" if none.any? && count >= 50
puts "runtime-send-check: ok（#{count} 本のうち、最後まで一致 #{n[:same]} 本、途中で対象外 #{n[:cut] || 0} 本（そこまでは一致）、読めない #{n[:unread] || 0} 本）"
