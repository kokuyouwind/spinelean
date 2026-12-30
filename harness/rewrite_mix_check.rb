# frozen_string_literal: true

# 書き換え（harness/source_rewrite*.rb）がいくつも重なるプログラムの、ランダムな差分テスト（docs/decisions/2026-12-24-rewrite-mix.md）。
#
#   $CRUBY harness/rewrite_mix_check.rb [--seed N] [--count N] [--joined N] [--mutated N]
#
# ほかの *_check.rb は、書き換えを1つずつ、書き換えの前後の文面で比べる。ここでは、define_method・send・method_missing・undef・prepend・super・
# 可視性・ブロックの受け渡し・キーワード引数・クラスの開き直し・組み込みのクラスの継承などを、同じ小さいクラスの木の上に混ぜ、
# CRuby と意味論（CRuby モード）を比べる（--count 本）。もう1つ、tests/programs の2〜3本をつなげて、半分ではクラスとメソッドの名前をぶつけた
# プログラムも比べる（--joined 本）。tests/programs の1本を少しだけ書き変えたものなど（harness/rewrite_mutation.rb、--mutated 本）も比べる。書き換えはファイルの全体を見て決めるので、離れたところの書き方にも左右される。読めないものと意味論の対象外で止まるものは飛ばし、飛ばしすぎたら失敗にする。

require "etc"
require "optparse"
require_relative "runners"
require_relative "rewrite_found"
require_relative "rewrite_mutation"

class RewriteMixProgram
  NAMES = %w[foo bar baz].freeze
  # 混ぜる書き方。1本のプログラムにはこのうちのいくつかだけを使う（全部使うと、どれか1つが対象外なだけで飛ばすことになる）
  FEATURES = %i[define send missing undef prepend super visible block keyword reopen core error implicit method exec enum singleton own_new pattern splat alias to_s top closure forward struct effects fiber pack case_eq coerce lookup thread defs box value fold].freeze

  attr_reader :features

  def initialize(rng)
    @rng = rng
    @n = 0
  end

  def source
    @features = FEATURES.sample(2 + @rng.rand(3), random: @rng)
    @classes = %w[A]
    @parent = {}
    @defs = Hash.new { |h, k| h[k] = [] } # クラスごとの、ここまでに定義したメソッドの名前
    @core = pick(CORE)
    @keyword = pick(NAMES) # キーワード引数を取るのは、どのクラスでもこの名前
    text = [space("module M", "M", 1 + @rng.rand(2))]
    text << @core[0] if on?(:core)
    text << error_class if on?(:error)
    text << space("class A", "A", 3, head: heads("A"))
    text << "St = Struct.new(:v, :w) do\n  def foo(x = #{id}) = [#{id}, x, v]\n  #{pick(["def bar = block_given? ? [v, yield(w)] : w", "def swap! = (self.v, self.w = w, v; self)", "def to_s = \"st\#{v}\"", "define_method(:bar) { |x = 0| [x, w] }"])}\nend" if on?(:struct)
    text << "def run(o, m, *a, &b) = o.#{pick(%w[send public_send __send__])}(m, *a, &b)" << "def with(x = #{id}) = block_given? ? [x, yield(x)] : x" << "def pass(o, x = #{id}, &b) = #{pick(["[1].map { |y| o.foo(y, &b) }", "o.foo(x, &b)", "with(x, &b)"])}" if on?(:top)
    text << space("class S", "S", 1 + @rng.rand(2), head: heads("S")) if on?(:enum) || on?(:implicit)
    (1 + @rng.rand(2)).times do |i|
      name = "BC"[i]
      up = @parent[name] = pick(@classes)
      text << space("class #{name} < #{up}", name, 1 + @rng.rand(3), head: chance(0.4) ? heads(name) : [])
      @classes << name
    end
    @classes << "S" if @defs.key?("S")
    text << use
    text << space("class #{@again = pick(@classes)}", @again, 1 + @rng.rand(2), again: true) if on?(:reopen)
    text += Array.new(4) { use }
    "#{text.join("\n")}\n"
  end

  private

  def on?(feature) = @features.include?(feature)
  def pick(list) = list[@rng.rand(list.size)]
  def chance(p) = @rng.rand < p
  def id = @n += 1

  def known(name) = [*@defs[name], *(known("M") if @defs["#{name}+"].any?), *(known(@parent[name]) if @parent[name])].uniq

  def heads(name)
    return [] if chance(0.4)

    @defs["#{name}+"] = [1]
    ["#{on?(:prepend) && chance(0.6) ? "prepend" : "include"} M"]
  end

  def space(line, name, size, head: [], again: false)
    @in = name
    names = NAMES.shuffle(random: @rng)
    names = names.reject { @defs["M"].include?(_1) && chance(0.4) } | names unless on?(:super)
    body = head + Array.new(size) { |i| member(names[i % 3]) }
    body << "attr_accessor :v" << "def initialize(v = #{id}) = @v = v" if !again && %w[A S].include?(name)
    body << extra unless name == "M" && !chance(0.2)
    "#{line}\n#{body.compact.join("\n").gsub(/^/, "  ")}\nend"
  end

  # name を定義する書き方
  def member(name)
    forms = %i[plain plain calls]
    forms += %i[define define define_loop] if on?(:define)
    forms += %i[super super super_args] if on?(:super)
    forms += %i[yields takes_block passes_block] if on?(:block)
    forms += %i[rest] if on?(:splat)
    forms += %i[calls_send] if on?(:send)
    forms += %i[forward] if on?(:forward)
    @defs[@in] |= [name]
    return keyword(name) if on?(:keyword) && name == @keyword && @in != "M"

    send(pick(forms), name)
  end

  def value
    pick(["#{id}", "[#{id}, @v]", "[#{id}, x]", "[#{id}, self.class]", "[#{id}, x, @v]", "(@v = x; #{id})", "(puts \"in#{id}\"; x)"])
  end

  def plain(name) = "def #{name}(x = #{id}) = #{value}"

  def define(name)
    pick(["define_method(:#{name}) { |x = #{id}| #{value} }", "define_method(\"#{name}\") do |x = 0|\n  next #{id} if x == 1\n  #{value}\nend",
          "k#{@n} = #{id}\ndefine_method(:#{name}) { |x = 0| [k#{@n - 1}, x] }", "define_method(:#{name}) { |*x| [#{id}, x] }",
          "define_method(:#{name}) { |x = 0, &b| b ? b.call(x) : #{id} }"])
  end

  def define_loop(name)
    list = [name, pick(NAMES - [name])]
    @defs[@in] |= list
    pick(["%i[#{list.join(" ")}].each { |m| define_method(m) { |x = 0| [m, x, @v] } }",
          "{ #{list.map { "#{_1}: #{id}" }.join(", ")} }.each { |m, k| define_method(m) { |x = 0| [k, x] } }"])
  end

  def super(name) = pick(["def #{name}(x = #{id}) = [#{id}, super]", "def #{name}(*) = [#{id}, *super]"])

  def super_args(name) = "def #{name}(x = #{id}, &b) = [#{id}, #{pick(["super(x)", "super(x, &b)", "super(#{id}) { |y| [y, #{id}] }", "super()"])}]"

  def yields(name) = pick(["def #{name}(x = #{id}) = block_given? ? [#{id}, yield(x)] : #{value}", "def #{name}(x = #{id})\n  yield x, @v\n  #{id}\nend"])

  def takes_block(name) = pick(["def #{name}(x = #{id}, &b) = b ? b.call(x) : #{value}", "def #{name}(x = 0, &b) = [1, 2].map(&b)", "def #{name}(x = 0, &b) = [x, b.nil?]"])

  # 名前の順で後ろのメソッドだけを呼ぶ（互いに呼び合って終わらなくなるのを避ける）
  def later(name) = NAMES.sort.select { _1 > name }

  def calls(name)
    return plain(name) if later(name).empty?

    other = pick(later(name))
    "def #{name}(x = #{id}) = [#{id}, #{pick(["#{other}(x)", "self.#{other}(x)", other, "[x].map { |y| #{other}(y) }", "(v = #{other}; v)", "(self.v = x; #{other})"])}]"
  end

  def forward(name)
    return plain(name) if later(name).empty?

    pick(["def #{name}(...) = #{pick(later(name))}(...)", "def #{name}(*, &) = [#{id}, #{pick(later(name))}(*, &)]", "def #{name}(*) = [#{id}, #{pick(later(name))}(*)]"])
  end

  def passes_block(name)
    return takes_block(name) if later(name).empty?

    other = pick(later(name))
    "def #{name}(x = #{id}, &b) = [#{id}, #{pick(["", "self."])}#{other}(x, &b)]"
  end

  def keyword(name) = (@rest ||= [chance(0.4)])[0] ? "def #{name}(x = #{id}, **o) = [#{id}, x, o]" : pick(["def #{name}(x = #{id}, k: #{id}) = [#{id}, x, k]", "def #{name}(x = #{id}, k: x) = [#{id}, x, k]"])

  def rest(name) = pick(["def #{name}(*x) = [#{id}, x]", "def #{name}(a = #{id}, *x) = [a, x, @v]", "def #{name}(x = 0, *r, &b) = [x, r, b ? b.call(*r) : #{id}]"])

  def calls_send(name)
    "def #{name}(x = #{id}) = x.is_a?(Symbol) ? #{pick(%w[send public_send __send__])}(x, #{id}) : [#{id}, x]"
  end

  # クラスに足す、メソッドの定義でない行
  def extra
    mod = @in == "M"
    name = pick(@defs[@in])
    list = []
    list << pick(["%s", "private\n%s", "private %s", "private\n%s\npublic"]).sub("%s") { missing } if on?(:missing) && !mod
    list << (chance(0.4) ? "remove_method :#{name}" : "#{pick(%w[undef undef_method])} :#{pick(known(@in))}") if on?(:undef) && !mod && chance(0.5)
    list << pick(["private :#{name}", "private", "protected :#{name}", "public :#{name}", "private def #{name}(x = 0) = [#{id}, x]"]) if on?(:visible)
    list << pick(["alias qux #{name}", "alias old_#{name} #{name}\ndef #{name}(x = #{id}) = [#{id}, old_#{name}(x)]", "alias_method :qux, :#{name}", "alias #{pick(NAMES).tap { |to| @defs[@in] |= [to] }} #{name}"]) if on?(:alias) && !mod
    list << implicit if on?(:implicit) && (@in == "S" || (!mod && chance(0.3)))
    list << each if on?(:enum) && @in == "S"
    list << fiber_method if on?(:fiber)
    list << defs if on?(:defs)
    list << boxed if on?(:box)
    list << thread_method if on?(:thread)
    list << case_eq if on?(:case_eq) && !mod
    list << coerce if on?(:coerce) && (!mod || chance(0.5))
    list << pick(["def self.make(*a) = new(*a)", "class << self\n  def make(x = #{id}) = new(x)\n  attr_accessor :conf\nend", "def self.make(x = 1) = [#{id}, name, x]"]) if on?(:singleton) && !mod
    list << pick(["def self.new(v = #{id}) = super(v)", "def self.new(*a)\n  o = super\n  o.v = [o.v]\n  o\nend"]) if on?(:own_new) && !mod && chance(0.6)
    list << pick(["def to_s = \"s\#{@v}\"", "def inspect = \"i\#{@v}\""]) if on?(:to_s) && !mod
    list.shuffle(random: @rng).first(2).join("\n").then { _1.empty? ? nil : _1 }
  end

  def missing
    pick(["def method_missing(m, *a) = m == :zap ? [#{id}, a] : super", "def method_missing(m, *a, &b) = [m, a, b ? b.call(#{id}) : nil]",
          "def method_missing(m, *a)\n  return super unless m.to_s.start_with?(\"z\")\n  #{pick(NAMES)}(*a)\nend",
          "def method_missing(m, *a, &b) = @v.respond_to?(m) ? @v.send(m, *a, &b) : super"]) +
      pick(["", "\ndef respond_to_missing?(m, priv = false) = m == :zap || super"])
  end

  def implicit
    pick(["def ==(o) = o.is_a?(A) && v == o.v", "def to_ary = [@v, #{id}]", "def <=>(o) = v <=> o.v\ninclude Comparable", "def to_proc = ->(x) { [x, @v] }",
          "def coerce(o) = [o, @v]", "def +(o) = [#{id}, o]", "def [](i) = [#{id}, i]", "def ===(o) = o == #{@n}", "def call(x = 0) = [#{id}, x]", "def eql?(o) = v == o.v\ndef hash = 1"])
  end

  def fiber_method
    pick(["def fib(n = #{id})\n  Fiber.new do |x|\n    y = Fiber.yield([x, @v])\n    Fiber.yield(#{pick(NAMES)})\n    [y, n]\n  end\nend", "def fib(n = 2) = Fiber.new { [n, @v].each { |y| Fiber.yield y }; #{id} }",
          "def fib(n = 2)\n  Fiber.new do\n    n.times { |i| Fiber.yield #{pick(NAMES)}(i) }\n    :end\n  ensure\n    puts \"ens\"\n  end\nend"])
  end

  def defs
    name = pick(NAMES)
    pick(["if #{pick(%w[true false])}\n  def #{name}(x = #{id}) = [#{id}, x]\nelse\n  def #{name}(x = #{id}) = [x, #{id}]\nend", "unless method_defined?(:#{name})\n  def #{name} = #{id}\nend", "def late(n = #{id})\n  self.class.class_eval { define_method(:#{name}) { n } }\n  #{name}\nend",
          "def late\n  def self.#{name}(x = 1) = [#{id}, x, @v]\n  self\nend", "def late\n  def tail(x = 2) = [#{id}, x]\n  tail\nend", "alias old #{name}\ndef #{name}(x = 0) = [old(x), #{id}]", "begin\n  def #{name} = #{id}\nrescue NameError\n  def #{name} = 0\nend"])
  end

  def boxed
    pick(["def #{pick(NAMES)}(a = #{id}, k: #{id}) = [a, k]", "def #{pick(NAMES)}(*a, k: 1, **o) = [a, k, o]", "def #{pick(NAMES)}(a = 0, **o) = [a, o]", "def #{pick(NAMES)}(a = 0, z: a, &b) = b ? b.call(a, z) : [a, z]", "def self.make(k: #{id}, &b) = b ? b.call(new(k)) : new(k)"])
  end

  def thread_method
    pick(["def thr(n = #{id})\n  t = Thread.new(n) { |x| [x, #{pick(NAMES)}(x)] }\n  t.join\n  t.value\nend", "def thr(n = 2) = n.times.map { |i| Thread.new(i) { |k| [k, #{id}] } }.map(&:value)",
          "def thr(n = 2)\n  q = Queue.new\n  out = []\n  t = Thread.new { while (x = q.pop); out << x; end }\n  n.times { |i| q << [i, @v] }\n  q.close\n  t.join\n  out\nend",
          "def thr(n = 2)\n  t = Thread.new { raise ArgumentError, \"in\#{n}\" }\n  t.report_on_exception = false\n  t.value\nrescue ArgumentError => e\n  [e.message, @v]\nensure\n  puts \"ens\"\nend",
          "def thr(n = 2)\n  m = Mutex.new\n  s = 0\n  ts = [1, 2].map { |k| Thread.new { m.synchronize { s += k } } }\n  ts.each(&:join)\n  [s, n]\nend"])
  end

  def case_eq
    pick(["def ===(x) = x == #{id} || x.is_a?(String)", "def self.===(x) = x.is_a?(Integer) && x.even?", "def ===(x) = [@v, #{id}].include?(x)", "class << self\n  def ===(x) = x.nil? || super\nend"])
  end

  def coerce
    pick(["def coerce(o) = [self.class.new(o), self]\ndef +(o) = [#{id}, o.v, v]\ndef -(o) = [v, o.v]", "def coerce(o) = [o, #{id}]", "def coerce(o) = nil", "def <=>(o) = o.is_a?(A) ? v.to_s <=> o.v.to_s : #{pick(%w[nil 1 -1])}",
          "def to_proc\n  k = @v\n  proc { |x| [x, k] }\nend", "def <=>(o) = o.v <=> v\ndef coerce(o) = [o, v]", "def inspect = \"#<\#{self.class} \#{@v}>\""])
  end

  def each = "include Enumerable\ndef each\n  #{pick(["yield @v\n  yield #{id}", "[@v, #{id}].each { |e| yield e }", "return to_enum(:each) unless block_given?\n  yield #{id}\n  yield #{id}"])}\nend"

  CORE = [["class L < Array\n  def initialize(*a) = super(a)\n  def foo(x = 0) = [x, size]\n  def map2(&b) = map(&b)\nend",
           ["L.new(1, 2).foo", "L.new(3, 4).map2 { |y| y + 1 }", "L.new(5).foo(L.new)", "L.new(1).send(:foo, 2)", "(a, b = L.new(1, 2); [b, a])"]],
          ["class H < Hash\n  attr_reader :seen\n  def foo(x = 0) = fetch(x) { [:none, x] }\n  def put(k, v)\n    (@seen ||= []) << k\n    self[k] = v\n    self\n  end\nend", ["H.new.foo(1)", "(h = H.new; h[1] = 2; h)", "(h = H.new; h[0] = 2; [h.foo, h.size])", "H.new.put(1, 2).put(3, 4).seen", "H.new.put(1, 2).map { |k, v| [v, k] }"]],
          ["class Integer\n  def foo(x = 0) = [self, x]\n  def dbl = self * 2\nend", ["3.foo(1)", "[1, 2].map(&:foo)", "[1, 2].map(&:dbl)", "4.send(:dbl)", "5.method(:foo).call(2)"]],
          ["class String\n  def foo(x = 0) = \"\#{self}-\#{x}\"\nend", ["\"s\".foo(1)", "%w[a b].map(&:foo)", "\"s\".public_send(:foo, 2)"]],
          ["class Array\n  def each2(&b) = b ? map(&b) : size\n  def second = self[1]\nend", ["[3, 4].each2 { |y| [y] }", "[3, 4].each2", "[[1, 2]].map(&:second)", "[3, 4].send(:second)"]]].freeze

  def error_class = pick(["class Err < StandardError\n  attr_reader :v\n  def initialize(v = 0)\n    @v = v\n    super(\"err\#{v}\")\n  end\nend",
                          "class Err < StandardError\n  def message = \"m\#{super}\"\n  def v = #{id}\nend"])

  def object(name = pick(@classes)) = "#{name}.new#{pick(["", "(#{id})", "([#{id}, #{id}])"])}"

  def arg = pick(["", "", "(#{id})", "([#{id}, #{id}])", "(1)", *(["(k: #{id})", "(#{id}, k: #{id})", "(**{ k: #{id} })"] if on?(:keyword)), *(["(*[#{id}, #{id}])", "(*[])"] if on?(:splat))])

  def block = pick(["", "", " { |y| [y, #{id}] }", " { |y, z| [z, y] }", " { |y| next #{id} }", " { |y| break #{id} }", " { #{id} }"])

  def use
    o = "o#{id}"
    @of = pick(@classes)
    call = Array.new(1 + @rng.rand(3)) { "begin; p(#{expression(o)}); rescue StandardError => e; puts \"\#{e.class}: \#{e.message}\"; end" }
    "#{o} = #{object(@of)}\n#{call.join("\n")}"
  end

  def expression(o)
    name = pick(chance(0.1) ? @defs.values.flatten.grep(String) : known(@of))
    forms = ["#{o}.#{name}#{arg}", "#{o}.#{name}#{arg}#{on?(:block) || on?(:define) || on?(:missing) ? block : ""}"]
    forms += sends(o, name) if on?(:send)
    forms += ["#{o}.zap", "#{o}.zap(#{id})", "#{o}.zed#{arg}#{block}", "#{o}.respond_to?(:zap)", "#{o}.size", "#{o}.first"] if on?(:missing)
    forms += ["#{o}.respond_to?(:#{name})", "#{pick(@classes)}.method_defined?(:#{name})", "#{o}.public_send(:#{name})", "#{pick(@classes)}.instance_methods(false).sort"] if on?(:undef) || on?(:visible) || on?(:prepend)
    forms += ["#{o}.method(:#{name}).call#{arg}", "#{o}.method(:#{name}).owner", "[1, 2].map(&#{o}.method(:#{name}))", "#{o}.method(:#{name}).arity",
              *("#{@of}.instance_method(:#{name}).bind(#{o}).call" if @defs[@of].include?(name)), "#{o}.method(:#{name}).unbind.name"] if on?(:method)
    forms += ["#{o}.instance_exec(#{id}) { |y| [y, @v] }", "#{o}.instance_eval { #{name} }", "#{o}.instance_exec(#{id}) { |y| #{name}(y) }", "#{o}.instance_eval { @v = #{id}; self.v }"] if on?(:exec)
    forms += ["#{o}.map { |y| [y] }", "#{o}.to_a", "#{o}.include?(#{@n})", "#{o}.each_with_index.to_a", "#{o}.first", "#{o}.each_slice(2).to_a", "#{o}.inject { |a, b| [a, b] }", "#{o}.sort_by { |y| y.to_s }"] if on?(:enum) && @of == "S"
    forms += implicits(o) if on?(:implicit)
    forms += [*("[#{o}, #{o}].map(&:#{name})" unless on?(:block)), "(a, b = #{o}.#{name}; [b, a])", "[#{o}.#{name}].flatten"] if on?(:splat) || on?(:block) || on?(:alias)
    forms += ["#{o}.qux", "#{o}.qux#{arg}"] if on?(:alias)
    forms += ["#{pick(@classes)}.make#{pick(["", "(#{id})"])}.then { |m| m.is_a?(A) ? m.v : m }", "(A.conf = #{id}; A.conf)"] if on?(:singleton)
    forms += ["raise(Err.new(#{id}))", "(raise Err)", "(begin; raise Err, #{id}; rescue Err => x; [x.message, x.v]; end)"] if on?(:error)
    forms += patterns(o, name) if on?(:pattern)
    forms += ["#{o}.to_s.sub(/0x\\h+/, \"\")", "\"<\#{#{o}}>\".sub(/0x\\h+/, \"\")", "[#{o}].inspect.gsub(/0x\\h+/, \"\")", "[#{o}, 1].join(\"-\").sub(/0x\\h+/, \"\")"] if on?(:to_s)
    forms += @core[1] if on?(:core)
    forms += ["run(#{o}, :#{name})", "run(#{o}, :#{name}, #{id})", "run(#{o}, :#{name}, #{id})#{block}", "with(#{o}) { |y| y.#{name} }", "pass(#{o})#{block}", "(with { |y| #{o}.#{name}(y) })", "with(3) { |y| break y }"] if on?(:top)
    forms += closures(o, name) if on?(:closure)
    forms += ["#{o}.#{name}(#{id}, #{id})", "#{o}.#{name}(#{id}) { |y| y }"] if on?(:forward)
    forms += ["St.new(1, #{o}).bar#{block}", "St.new(#{id}).foo", "(s = St.new(1, 2); s.v = 3; s)", "St.new(1, 2) == St.new(1, 2)", "\"\#{St.new(#{id}, nil)}\"", "(a, b = *St.new(5, 6); [b, a])", "St.new(1, 2).foo(4)", "(s = St.new(1, 2); s.respond_to?(:swap!) ? s.swap!.to_a : s.w)", "[St.new(2, 1), St.new(1, 2)].map(&:foo)"] if on?(:struct)
    forms += ["#{o}.#{name}((puts \"a\"; #{id}))", "(puts \"r\"; #{o}).#{name}((puts \"a\"; #{id}))", "[(puts \"x\"; 1), #{o}.#{name}, (puts \"y\"; 2)]", "(#{o}.v = (puts \"v\"; #{id})) + 1", "(#{o}.v ||= #{id}; #{o}.v)", "(#{o}.v = 1; #{o}.v += 1; #{o}.v)"] if on?(:effects)
    forms += ["(f = #{o}.fib; [f.resume(#{id}), f.resume(#{id})])", "(f = #{o}.fib(1); r = []; r << f.resume while f.alive?; r)", "(f = Fiber.new { |x| Fiber.yield(#{o}.#{name}(x)); #{id} }; [f.resume(1), f.resume, f.alive?])",
              "(f = Fiber.new { [1, 2].each { |x| Fiber.yield #{o}.#{name} }; raise ArgumentError, \"fin\" }; [f.resume, f.resume, f.resume])", "(f = #{o}.fib; g = #{o}.fib; [f.resume(1), g.resume(2), f.resume(3)])"] if on?(:fiber)
    forms += ["#{o}.late", "(x = #{o}; def x.foo(y = 1) = [#{id}, y, v]; x.foo)", "(x = #{o}; x.define_singleton_method(:bar) { |y = 2| [y, v] }; [x.bar, x.singleton_methods])", "(x = #{o}; class << x; def baz = [v, #{id}]; end; x.baz)", "Class.new(#{@of}) { def foo(x = 0) = [#{id}, x] }.new(1).foo"] if on?(:defs)
    forms += ["#{o}.#{name}(#{id}, k: #{id})", "#{o}.#{name}(k: 1)", "#{o}.#{name}(**{ k: #{id} })", "#{o}.#{name}({ k: 1 })", "#{o}.#{name}(z: 1) { |x, y| [y, x] }", "#{o}.send(:#{name}, 1, k: 2)", "#{@of}.make(k: 3).v", "(h = { k: #{id}, z: 2 }; #{o}.#{name}(1, **h))", "#{o}.#{name}(1, q: (puts \"q\"; 2))"] if on?(:box)
    forms += ["(k = #{@of}; k.new(#{id}).#{name})", "[#{@classes.join(", ")}].map { |k| k.new(#{id}).#{name} }", "[#{@classes.join(", ")}].map(&:name)", "(k = #{@of}; k.new { 1 }.v)", "(k = [#{@classes.join(", ")}].last; k.new(2).is_a?(#{@of}))", "{ a: #{@of} }[:a].new(#{id}).#{name}"] if on?(:value)
    forms += ["[1, 2, #{id}].inject(:+)", "[#{id}, 2, 3].inject(10, :*)", "(op = %i[+ - *].sample(random: Random.new(1)); [5, 3].reduce(op))", "[#{o}, #{object}].map(&:v).inject { |a, b| [a, b] }", "[3, 1, 2].each_with_index.map { |x, i| x * i }", "[3, 1].each_slice(1).to_a", "[1, 2, 3].select.with_index { |x, i| i > 0 }",
              "[#{o}, #{object}].inject(:#{name})", "[4, 5].find_index(5)", "[4, 5, 6].each_cons(2).map(&:sum)", "[#{o}].each_with_object([]).to_a.size", "(1..4).inject(:+) + #{id}"] if on?(:fold)
    forms += ["#{o}.thr", "#{o}.thr(3)", "Thread.new { #{o}.#{name} }.value", "Thread.new(#{o}) { |x| x.#{name}(1) }.join.value", "(t = Thread.new { #{id} }; t[:a] = #{id}; [t[:a], t.value, t.key?(:b), t.alive?])", "(Thread.current[:z] = #{id}; Thread.current[:z])",
              "[1, 2].map { |i| Thread.new { i + #{id} } }.map(&:value)", "Thread.new { [1, 2].each { |x| puts x }; #{o}.v }.value", "(t = Thread.new { #{o}.#{name} }; t.join; t.status)"] if on?(:thread)
    forms += ["[#{id}, 300].pack(\"Cn\")", "[#{o}.#{name}].flatten.grep(Integer).pack(\"C*\").unpack(\"C*\")", "[#{o}.v, 2].pack(\"s*\").bytes", "[\"ab\", 3].pack(\"a3C\")", "[#{id}].send(:pack, \"N\").unpack1(\"N\")", "[#{o}.v.to_s].pack(\"m0\")"] if on?(:pack)
    forms += ["(case #{pick(["2", "\"s\"", "nil", o, object, "#{o}.#{name}"])}; when #{pick([o, *@classes, @of])} then :a; when #{pick(@classes)}, Integer then :b; else :c; end)", "#{pick([o, @of])} === #{pick(["2", o, "\"s\""])}", "[1, 2, \"s\", nil].grep(#{pick([o, @of])})", "[2, #{o}].any?(#{pick([o, @of])})",
              "(case 2; in ^#{o} then 1; in #{@of} then 2; else 3; end)"] if on?(:case_eq)
    forms += ["1 + #{o}", "2.5 - #{o}", "3 <=> #{o}", "3 < #{o}", "#{o} <=> #{object}", "[#{o}, #{object}].sort.size", "[1, 2].map(&#{o})", "[#{o}, #{object}].max.v", "[1, #{o}] <=> [1, #{object}]", "1 == #{o}", "[#{o}].inspect.gsub(/0x\\h+/, \"\")", "5.send(:+, #{o})"] if on?(:coerce)
    forms += ["Object.const_get(\"#{@of}\").new(#{id}).#{name}", "#{o}.instance_variable_get(:@v)", "(#{o}.instance_variable_set(\"@v\", #{id}); #{o}.v)", "#{o}.instance_variable_defined?(\"@\" + \"v\")", "%i[+ *].map { |op| [#{id}, 2].inject(op) }", "#{o}.respond_to?(\"#{name}\", true)", "%w[#{@classes.join(" ")}].map { |c| Object.const_get(c).new.#{name} }"] if on?(:lookup)
    pick(forms)
  end

  def closures(o, name)
    make = pick(["proc { |y, z| [z, y] }", "lambda { |y| [y, #{id}] }", "->(y) { y }", "proc { |y| next #{id} if y; 0 }", ":inspect.to_proc", "#{o}.method(:#{name})"])
    ["(f = #{make}; #{o}.#{name}(&f))", "(f = #{make}; #{o}.#{name}(#{id}, &f))", "(n = 0; g = ->(y) { n += y; #{o}.#{name} }; g.(1); g.(2); [n, g.call(3)])", "(f = #{make}; [1, 2].map(&f))", "(f = #{make}; f.call(#{o}.#{name}))",
     "(f = nil; #{o}.#{name}(&f))", "(f = #{make}; [f.lambda?, f.arity])", "(f = #{make}; g = f >> ->(y) { [y] }; g.call(2))"]
  end

  def sends(o, name)
    m = pick([":#{name}", "%i[foo bar].last", "%w[foo baz].first", "[:foo, :bar, :baz][#{@rng.rand(3)}]", "\"#{name[0]}#{name[1..]}\".to_sym"])
    how = pick(%w[send public_send __send__])
    ["#{o}.#{how}(#{m})", "#{o}.#{how}(#{m}, #{id})", "NAMES.map { |m| #{o}.#{how}(m) }".sub("NAMES", "%i[foo bar baz]"), "(m = #{m}; #{o}.#{how}(m)#{block})", "%i[v #{name}].map { |m| #{o}.#{how}(m) }", "#{o}.send(:v=, #{id})",
     "#{o}.#{name}(:bar)"]
  end

  def implicits(o)
    ["#{o} == #{object}", "#{o} != #{o}", "[#{o}].include?(#{object})", "(a, b = #{o}; b)", "[#{o}].each { |a, b| p b }.size", "[[#{o}, 1]].flatten.size", "#{o} < #{object}", "[#{o}, #{object}].min.v", "[1, 2].map(&#{o})",
     "1 + #{o}", "#{o} + 1", "#{o}[3]", "(case #{id - 1}; when #{o} then :hit; else :no; end)", "#{o}.call(4)", "#{o}.(4)", "[#{o}, #{object}].uniq.size", "{ #{o} => 1 }[#{object}]", "#{o}.clamp(#{o}, #{o}).v"]
  end

  def patterns(o, name)
    ["(case #{o}; when B then :b; when A then :a; end)", "(case #{o}.#{name}; in [Integer => i, *r] then [i, r]; in Integer => i then i; else :no; end)", "(case #{o}; in M then :m; else :no; end)",
     "(#{o}.#{name} in [_, _])", "(case #{o}; when M, String then 1; else 2; end)"]
  end
end

# tests/programs の2〜3本をつなげたプログラム。clash なら、後ろのプログラムのクラスとメソッドの名前を、先頭のプログラムのものに替える
class JoinedProgram
  FILES = Dir[File.join(ROOT, "tests", "programs", "*.rb")].sort.freeze
  CORE = %w[Array Hash String Integer Object Kernel Float Symbol NilClass Range].freeze
  IMPLICIT = %w[initialize each to_s inspect call].freeze

  def self.texts = @texts ||= FILES.map { File.read(_1, encoding: "UTF-8") }.reject { _1.match?(/^# (?:argv|input|env):|^__END__$|__FILE__/) }

  def initialize(rng) = @rng = rng

  def source
    first, *rest = self.class.texts.sample(2 + @rng.rand(2), random: @rng)
    rest = rest.map { clash(first, _1) } if @rng.rand(2).zero?
    [first, *rest].join("\n")
  end

  private

  def clash(first, text)
    [[/^(?:class|module) ([A-Z]\w*)/, CORE], [/^ +def ([a-z]\w*)/, IMPLICIT]].reduce(text) do |out, (shape, kept)|
      theirs, ours = [first, text].map { _1.scan(shape).flatten.uniq - kept }
      ours.reduce(out) do |t, name|
        to = theirs.sample(random: @rng)
        to.nil? || ours.include?(to) || @rng.rand < 0.4 ? t : t.gsub(/\b#{name}\b/, to)
      end
    end
  end
end

# この検査が見つけた誤りの、いちばん小さい形。読むなら CRuby と同じになること（読めないか、対象外で止まるのはよい）
FIXED = [
  # BasicObject を継承するクラスの中の Kernel.proc は、受け手を消すと Kernel に届かない
  "class D\n  def to_proc = proc { |a| a * 7 }\nend\nclass A < BasicObject\n  def to_proc = ::Kernel.proc { |a| a + 1 }\nend\np [1, 2].map(&A.new)",
  "class A < BasicObject\n  def f = ::Kernel.lambda { |a| a + 1 }\n  def add(x) = f.call(x)\nend\np A.new.add(4)",
  "class A < BasicObject\n  def g = 1\nend\nclass B < A\n  def f = ::Kernel.proc { 42 }\n  def go = f.call\nend\np B.new.go",
  "class A < BasicObject\n  def g = 1\nend\nclass A\n  def f = ::Kernel.proc { 42 }\n  def go = f.call\nend\np A.new.go",
  # 開き直した組み込みのモジュールは、もとのメソッドも持つ
  "class A\n  include Comparable\n  attr_reader :n\n  def initialize(n) = @n = n\n  def <=>(o) = n <=> o.n\n  def mid = clamp(A.new(1), A.new(3)).n\nend\nmodule Comparable\n  def same = self\nend\np A.new(5).mid",
  # 取り消したメソッドをもう一度取り消すと NameError
  "class A\n  def foo = 1\nend\nclass B < A\n  undef foo\nend\nclass C < B\n  undef_method :foo\nend\nputs 1",
  # 取り消したメソッドの alias と private は NameError
  "class A\n  def foo = 1\n  undef foo\nend\nclass A\n  alias bar foo\nend\nputs 1",
  "class A\n  def foo = 1\nend\nclass B < A\n  undef foo\n  private :foo\nend\nputs 1",
  # 上のクラスが違う開き直しは TypeError
  "class T\n  def f = 1\nend\np T.new.f\nclass T < Array; end\nputs 2",
  "class U; end\nclass T < U\n  def f = 1\nend\np T.new.f\nclass T < String; end\nputs 2",
  "class A; end\nclass A < A\n  def self.f = 1\nend\nputs 1",
  # 組み込みのクラスを継承したクラスを、後で開き直す
  "class A < Array; end\np A.new([1]).size\nclass A\n  def initialize = @c = [1]\n  def get = @c\nend\np A.new.get",
  # Proc の値があるファイルの、`each(&block)` を回す Enumerator
  "q = proc { |x| 1 }\n[7].each(&q)\nclass Rows\n  def initialize(a) = @a = a\n  def each(&block)\n    @a.each(&block)\n  end\nend\np Rows.new([3]).to_enum.to_a",
  # `return x` の x を変える形と、Enumerator.new が同じファイルにある
  "class Lister\n  def each\n    return enum_for(:each) unless block_given?\n    yield 1\n  end\nend\np Lister.new.each.next\nclass K\n  def show\n    out = +\"(\"\n    @keep = -> { return out }.call\n  end\n" \
  "  def other\n    out = +\"[\"\n    out << \"]\"\n  end\nend\np K.new.show, K.new.other",
  # 開き直したクラスの、self でないものへの def
  "class C; end\nclass C\n  def f.g(x) = 1\nend\nputs 1",
  # クラスとモジュールに同じ名前を使うと TypeError
  "class T\n  def v = @v\nend\np T.allocate.v\nmodule T\n  def w = 1\nend",
  # 正しくない UTF-8 の文字列と、名前を探す書き換え
  "class K\n  def initialize = @b = 1\nend\np K.new.instance_variable_get(:@b), \"a\\xFFb\".valid_encoding?",
  "class K\n  def v = 1\nend\np \"\\x00\\x80\".b.unpack(\"C*\"), K.allocate.v",
  # `Hash.new(capacity: c)` の c が数でない形と、開き直した Hash の initialize・to_hash を持つクラス
  "module H\n  def initialize(d = nil, capacity: 0) = super\nend\nHash.prepend(H)\nclass O\n  def to_hash = {}\nend\n" \
  "[\"x\", nil, :a, true, [1]].each do |c|\n  Hash.new(capacity: c)\nrescue TypeError => e\n  p e.message\nend\np Hash.new(4, capacity: 8)[1]",
  # to_int を持つ値が端の Range を、添字に渡す
  "class I\n  include Comparable\n  attr_reader :n\n  def initialize(n) = @n = n\n  def to_int = (puts \"c\\#{@n}\"; @n)\n  def <=>(o) = @n <=> o.n\nend\n" \
  "r = I.new(0)..I.new(1)\na = [1, 2, 3, 4]\np a[r], a.values_at(r, 3), \"abc\"[r]\na[r] = 9\np a, a.slice!(r), a, [1, 2, 3].fill(0, r)",
  # Time と、端がわからない Range と、`downto` の Enumerator
  "f = ->(n) { (1..n) }\np f.call(3)\nh = -> { Time.at(0) }\np h.call.to_i\nmake = ->(n) { n.downto(1) }\np make.call(3).to_a",
  # Object に足した名前を自分でも定義するクラスを、使った後で開き直す
  "class Object\n  def foo = 1\nend\nclass K\n  def foo = 2\nend\nx = K.new\np x.foo\nclass K\n  def initialize(a)\n  end\nend",
  # 組み込みのクラスを開き直す前の is_a?
  "p \"a\".is_a?(String), [0].pack(\"C*\")\nclass String\n  def dbl = self * 2\nend\np \"a\".dbl",
  # 数の演算子は、右の値に coerce を尋ねる。method_missing があれば、それが答える
  "class A\n  def method_missing(m, *a) = [m, a, 1]\nend\nclass B < A\n  def coerce(o) = [o, 2]\nend\np 3 < B.new\nbegin; p(3 < A.new); rescue StandardError => e; puts \"\#{e.class}: \#{e.message}\"; end\nbegin; p(3 + A.new); rescue StandardError => e; puts \"\#{e.class}: \#{e.message}\"; end",
  # 後で定義するクラスのオブジェクトから呼んだ method(:f)
  "class R\n  def self.mk(x) = x\nend\nclass V\n  def self.mk(x) = x\nend\np R.method(:mk).call(5)\nclass Root\n  def f(x) = :root\nend\nclass Base < Root\n  def f(x) = :base\n  def captured = [method(:f).super_method.unbind].first\nend\nclass Child < Base\n  def f(x) = :child\nend\np Child.new.captured.bind_call(Child.new, \"x\")",
  # 開き直した String の Method と、2度定義したトップレベルのメソッドの Method
  "class String\n  def add(n) = n + length\nend\nv = [\"ab\", 3].first\np String.instance_method(:add).bind(v).call(5)\nm = \"abc\".method(:upcase)\np m.call",
  "def twice = yield\nm = method(:twice)\np m.call { 1 }\ndef twice(s) = s * 2\np method(:twice).call(3), m.arity",
  # トップレベルの def は、ほかのクラスのメソッドの super_method になる
  "def area(r) = r\nclass S\n  def area(k) = k\nend\nm = S.new.method(:area)\np m.super_method.nil?",
  # 組み込みを継承したクラスとほかのクラスの両方にある dig を、引数なしで呼ぶ
  "class H < Hash\n  def dig(*keys) = keys.size\nend\nclass Box\n  def dig = :box\nend\np H.new.dig(1, 2), Box.new.dig",
  # 必須の引数が1つでない `==` と、`$~` を置く index
  "class String\n  def pm(a) = yield(a)\nend\ns = \"hello\"\n\"ab\".pm(s) { |v| v.index(/(o)/) }\np($~ && $~[0])\nclass Tag\n  def ==(other, *more) = true\nend\np Tag.new == 1",
  # prepend したモジュールのメソッドを呼ぶ、自作の `===`
  "class Cache\n  def store = 1\nend\nmodule Bounded\n  def store(key) = 2\nend\nclass Cache\n  prepend Bounded\nend\nclass Cache\n  def ===(o) = store == o.store\nend\np(case Cache.new when Cache.new then 1 else 2 end)",
  "class Cache\n  def store = 1\nend\nmodule Bounded\n  def store = 2\nend\nclass Cache\n  prepend Bounded\n  def ===(o) = store == o.store\nend\np(case Cache.new when Cache.new then 1 else 2 end)",
  # クラスとモジュールの同じ名前と、dup
  "class Outer\nend\ndef normalize(s) = s.dup\np normalize(\"a\")\nmodule Outer\nend",
  # 引数を配列にまとめた Proc を、`&:call` で呼ぶ
  "fs = [-> { 1 }, -> { 2 }]\np fs.map(&:call), fs.sum(&:call)\ndef run(&b) = b.call(k: 10)\np(run { |k: 1| k })\ndef y4 = yield(q: 4)\ny4 { |q:| p q }",
  # 名前が実行時に決まる send で、トップレベルの def と同じ名前の組み込みのメソッドがある受け手
  "def s(o, m, *a, &b) = o.__send__({ k: m, j: 2.5 }[:k], *a, &b)\np s([3, 1], :push, 4)\np s([3, 1, 5], :find) { |x| x > 2 && x < 5 }\ndef find(x) = x > 0 ? 1 : nil\np find(1)",
  "class Bag\n  include Enumerable\n  def each\n    yield 1\n    yield 2\n  end\nend\ndef count(x = 0) = x + 100\ndef go(o, m, *a) = o.__send__(m, *a)\np go(Bag.new, :count), go(3, :count, 5)\nS = Struct.new(:a, :b)\np go(S.new(1, 2), :count)",
  # 本体が空の、または rescue のある class << self と、クラスの外の def P.f
  "class P < Struct.new(:x)\n  class << self\n  end\nend\ndef P.make(a = 1) = new(a)\np P.make.x",
  "class Q < Struct.new(:x)\n  class << self\n    def make = 1\n  rescue StandardError\n  end\nend\ndef Q.make(a = 1) = new(a)\np Q.make.x",
  # 自作の respond_to? と defined?。ブロックの中で定義し直した private のメソッド
  "class A\n  def respond_to?(a, b) = false\n  def foo = 1\nend\nx = A.new\np defined?(x.foo)",
  "class A\n  def f = g\n  private\n  def g = 1\nend\ndef late = A.class_eval { def g = :late }\np A.new.f\nlate\np A.new.g",
  # 引数を1つだけ受け取る write を持つクラスより前の出力
  "p 1\nclass One\n  def write(x) = 1\nend\nbegin\n  $stdout = 3\nrescue TypeError\n  p 2\nend\nputc 65",
  # クラスの値の `==` と、メソッドの一覧
  "class K\n  def self.==(o) = o.equal?(self)\n  def a = 1\nend\nclass L < K\n  def b = 1\nend\nputs L.instance_methods(false).size",
  # 変数に入れた遅延評価の take(0) の後の番号づけ、引数のある count など、2つの値を渡す段
  *["take(0).each_with_index.to_a", "take(0).each_with_index { |x, i| p x }.size", "take(0).each_with_object([]) { |x, m| m << x }", "take(0).to_a", "count(1)", "find_index(1)", "sum(10)", "min(1)", "any?(1)",
    "each_with_index.map { |x| x }.to_a", "each_with_index.map { |x, i| x + i }.to_a", "first(nil)"].map { "l = [1, 2].lazy\np l.#{_1}" },
  "p [1, 2].lazy.take(0).each_with_index.to_a",
  # 終わるときのブロックと後の定義、クラスの @x と main の @x、終わりの条件が例外を出す `a..b`
  "at_exit { p C.name, f }\nclass C; end\ndef f = 3",
  "at_exit { puts \"hook\" }\nclass C\n  K = 1 / 0\nend\nputs \"end\"",
  "class C\n  @x = 1\nend\np defined?(@x)\n@x = 2\np defined?(@x)",
  "3.times do |i|\n  begin\n    p i if (i == 0)..(raise \"x\" if i == 0)\n  rescue RuntimeError\n  end\nend",
  "class C\n  define_method(\"respond_to?\") { |*args| false }\n  def f = 1\nend\no = C.new\np defined?(o.f)",
  "def raise(a, b) = 7\ndef f(&b) = proc(&b)\nbegin\n  p f\nrescue ArgumentError\n  p 0\nend",
  "def make = raise(\"x\")\ndef nothing\n  puts 1\n  nil\nend\np defined?(make == 1), defined?(nothing == 1)",
  # 読み込んでいない StringIO は NameError になる
  "C = 1\nbegin\n  class C < StringIO; end\nrescue TypeError\n  puts \"type\"\nrescue NameError\n  puts \"name\"\nend",
  # クラスの関数の Method と、その super_method は、違う値
  "class A\n  def self.f; :a; end\nend\nclass B < A\n  def self.f; :b; end\nend\nm = B.method(:f)\np m == m.super_method, m == B.method(:f), B.method(:f) == A.method(:f), m.super_method == A.method(:f)",
  # 演算子 []= を呼んだ値と、代入の値
  "class C\n  def []=(index, value); 99; end\nend\no = C.new\np o.method(:[]=).call(0, 1), (o[0] = 1), o.[]=(0, 1), o.method(:[]=).to_proc.call(3, 4), [1].method(:[]=).call(0, 7)",
  "class C\n  def self.[]=(index, value); 99; end\nend\np((C[0] = 1))\nC[2] = 3\np C.[]=(0, 1)",
  # 名前が文字列でも Symbol でもない method(x) と、まだ定義していない関数の Method
  "class Name\n  def ==(other); true; end\nend\ncandidate = :size\nname = Name.new\nbegin\nm = [1].method(name)\np m.call\nrescue TypeError => e\n  p e.message\nend",
  "class C\n  def self.g = C.method(:f).call((puts 1; 0))\n  p 3\n  C.g\n  def self.f(x); x; end\nend",
  # Hash の sum のブロックの中で、まだ渡していない組を消す。Rational があると sum を書き換える
  "def total(h) = h.sum { |k, v| h.delete(v); k }\np total({1 => 2, 2 => 1, 3 => 4, 4 => 3})\np total({1 => Rational(1, 2)})",
  # coerce を持つクラスがあるときの sum。数でない値が出た後は誤差を直さず、Array でなければ -0.0 が 0.0 になる
  "class Box\n  attr_reader :v\n  def initialize(v) = @v = v\n  def coerce(x) = [Box.new(x), self]\n  def +(o) = Box.new([@v, o.v])\nend\np [0.1, 0.2, 0.3, Box.new(1)].sum.v, ({ a: 0.1, b: 0.2, c: 0.3, d: Box.new(1) }.sum { |k, v| v }.v)\np (2..1).sum(-0.0), [].sum(-0.0), ({ a: -0.0 }.sum(-0.0) { |k, v| v })"
].map { "#{_1}\n" }.freeze

return unless $PROGRAM_NAME == __FILE__

opts = { seed: 3, count: 400, joined: 100, mutated: 150 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
  o.on("--joined N", Integer) { opts[:joined] = _1 }
  o.on("--mutated N", Integer) { opts[:mutated] = _1 }
end.parse!

# 空のディレクトリで動かす。ファイルを作るプログラムどうしが混ざらないようにし、権限を外したものも片づける
def in_fresh_dir
  Dir.mktmpdir do |d|
    Dir.chdir(d) { yield }
  ensure
    FileUtils.chmod_R(0o700, d)
  end
end

dir = File.join(ROOT, "build", "rewrite-mix-check")
FileUtils.mkdir_p(dir)
rng = Random.new(opts[:seed])
# 書き変える前から意味論と違うテスト（環境に左右されるものなど）を見分けるために、元の文面も持つ
mutation = RewriteMutation.new(rng)
short = JoinedProgram.texts.reject { |t| t.lines.size > 120 || t.match?(/frozen_string_literal|Timeout|\bsleep\b/) }
mutated = []
until mutated.size == opts[:mutated]
  text = short.sample(random: rng)
  made = mutation.call(RewriteMutation::KINDS[mutated.size % RewriteMutation::KINDS.size], text)
  mutated << [made, text] if made && Prism.parse(made).success?
end
# 並べ替えの比べ方の中で出力するもの。意味論は、CRuby と違う組を比べてから、結果が順によると見て止まる
LOUD_ORDER = /(?:\bsort!?|\bminmax|\bmin|\bmax)\b[^\n]*(?:\{|\bdo\b)[^\n]*\b[vt]__\(|def <=>[^\n]*(?:\n[^\n]*){0,3}?\b(?:[vt]__\(|p\b|puts\b)/
ORIGINALS = mutated.to_h.freeze
sources = Array.new(opts[:count]) { RewriteMixProgram.new(rng).source } + Array.new(opts[:joined]) { JoinedProgram.new(rng).source } + mutated.map(&:first) + FIXED + REWRITE_FOUND
# 読む側（harness/ast.rb）は Ruby で書いてあるので、スレッドではなくプロセスで分ける
workers = [Etc.nprocessors, 4].min
pipes = Array.new(workers) do |k|
  r, w = IO.pipe
  fork do
    r.close
    results = (k...sources.size).step(workers).map do |i|
      src = File.join(dir, "case#{i}.rb")
      File.write(src, sources[i])
      json = begin
        JSON.generate(SpinelAst.program(sources[i], src), max_nesting: 0)
      rescue SpinelAst::Unsupported => e
        next [:skip, i, e.message]
      rescue StandardError, SystemStackError => e
        next [:bad, i, "#{src}\n  読む途中で落ちる: #{e.class} #{e.message.lines[0]} #{e.backtrace[0]}"]
      end
      lean = run_lean(json, "cruby", timeout: 20)
      next [:skip, i, lean.exc] if %w[LeanOutOfFuel Timeout].include?(lean.exc)

      # 意味論には何も渡していないので、ENV を使うものは環境変数を空にして動かす
      cruby = in_fresh_dir { run_cruby(src, input: ProgramInput.new(env: sources[i].match?(/\bENV\b/) ? {} : nil), timeout: 20) }
      next [:skip, i, "SystemStackError"] if cruby.exc == "SystemStackError"
      # 対象外で止まったものは、止まる前の出力だけを比べる
      next [:skip, i, lean.exc] if lean.exc == "LeanOutOfModel" && (cruby.stdout.b.start_with?(lean.stdout.b) || sources[i].match?(LOUD_ORDER))
      # 例外の表示そのものが、定義し直した組み込みのメソッドで壊れたもの
      next [:skip, i, "no exception shown"] if cruby.exc.nil? && cruby.status != 0
      # CRuby の `require` は Ruby で書いてあるので、開き直した組み込みのクラスのメソッドで壊れることがある
      next [:skip, i, "require broken by a reopened class"] if cruby.exc == "LoadError" && lean.stdout.b.start_with?(cruby.stdout.b) && sources[i].match?(/^class (?:Array|Hash|String|Symbol|Integer)\s*$/)
      # 例外で終わったスレッドの報告は標準エラー出力に出るが、プログラムは続く
      cruby.exc = nil if cruby.status == 0
      next [:same, i] if cruby.stdout == lean.stdout && cruby.status == lean.status && cruby.exc == lean.exc

      # 書き変える前のテストが、この環境ではじめから違う
      if ORIGINALS.key?(sources[i])
        File.write(old = "#{src}.orig.rb", ORIGINALS[sources[i]])
        before = run_cruby(old, timeout: 20)
        after = run_lean(JSON.generate(SpinelAst.program(ORIGINALS[sources[i]], old), max_nesting: 0), "cruby", timeout: 20) rescue nil
        next [:skip, i, "differs before"] if after&.exc == "LeanOutOfModel" ? !before.stdout.b.start_with?(after.stdout.b) : after && [before.stdout, before.exc] != [after.stdout, after.exc]
      end
      [:bad, i, "#{src}\n  CRuby  #{cruby.show}\n  意味論 #{lean.show}"]
    end
    w.write(Marshal.dump(results))
    w.close
    exit!(0)
  end
  w.close
  r
end
results = pipes.flat_map { |r| Marshal.load(r.read) } # rubocop:disable Security/MarshalLoad
Process.waitall
bad = results.select { _1[0] == :bad }
sizes = [opts[:count], opts[:joined], opts[:mutated], FIXED.size + REWRITE_FOUND.size]
same, joined, changed = sizes.each_index.map { |k| (at = sizes.first(k).sum) && results.count { |r| r[0] == :same && (at...at + sizes[k]).cover?(r[1]) } }
puts results.select { _1[0] == :skip }.map { _1[2].gsub(/\d+|'[^']*'/, "N") }.tally.sort_by { -_2 }.first(45).map { "#{_2} #{_1}" } if ENV["STOPS"]

abort [*bad.map { _1[2] }, "rewrite-mix-check: 違う結果になりました（--seed #{opts[:seed]}）"].join("\n") unless bad.empty?
if same < opts[:count] / 10 || joined < opts[:joined] / 2 || changed < opts[:mutated] / 3
  abort "rewrite-mix-check: 比べられたものが少なすぎます（#{same} / #{opts[:count]} 本、つなげたもの #{joined} / #{opts[:joined]} 本、書き変えたもの #{changed} / #{opts[:mutated]} 本）"
end
puts "rewrite-mix-check: 混ぜたもの #{opts[:count]} 本のうち読めて意味論で定まる #{same} 本と、つなげたもの #{opts[:joined]} 本のうち #{joined} 本と、テストを書き変えたもの #{opts[:mutated]} 本のうち #{changed} 本は CRuby と全部同じ"
