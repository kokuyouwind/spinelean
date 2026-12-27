# frozen_string_literal: true

# core_base_check.rb が、乱数で作るプログラムの前に必ず比べるプログラム。乱数では当たりにくい形を、1つの誤りに1本ずつ並べる
CORE_BASE_CASES = [
  <<~'RUBY',
    class B < BasicObject
      def is_a?(k) = false
    end
    x = B.new
    begin; p x.class; rescue NoMethodError; puts "nm"; end
  RUBY
  <<~'RUBY',
    class B < BasicObject
      def raise(*args) = 7
    end
    begin; p B.new.inspect; rescue NoMethodError; puts "nm"; end
  RUBY
  <<~'RUBY',
    class B < BasicObject
      def emit = puts(1)
    end
    class C < B
      def puts(v) = v
    end
    p C.new.emit
    begin; B.new.emit; rescue NoMethodError; p :nm; end
  RUBY
  <<~'RUBY',
    class S < String
      def inspect = "S!"
    end
    a = []
    a << a
    p a
    p S.new("x").inspect
  RUBY
  <<~'RUBY',
    class S < String
      def inspect = "S!"
    end
    a = [S.new("q")]
    a << a
    h = { x: 1 }
    h[:self] = h
    h[:b] = [h, a]
    b = [1]
    p a, h, [b, b]
    puts a.inspect, [1, [2, a]], a.to_s, h.to_s, "#{a}", a.first.to_s
  RUBY
  <<~'RUBY',
    class N < Numeric
      def /(other) = 5
      def -(other) = 7
      def %(other) = 99
    end
    p N.new.divmod(2)
  RUBY
  <<~'RUBY',
    class R < Range
      def each
        yield 9
        self
      end
      def to_a = [99]
    end
    p R.new(1, 2).entries
  RUBY
  <<~'RUBY',
    class N < Numeric; end
    x = nil
    p x&.is_a?(Numeric), x&.kind_of?(Numeric)
    class R < Range; end
    p x&.is_a?(Range)
  RUBY
  <<~'RUBY',
    class B < BasicObject; end
    x = B.new
    begin; x.tap(k: puts("arg")); rescue NoMethodError; puts "nm"; end
  RUBY
  <<~'RUBY',
    class R < Range
      def pick = [10, 20, 30][self]
    end
    p R.new(0, 1).pick
  RUBY
  <<~'RUBY',
    class A < Array
      alias put []=
    end
    a = A.new([1, 2, 3])
    a.put(0, 2, [8])
    p a
  RUBY
  <<~'RUBY',
    class S < String
      def extra = 1
    end
    s = S.new("a")
    h = {s => 1}
    p h.keys.first.frozen?
    s.replace("b")
    p h.keys
  RUBY
  <<~'RUBY',
    def next_block
      puts :block
      proc { |i| i }
    end
    class A < Array
      def initialize
        super(2, &next_block)
      end
    end
    p A.new
  RUBY
  <<~'RUBY',
    class S < String
      def dig(k) = 42
    end
    p [S.new("x")].dig(0, 0)
  RUBY
  <<~'RUBY',
    class Name < String
      def ==(o) = true
    end
    class Mutator
      def initialize(a) = @a = a
      def ==(o)
        @a << Name.new("x") if @a.size < 3
        false
      end
    end
    a = []
    a << Mutator.new(a)
    p a.include?(:needle)
  RUBY
  <<~'RUBY',
    class A < Array; attr_reader :tag; end
    begin; p A.new.tag(1); rescue ArgumentError => e; puts e.message; end
  RUBY
  <<~'RUBY',
    class A < Array
      def ==(o) = false
    end
    i = {1 => 2}.compare_by_identity
    n = {1 => 2}
    p i == n, n == i, {}.compare_by_identity == {}
    p A.new == []
  RUBY
  <<~'RUBY',
    class S < String
      def ==(o) = true
    end
    s = S.new("x")
    xs = [s]
    LIST = xs
    p LIST.include?("zz")
  RUBY
  <<~'RUBY',
    class B < BasicObject; end
    b = B.new
    K = b
    begin; p K.class; rescue NoMethodError; puts "nm"; end
    begin; p K.nil?; rescue NoMethodError; puts "nm"; end
  RUBY
  <<~'RUBY',
    class S < String
      def set(v) = @x = v
      def get = @x
    end
    s = S.new("a")
    h = {s => 1}
    s.set(5)
    p h.keys.first.get
  RUBY
  <<~'RUBY',
    class R < Range
      def include?(v) = false
      def ==(o) = o.is_a?(R)
    end
    p R.new(1, 3).member?(3), R.new(1, 3).include?(3)
  RUBY
  <<~'RUBY',
    class B < BasicObject; end
    b = B.new
    begin
      p b.__send__("nil?")
    rescue NoMethodError
      puts "missing"
    end
  RUBY
  <<~'RUBY',
    class B < BasicObject; end
    b = B.new
    begin
      case b
      when b
        puts :match
      end
    rescue NoMethodError
      puts :missing
    end
  RUBY
  <<~'RUBY',
    class A
      def self.x = @x
      def self.x=(v)
        @x = v
      end
    end
    class B
      def self.x = @x
      def self.x=(v)
        @x = v
      end
    end
    A.x = 1
    B.x = 10
    r = A
    r.x += (r = B; 2)
    p A.x, B.x
  RUBY
  <<~'RUBY',
    class A
      def self.x = @x
      def self.x=(v)
        @x = v
      end
    end
    class B
      def self.x = @x
      def self.x=(v)
        @x = v
      end
    end
    r = A
    r.x ||= (r = B; 2)
    p A.x, B.x
    r = A
    r.x &&= (r = B; 5)
    p A.x, B.x
  RUBY
  <<~'RUBY',
    class Box; attr_accessor :x; end
    def put(o); o.x = 7; end
    p put(Box.new)
    class C
      def self.x=(v); v; end
      def self.y=(v); v; end
    end
    def puty(o) = (o.y = 1)
    p puty(C)
  RUBY
  <<~'RUBY',
    x = []
    x = x
    p x.dup
  RUBY
  <<~'RUBY',
    class C
      def initialize_copy(o)
        super
        puts "copied"
      end
    end
    begin
      C.new.send(:initialize_copy, 1)
    rescue TypeError
      puts "type"
    end
  RUBY
  <<~'RUBY',
    class C
      def initialize_copy(o)
        super
        puts "copied"
      end
    end
    c = C.new.freeze
    begin
      c.send(:initialize_copy, C.new)
    rescue FrozenError
      puts "frozen"
    end
  RUBY
  <<~'RUBY',
    class C
      attr_accessor :a
      def self.allocate
        puts "mine"
        super
      end
    end
    c = C.new
    c.a = 1
    p c.dup.a
  RUBY
  <<~'RUBY',
    class R < Range; end
    class N < Numeric
      def to_i = 1
    end
    p R.new(1, 2).to_a
    begin
      p [5, 6][N.new]
    rescue TypeError
      puts "type"
    end
  RUBY
  <<~'RUBY',
    class A < Array
      def ==(o) = false
    end
    x = []
    24.times { x = [x, x] }
    p [1].include?(x)
  RUBY
  <<~'RUBY',
    module M; class C; end; end
    class B
      def inspect
        puts("inspect")
        "b"
      end
    end
    x = p(M::C, B.new)
    p x.size
  RUBY
  <<~'RUBY',
    class V
      def ==(o) = true
    end
    p (1..3).find_index(2)
    p [1, 2].find_index(2)
    h = { a: 1 }
    p h.find_index([:a, 1])
    p [V.new].find_index(3)
  RUBY
  <<~'RUBY',
    class C
      def self.set
        @x = raise("boom")
      end
    end
    begin; C.set; rescue RuntimeError; end
    p C.instance_variable_defined?(:@x)
  RUBY
  <<~'RUBY',
    class C
      def self.set
        @x = instance_variable_defined?(:@x)
      end
    end
    p C.set
    p C.instance_variable_defined?(:@x)
    p C.set
  RUBY
  <<~'RUBY',
    class B
      p new.respond_to?(:bar, true)
      def bar = 1
      p new.respond_to?(:bar, true)
    end
    p B.new.respond_to?(:bar, true)
  RUBY
  <<~'RUBY',
    class C
      def respond_to?(n, all = false) = respond_to_missing?(n, all)
      def respond_to_missing?(n, all)
        super(n, all, 1)
      end
    end
    begin
      p C.new.respond_to?(:zork)
    rescue ArgumentError
      puts "arg"
    end
  RUBY
  <<~'RUBY',
    class A; end
    p A.respond_to?(:new, puts("side"))
    p A.respond_to?(:zork, puts("side2"))
  RUBY
  <<~'RUBY',
    class A
      def f = 1
    end
    p A.new.respond_to?(:f, puts("side"))
    begin
      p A.respond_to?(:new, raise("x"))
    rescue RuntimeError
      puts "x"
    end
  RUBY
  <<~'RUBY',
    class A; def self.==(o) = true; end
    class B; def self.foo = 1; end
    [B, A].each { |x| p x.respond_to?(:foo, true) }
  RUBY
  <<~'RUBY',
    $n = 0
    class C
      def initialize
        super($n += 1)
      end
    end
    begin
      C.new
    rescue ArgumentError => e
      puts e.message
    end
    p $n
  RUBY
  <<~'RUBY',
    def f
      puts "f"
      [1, 2]
    end
    class C
      def initialize
        super(*f)
      end
    end
    begin
      C.new
    rescue ArgumentError => e
      puts e.message
    end
    class D
      def initialize(*a)
        super(*a)
        puts "d"
      end
    end
    D.new
    begin
      D.new(1)
    rescue ArgumentError => e
      puts e.message
    end
  RUBY
  <<~'RUBY',
    def leaf; super(); end
    def helper; leaf; end
    class C
      def run; helper; end
    end
    begin
      C.new.run
    rescue NoMethodError => e
      puts e.message
    end
  RUBY
  <<~'RUBY',
    class C; def nil? = true; end
    Object.new
    p C.new&.class
  RUBY
  <<~'RUBY',
    Object.new
    begin
      p [1, 2].chunk_while(&:class).to_a
    rescue ArgumentError
      puts "arg"
    end
    p [1, 2].map(&:class)
    begin
      p [1, 2].inject(&:class)
    rescue ArgumentError
      puts "arg"
    end
    begin
      p({ a: 1 }.map(&:class))
    rescue ArgumentError
      puts "arg"
    end
    begin
      p [1, 2].each_with_index.map(&:class)
    rescue ArgumentError
      puts "arg"
    end
  RUBY
  <<~'RUBY',
    class A; def self.==(_) = true; end
    Object.new
    p A.new.class
  RUBY
  <<~'RUBY',
    class C
      def instance_of?(k) = k == Object
    end
    Object.new
    p C.new.instance_of?(Object)
  RUBY
  <<~'RUBY',
    class A < Array
      def ==(o) = true
    end
    module M
      v = [A.new]
      K = v
      class K2; end
      p K.include?(5)
    end
    class K; end
    module N
      w = [A.new]
      K = w
      p K.include?(5)
    end
  RUBY
  <<~'RUBY',
    class B < BasicObject; end
    module M
      K = B.new
    end
    begin
      p M::K.class
    rescue NoMethodError
      puts "missing"
    end
    begin
      p M::K.nil?
    rescue NoMethodError
      puts "missing"
    end
  RUBY
  <<~'RUBY',
    class A < Array
      def ==(o) = true
    end
    x = [1]
    p x.include?((x << A.new; 5))
  RUBY
  <<~'RUBY',
    class B < BasicObject
      def method_missing(m, *a) = [m, a]
    end
    p B.new.hi
    r = B.new.e(B.new)
    p r.size, r[0], r[1].size
    p r
  RUBY
  # puts が書いている途中の値がもう一度出てきたら、to_ary を呼ばずに `[...]`（Spinel は止まらない）
  <<~'RUBY',
    class Twin
      def initialize(n) = @n = n
      def to_ary
        puts "n#{@n}"
        @n == 0 ? [0] : [Twin.new(@n - 1), "x", self]
      end
    end
    puts Twin.new(2), "s"
    puts [Twin.new(1), 7], nil
    puts
    a = [1]
    a << a
    puts a, Twin.new(0)
    s = "same"
    puts [s, [s]], s
  RUBY
  # to_ary を定義したファイルで、1回に2つの値を渡す Enumerator
  <<~'RUBY',
    class Pair
      def to_ary = [1, 2]
    end
    pairs = Enumerator.new do |y|
      y.yield(1, 2)
      y.yield(3, 4)
    end
    p pairs.map { |a, b| a + b }
  RUBY
  <<~'RUBY',
    class Pair
      def initialize(a) = @a = a
      def to_ary = [@a, 2]
    end
    e = [5, 6].to_enum(:each_with_index)
    p e.map { |a, b| [b, a] }
  RUBY
  # 自作の `===` を定義したファイルで、値を2つ渡す Enumerator の any? など
  <<~'RUBY',
    class Even
      def self.===(x) = x.is_a?(Integer) && x.even?
    end
    w = [7, 8, 9].each_with_index
    p w.one?([9, 2])
    p w.any?([9, 2]), w.none?([9, 2]), w.all?(Array)
    p({ a: 1 }.each.any?([:a, 1]), { a: 1 }.any?([:a, 1]))
  RUBY
  <<~'RUBY',
    class Two
      def ===(x) = x.is_a?(Array) && x.size == 2
    end
    p [5].each_with_index.all?(Two.new)
    e = Enumerator.new { |y| y.yield(1, 2) }
    p e.any?(Two.new)
    p [[1, 2]].any?(Two.new)
  RUBY
  # include した Enumerable と上のクラスの両方にあるメソッドの super
  <<~'RUBY',
    class A
      def first = "A"
    end
    class B < A
      include Enumerable
      def each
        yield 7
      end
      def first = super
    end
    p B.new.first
  RUBY
  # Set の演算・method_added・private のあるファイルの、extend するモジュールの中の受け手のない呼び出し
  <<~'RUBY',
    class Steps
      include Enumerable
      def each
      end
    end
    class Broken
      include Enumerable
      def each
        yield 2
      end
    end
    w = Steps.new
    s = Set[1, 2]
    p (s | w).to_a, (s + w).to_a, (s & w).to_a, (s - w).to_a, (s ^ w).to_a
    [3, nil, "a", :a, 1.5].each do |x|
    rescue ArgumentError => e
    end
    class Plugin
      def self.inherited(sub)
      end
      def initialize(n)
      end
    end
    class Json < Plugin
    end
    class Json5 < Json
    end
    $log = []
    class A
      def self.inherited(k)
      end
    end
    class B < A
      def self.inherited(k)
      end
    end
    class Watch
      def self.method_added(m)
        @names ||= []
      end
      def self.singleton_method_added(m)
      end
      private
    end
    class Watch2 < Watch
    end
    module Ext
      def self.extended(base)
      end
      def label = "label:" + name
    end
    class E
      extend Ext
    end
    class Order
    end
    p E.label, Watch2.name
  RUBY
].freeze
