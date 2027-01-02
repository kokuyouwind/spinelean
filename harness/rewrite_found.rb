# frozen_string_literal: true

# 書き換えに隠れていた誤りの、見つけたときの小さいプログラム（docs/decisions/2026-12-25-hidden-mistakes.md）。`#---` で区切る。
# harness/rewrite_mix_check.rb が、直したあとも CRuby と違う値にならないことを毎回確かめる。
REWRITE_FOUND = <<~'RUBY'.split(/^#---\n/).freeze
  c = Object.new
  def c.f = 1
  p Object.new, c
  #---
  class O; def message(a = 0) = 1; end
  begin; Object.new.zork; rescue => e; puts e.message; end
  #---
  o = Object.new
  o.instance_eval { @a = 5 }
  p o
  #---
  class O; def self.is_a?(*a) = 1; end
  def f(x) = x.is_a?(Integer)
  p f(O)
  #---
  class S; include Enumerable; def each; x = yield 2; p x; p((yield 3)); 8; end; end
  p S.new.each_slice(1).to_a
  #---
  class S; include Enumerable; def each; x = yield 2; p x; p((yield 3)); 8; end; end
  p S.new.each_cons(2).map { |x| 6 }
  #---
  class S; include Enumerable; def each; x = yield 2; p x; p((yield 3)); 8; end; end
  p S.new.each_cons(2).with_index.map { |x, i| 5 }
  #---
  def first = 5
  def t = [first, 3]
  class Array; def foo = t; end
  p [1,2].foo
  #---
  def upcase = 5
  def t = [upcase, 3]
  class Symbol; def foo = t; end
  p(:a.foo)
  #---
  def begin_ = 5
  def last(x) = 5
  def t = [last(1), 3]
  class Range; def foo = t; end
  p((1..3).foo)
  #---
  def last(x) = 5
  def t = [last(1), 3]
  class A < Array; def foo = t; end
  p A[7].foo
  #---
  class M < Numeric; attr_reader :c; def initialize(c) = @c = c; def <=>(o) = (p [@c, o.c]; @c <=> o.c); end
  a = M.new(1); b = M.new(2)
  x = [a, b]
  p x.min.c, x.max.c
  p [a, b].min.c, [a, b].max.c, [a,b].minmax.size
  #---
  def t(n, x) = (puts "t#{n}"; x)
  r2 = begin; [1].freeze << 2; rescue FrozenError => e; t(1, e).receiver; end
  p r2
  begin; 42.frob; rescue NoMethodError => e; p t(2, e).receiver; end
  p(begin; t(0, {a: 1}).nope; rescue NoMethodError => e; t(1, e).receiver.class; end)
  #---
  c = Object.new
  def c.hash = 5
  def c.eql?(o) = true
  h = { c => :ok }
  p h
  p Object.new
  p [Object.new], { a: Object.new }
  #---
  class O; def self.is_a?(*a) = 1; end
  p O.is_a?(Integer)
  #---
  class O; def self.include?(*a) = 1; end
  module M; end
  p O.include?(M)
  #---
  class S; include Enumerable; def each; x = yield 2; p x; p((yield 3)); 8; end; end
  p S.new.each_with_index.to_a
  #---
  class S; include Enumerable; def each; x = yield 2; p x; p((yield 3)); 8; end; end
  p S.new.each_slice(2).map { |x| 6 }
  #---
  class S; include Enumerable; def each; x = yield 2; p x; p((yield 3)); 8; end; end
  p S.new.each_with_index.map { |x, i| 5 }
  #---
  class S; include Enumerable; def each; return to_enum(:each) unless block_given?; x = yield 1; p x; yield 2; end; end
  p S.new.each_slice(1).to_a
  #---
  def t(x)
    yield(x)
    p 1
  rescue NoMethodError => e
    p [2, e.args]
  end
  z = (t(Object.new) { |x| x.any?(1) })
  p z
  #---
  def t(x) = (puts "t"; x)
  class A; def f = 1; end
  p((A.new.method(:f).super_method.bind(t(1)) rescue $!.message))
  p((A.instance_method(:f).bind(t(1)) rescue $!.class))
  #---
  def t(x) = (puts "t"; x)
  def u(x) = t(x)
  class R; def puts(x) = print("own ", x, "\n"); def go = u(3); end
  p R.new.go
  #---
  def last(x) = 5
  def t = [last(1), 3]
  module Enumerable; def foo = t; end
  p [7].foo
  #---
  def last(x) = 5
  def t = [1].map { last(1) }
  class Array; def foo = [1].map { t }; end
  p [7].foo
  #---
  class K; def initialize(a) = @a = a; def to_s = (p @a; "k"); end
  puts K.new(1), K.new(2)
  #---
  class Integer; def to_s = (p :x; "I"); end
  puts 1, 2
  #---
  class K; def initialize(a) = @a = a; def to_s = (p @a; "k"); end
  x = [K.new(1), K.new(2)]
  puts x
  #---
  class Money < Numeric
    attr_reader :cents
    def initialize(cents) = @cents = cents
    def <=>(other) = (x = (@cents <=> (other.is_a?(Money) ? other.cents : other)); p x; x)
    def -@ = Money.new(-@cents)
  end
  debt = Money.new(-250); fee = Money.new(30)
  p [fee, debt].min.cents
  p [debt, fee].min.cents, [debt, fee].max.cents, [fee, debt].max.cents
  #---
  c = Object.new
  h = { c => :ok }
  p h
  #---
  class K; def initialize = @a = 1; end
  k = K.new
  def k.f = 2
  p k, [k], k.f
  #---
  o = Object.new
  o.instance_variable_set(:@a, 1)
  p o
  #---
  class O; def self.kind_of?(*a) = 1; end
  p O.kind_of?(Integer)
  #---
  class O; def z(*a) = [:own, a.size]; alias method z; end
  p O.new.method(:f)
  m = 5.method(:+)
  p m.call(2), m.owner
  #---
  m = Mutex.new
  class O; def synchronize(a = 0, k: 3) = [:own, a, k]; end
  p O.new.synchronize { |a, b| [a, b] }, m.synchronize { m.locked? }, m.locked?
  #---
  class E < StandardError
    def initialize(m) = p(super(m))
  end
  E.new("a")
  #---
  def t(x) = (puts "t"; x)
  class R; def puts(x) = print("own ", x, "\n"); def go = t(3); end
  p R.new.go
  #---
  def last(x) = 5
  def t = [last(1), 3]
  p [7].instance_exec { t }
  #---
  def last(x) = 5
  def t = [last(1), 3]
  class Object; def foo = t; end
  p [7].foo
  #---
  def arity = 5
  def t = [arity, 3]
  class Proc; def foo = t; end
  p proc { |x| x }.foo
  #---
  def last(x) = 5
  define_method(:t) { last(1) }
  class Array; def foo = t; end
  p [7].foo
  #---
  class K; def initialize(a) = @a = a; def to_s = (p @a; "k"); end
  puts [K.new(1), K.new(2)]
  #---
  class Integer; def to_s = (p :x; "I"); end
  puts [1, 2]
  #---
  class K < Struct.new(:a); def to_s = (p a; "k"); end
  puts K.new(1), K.new(2)
  #---
  class K; def initialize(a) = @a = a; def to_s = h; def h = raise("z"); end
  begin; puts 1, K.new(2); rescue => e; p e.message; end
  #---
  class O; def self.nil?(*a) = 1; end
  p O.nil?
  #---
  p Object.new
  #---
  class O; def self.nil? = 1; end
  def f(x) = x.nil?
  p f(O), f(1)
  #---
  o = Object.new
  def o.x = @x = 3
  o.x
  p o
  #---
  class O; def z(*a) = [:own, a.size]; alias reduce z; end
  p O.new.reduce(:gcd), [4, 6].reduce(:gcd), [1, 2].inject(:lcm)
  #---
  class E < StandardError
    def initialize(m)
      x = super("a#{m}")
      p x.class
    end
  end
  puts E.new("a").message
  #---
  class S; include Enumerable; def each; x = yield 2; p x; p((yield 3)); 8; end; end
  p S.new.each_cons(2).to_a
  #---
  class S; include Enumerable; def each; x = yield 2; p x; p((yield 3)); 8; end; end
  p S.new.each_slice(2).with_index.to_a
  #---
  class O; def z(*a) = [:own, a.size]; alias super_method z; end
  class A; def initialize = 1; def f = 1; end
  class B < A; def f = 2; end
  p O.new.super_method, B.new.method(:f).super_method.call
  #---
  class O; def self.sum(*a) = [:cls, a.size]; end
  class Range; def each = yield(9); end
  p [O].map { |o| o.sum }, (1..3).sum
  #---
  def t(x) = (print "t"; x)
  class R; def print(x) = p(x); def go = t(3); end
  p R.new.go
  #---
  def last(x) = 5
  def t = [last(1), 3]
  module Kernel; def foo = t; end
  p [7].foo
  #---
  def zero? = 5
  def t = [zero?, 3]
  class Object; def foo = t; end
  p 1.foo
  #---
  class K; def initialize(a) = @a = a; def to_s = (p @a; "k"); end
  print K.new(1), K.new(2), "\n"
  #---
  class Integer; def to_s = (p :x; "I"); end
  print 1, 2
  #---
  a = [1, 2, 3, 4]
  p a.each.sum("") { |x| a.pop; x.to_s }, a
  p a.each_with_index.sum([]) { |x, i| [i] }, a.each_with_index.sum([]), a.each_slice(1).sum([]) { |x| x }
  #---
  module Twice
    def f(s) = s + "1"
    alias u f
    def f(s) = s + "2"
  end
  class K; extend Twice; end
  p K.f("a"), K.u("a")
  #---
  p Later rescue p $!.message
  class Later; def to_int = 1; end
  def pick(i) = [nil, "abc", [1]][i]
  3.times { |i| p(pick(i).insert(1, "a")) rescue p $!.class }
  #---
  def later = Later
  p later rescue p $!.message
  class Later < Array; def zz = size; end
  p Later.new([1]).zz
  #---
  def later = Later
  p later rescue p $!.message
  class Later < BasicObject; def zz = 1; end
  p Later.new.zz
  p Later.new.zzz rescue p $!.class
  #---
  class Integer; def <=>(o) = 7; end
  p [1, 2].each_cons(5).size
  #---
  class Holder
    def later = LATE
    def self.later = [1].map { LATE }
  end
  p((Holder.new.later rescue $!.message), (Holder.later rescue $!.message))
  LATE = 1
  p Holder.new.later, Holder.later
  #---
  class Base < Hash
    def []=(*args)
      puts "old1"
    end
    def []=(key, value)
      super(key, "base:#{value}")
    end
  end
  class W < Base
    alias_method :writer, :[]=
    def []=(key, value)
      writer(key.to_s, value)
    end
  end
  w = W.new
  w[:a] = 1
  p w
  #---
  class K
    def chunk = yield 1
  end
  def f
    [1].chunk { |x| yield x }.to_a
  end
  p f { |x| x }
  #---
  class W
    def  to_proc = proc { |x| x + 1 }
  end
  k = W.new
  begin
    p [1].map(&k)
  rescue TypeError => e
    p e.message
  end
  #---
  class C; def self.to_int = 2; end
  p Integer(C)
  #---
  puts "require_relative"
  class A
    def go = area
  end
  class B < A
    def area = 9
  end
  begin
    p B.new.go
  rescue NameError
    p :none
  end
  #---
  class M
    def merge(o = nil, **kw) = [o, kw]
  end
  def g(x) = x.merge(a: 1) {}
  p g(M.new)
  p g({b: 2})
  #---
  @x = 1
  def foo = @x
  class C
    def g = foo
    p new.g
    def foo = 2
  end
  p foo
  #---
  def f(a = 1) = a
  m = method(:f)
  a = m.to_proc
  b = m.to_proc
  p a == b
  p a == m, m == a, a == a, m == method(:f), a.eql?(b)
  #---
  class W
    def initialize(o) = @o = o
    def method_missing(m, x = 99, *a) = @o.send(m, *a)
    def respond_to_missing?(*) = true
  end
  w = W.new(1)
  begin; p w + 2; rescue ArgumentError => e; p e.message; end
  #---
  class W
    def initialize(o) = @o = o
    def method_missing(m, *a, &b) = @o.send(m, *a, &b)
    def respond_to_missing?(*) = true
  end
  xs = [nil, nil]
  xs.each { |a, b| p b; xs[1] = W.new([3, 4]) }
  #---
  class K
    def raise(klass, message) = :own
    def make = proc { break 1 }
  end
  begin
    p K.new.make.call
  rescue LocalJumpError
    p :caught
  end
  #---
  begin
    :zork.to_proc.call(1, puts(:argument))
  rescue NoMethodError => e
    puts e.class
  end
  #---
  $s = nil
  def keep(&b)
    $s ||= b
    begin; $s.call; p :no; rescue LocalJumpError; p :lje; end
    1
  end
  i = 0
  while i < 2
    p(keep { break 5 })
    i += 1
  end
  #---
  class C
    def self.to_int = nil
    def self.to_i = 3
  end
  p Integer(C)
  p Integer(C, exception: false)
  #---
  class V
    def +(n)
      block_given? ? yield + n : n
    end
  end
  class W
    def initialize; @o = V.new; end
    def method_missing(m, *a)
      @o.send(m, *a) { 9 }
    end
  end
  p W.new + 2
  #---
  class K
    def keep(&b) = @b = b
    alias tap keep
    def go = @b.call
  end
  def pr(&b) = b
  k = K.new
  x = pr { break 1 }
  begin
    x.call
  rescue LocalJumpError
    puts "one"
  end
  k.tap { break 5 }
  begin
    k.go
  rescue LocalJumpError
    puts "two"
  end
  #---
  class K
    def keep = @b = proc { yield }
    def go = @b.call
  end
  def pr(&b) = b
  k = K.new
  x = pr { break 1 }
  begin
    x.call
  rescue LocalJumpError
    puts "one"
  end
  k.keep { break 5 }
  begin
    k.go
  rescue LocalJumpError
    puts "two"
  end
  #---
  class V
    def +(n)
      block_given? ? yield + n : n
    end
    def [](n)
      block_given? ? yield + n : n
    end
  end
  class W
    def initialize
      @o = V.new
    end
    def method_missing(m, *a, &b)
      @o.send(m, *a, &b)
    end
  end
  p W.new.+(2) { 9 }
  p W.new.[](2) { 9 }
  p W.new + 2
  #---
  def f(a, p: proc { return a })
    p.call
    5
  end
  begin
    p f(3)
  rescue LocalJumpError
    p :caught
  end
  #---
  def f(x) = x
  p method(:f).source_location[1]
  #---
  class K
    def with_index
      [7].each
    end
  end
  def g(f) = K.new.with_index.map(&f)
  f = ->(k, v) { [k, v] }
  begin
    p g(f)
  rescue ArgumentError => e
    puts e.message
  end
  #---
  def g(x) = x

  def f(x) = x
  p method(:f).to_proc.source_location
  #---
  def f(a = 1)
    a
  end
  v = method(:f).to_proc
  p v.to_proc == v
  p method(:f).to_proc == v
  p v.to_proc.call(3)
  #---
  class W
    def self.to_s
      puts 99
      "W"
    end
    def method_missing(*) = [1]
  end
  p [W.new].flatten
  #---
  class W
    def initialize
      @o = "abcd"
    end
    def method_missing(m, *a)
      @o.send(m, *a)
    end
  end
  p W.new[*[1, 2]]
  #---
  class W
    def method_missing(*) = [3, 4]
  end
  def add(xs)
    xs.push(W.new)
    nil
  end
  xs = [[1, 2]]
  xs.find(add(xs)) { |a, b| p b; b != 2 }
  #---
  def f(a, (b, c), d) = b
  p method(:f).source_location, method(:f)
  #---
  class W
    def method_missing(*) = [3, 4]
  end
  xs = [[1, 2]]
  ys = xs
  ys << W.new
  xs.each { |a, b| p b }
  #---
  class W
    def method_missing(*) = [3, 4]
  end
  def add(xs)
    xs << W.new
  end
  xs = [[1, 2]]
  add(xs)
  xs.each { |a, b| p b }
  #---
  class W
    def method_missing(*) = [3, 4]
  end
  class K
    def initialize(xs)
      @xs = xs
    end
    def go
      @xs << W.new
    end
  end
  xs = []
  K.new(xs).go
  p xs.flatten
  #---
  class W
    def method_missing(*) = [3, 4]
  end
  xs = [[]]
  xs[0] << W.new
  xs.each { |x| x.each { |a, b| p b } }
  #---
  class W
    def method_missing(*) = [3, 4]
  end
  xs = [[]]
  xs.each { |x| x << W.new }
  p xs.flatten
  #---
  class W
    def method_missing(*) = [3, 4]
  end
  def go
    xs = []
    yield xs
    p xs.flatten
  end
  go { |x| x << W.new }
  #---
  class W
    def method_missing(*) = [3, 4]
  end
  xs = [1]
  ys = xs
  ys.map! { W.new }
  p xs.flatten
  #---
  class W
    def method_missing(*) = [3, 4]
  end
  xs = [1]
  ys = xs
  ys[0], b = W.new, 2
  p xs.flatten
  #---
  Comparable__sr_v = 1
  puts Comparable__sr_v
  #---
  def item
    Struct.new(:a).new(1)
  end
  box = Struct.new(:name).new(item)
  p item == box.name
  #---
  def show(x)
    p x
  end
  k = Struct.new(:a)
  show(k.new(1))
  #---
  k = Data.define
  p k.new
  j = Struct.new(:a)
  p j.new(1)
  #---
  $k = Struct.new(:a)
  class Factory
    def self.new = $k
  end
  K = Factory.new
  p $k.name
  #---
  k = Struct.new(:a)
  xs = [1, [2]]
  print xs
  print "\n"
  p k.new(1).a
  #---
  class Sink
    def write(v)
      p v
    end
  end
  k = Struct.new(:a)
  x = 1
  Sink.new.write(x)
  p k.new(2).a
  #---
  s = +"abc"
  begin
    IO::Buffer.for(s) { |b| (s).setbyte(0, 90); p b.get_string }
  rescue RuntimeError => e
    p e.class
  end
  #---
  module M
  end
  v = M
  begin
    eval("1")
  rescue
  end
  p v
  class C < M
  end
  puts "ok"
  #---
  module M
  end
  v = M
  class C < M
  end
  puts "ok"
  #---
  module M
  end
  v = M
  begin
    raise "for class M"
  rescue => e
    puts e.message
  end
  p v
  #---
  S = Struct.new(*{ a: puts(:side) }.keys)
  p S.new(1).a
  #---
  ks = %w[a]
  def chg(s)
    s.replace("b")
  end
  chg(*ks)
  S = Struct.new(*ks.map(&:to_sym))
  p S.members
  #---
  k = Data.define
  p k.new
  puts "#{k.new}"
  #---
  S = Struct.new(*{ a: 1 }.keys)
  p S.new(1)
  #---
  #---
  t = Time.at(0).getlocal("+09:00")
  puts t, t.gmtime
  #---
  def add(a) = a.push(2)
  a = [1]
  puts a.size, add(a).size, a.size
  p a, a.push(3), a
  #---
  S2 = Struct.new(:a, :b)
  s = S2.new(1, 2)
  i = [0, 1]
  begin; s[*i] = 5; rescue => e; puts e.class, e.message; end
  #---
  o = [1, :a, "b"]
  p o.map(&:class)
  class Object; def zz = 1; end
  p o.map(&:class).map(&:name)
  #---
  class K < Array; def zz = 1; end
  o = K.new([1])
  case o when o.class then puts 1 else puts 2 end
  k = o.class
  p k === o
  #---
  require "ostruct"
  o = OpenStruct.new(a: 1)
  begin; "a" + o; rescue => e; puts e.class, e.message; end
  begin; Float(o); rescue => e; puts e.class, e.message; end
  #---
  begin; Integer(ENV); rescue => e; puts e.class; end
  begin; "a" + ENV; rescue => e; puts e.class, e.message; end
  #---
  m = 1.method(:+)
  begin; "a" + m; rescue => e; puts e.class, e.message; end
  #---
  def fold(list, &rule) = list.inject(&rule)
  p fold([1, 2, 3], &:+), fold([[1], [2]], &:concat)
  class Own
    def inject(a = 0) = [:own, a]
  end
  class Sub < Own; end
  p Own.new.inject, fold(Sub.new, &:+), fold([4, 5], &:+)
  #---
  s = +"d"
  Dir.mkdir("d")
  d = Dir.new(s)
  s.replace("other")
  p d.path
  d.path.replace("x")
  p d.path
  #---
  Dir.mkdir("d")
  Dir.chdir("d") do
    File.write("a", "A")
    p File.exist?(File.join(Dir.pwd, "a"))
    p File.read("#{Dir.pwd}/a")
  end
  #---
  Dir.mkdir("d")
  Dir.chdir("d") { p File.expand_path("a").start_with?("/d") }
  #---
  File.write("a", "A")
  File.chmod(0, "a")
  p File.read("a")
  #---
  File.write("a", "A", perm: 0)
  p File.read("a")
  #---
  File.open("a", "w", 0o600) { |f| f.write("q") }
  p File.read("a")
  File.chmod(0o400, "a")
  p File.read("a")
  #---
  def item
    Struct.new(:a).new(1)
  end
  p({ item => 1, item => 2 }.size)
  #---
  $k = Struct.new(:a)
  K = 1.then { $k }
  p $k.name
  #---
  File.write("a", "A")
  begin
    p FileTest.ftype("a")
  rescue NoMethodError => e
    p e.class
  end
  #---
  require "tmpdir"
  begin
    Dir.glob("*", sort: Dir.tmpdir)
  rescue ArgumentError => e
    puts e.message.size > 2000
    puts e.message
  end
  #---
  $s = +"abc"
  class C; def initialize; $s.setbyte(0, 90); end; end
  begin
    IO::Buffer.for($s) { |b| C.new; p b.get_string }
  rescue => e
    p e.class
  end
  #---
  s = +"abc"
  begin
    IO::Buffer.for(s) { |b| s.public_send(:setbyte, 0, 90); p b.get_string }
  rescue => e
    p e.class
  end
  #---
  module M
    def self.size = self
  end
  v = M
  p M.size < Object
  #---
  module M; end
  begin
    raise "x"
  rescue => e
    e = M
    p e.class
  end
  #---
  puts :start
  class A
    def map
      yield 1, 2
    end
  end
  class B < A; end
  class C < B; end
  f = proc { |x = 0| p x }
  C.new.map(&f)
  #---
  ks = %w[a]
  ks.count { |s| s.replace("b"); true }
  S = Struct.new(*ks.map(&:to_sym))
  p S.members
  #---
  p defined?(__FILE__ == $0)
  #---
  require "socket"
  Dir.mkdir("d")
  s = UNIXServer.new("d/s")
  File.chmod(0600, "d/s")
  p 1
  #---
  require "socket"
  Dir.mkdir("d")
  s = UNIXServer.new("d/s")
  File.delete("d/s")
  File.chmod(0700, "d")
  p 1
  #---
  require "socket"
  Dir.mkdir("d")
  s = UNIXServer.new("d/s")
  File.chmod(0o600, "d/s")
  p File.read("d/s")
  #---
  Dir.mkdir("d")
  begin
    p FileTest::SEPARATOR
  rescue NameError => e
    p e.class
  end
  #---
  $s = +"abc"
  class C; def self.new = $s.setbyte(0, 90); end
  begin
    IO::Buffer.for($s) { |b| C.new; p b.get_string }
  rescue => e
    p e.class
  end
  #---
  IO::Buffer.for(+"abc") { |b| p :clear; p b.get_string }
  #---
  module M; end
  v = M
  class Box
    def size = self
    def class = (puts "asked"; 1)
    def <(o) = 2
  end
  p v.name, Box.new.size < 3
  #---
  puts :start
  module M
    class C
      def map = yield(1, 2)
    end
  end
  class C
    def map(&b) = [[3, 4]].map(&b)
  end
  f = proc { |x = 0| p x }
  M::C.new.map(&f)
  C.new.map(&f)
  #---
  begin
    class A < B; end
  rescue NameError => e
    p e.class
  end
  class B < A; end if false
  k = RuntimeError
  begin
    raise k, "m"
  rescue => e
    p e.class
  end
  #---
  E = RuntimeError
  class C < E; end
  [C].each do |k|
    begin
      raise k, "m"
    rescue => e
      p e.class
    end
  end
  #---
  class A
    KEYS = %i[a]
  end
  begin
    S = Struct.new(*KEYS)
  rescue NameError
    puts "missing"
  end
  #---
  class A
    KEYS = %i[a]
    S = Struct.new(*KEYS)
  end
  T = Struct.new(*A::KEYS)
  p A::S.new(1).a, T.new(2).a
  #---
  class C
    def +(s)
      s.replace("b")
      self
    end
  end
  ks = %w[a]
  ks.sum(C.new)
  S = Struct.new(*ks.map(&:to_sym))
  p S.members
  #---
  Dir.mkdir("d")
  File.write("d/a", "A")
  File.chmod(0, "d")
  p File.read("d/a")
  #---
  Dir.mkdir("d")
  File.chmod(0o700, "d")
  File.write("d/a", "A")
  p File.read("d/a"), Dir.children("d"), File.exist?("d/b")
  File.chmod(0o755, "d")
  p File.stat("d").directory?
  #---
  Dir.mkdir("d", 0)
  p Dir.exist?("d")
  File.chmod(0o500, "d")
  p Dir.exist?("d")
  p Dir.children("d")
  #---
  Dir.mkdir("d")
  Dir.mkdir("t")
  File.write("t/f", "x")
  File.symlink("../t/f", "d/l")
  File.chmod(0, "d")
  p File.read("d/l")
  #---
  require "tmpdir"
  Dir.mktmpdir do |d|
    Dir.mkdir("#{d}/sub")
    File.write("#{d}/sub/f", "x")
    File.chmod(0, "#{d}/sub")
  end
  puts "done"
  #---
  Dir.mkdir("d")
  File.chmod(0, "d")
  Dir.rmdir("d")
  p Dir.exist?("d")
  #---
  Dir.mkdir("d")
  File.chmod(0, "d")
  Dir.chdir("d") { p 1 }
  #---
  class V
    def |(other)
      puts "positional"
      0
    end
  end
  module K
    A = V.new
    B = V.new
  end
  Dir.mkdir("d")
  p Dir.glob("*", K::A | K::B, flags: 0, base: "d")
  #---
  s = +"abc"
  IO::Buffer.for(s) do |b|
    m = :setbyte
    begin
      s.method(m).call(0, 90)
    rescue => e
      p e.class
    end
    p b.get_string
  end
  #---
  module M
    KEYS = [:a]
    private_constant :KEYS
  end
  begin
    S = Struct.new(*M::KEYS)
  rescue NameError
    puts :missing
  end
  #---
  class Mutator
    def to_ary = []
    def ==(xs)
      xs[0] = :b
      true
    end
  end
  ks = [:a]
  ks == Mutator.new
  S = Struct.new(*ks)
  p S.members
  #---
  class Doubler
    attr_reader :to_proc
    def initialize = @to_proc = proc { |x| x * 2 }
  end
  [Doubler.new, :to_s].each { |o| p(([1].map(&o) rescue $!.class)) }
  #---
  class Tag
    def kw(a: 1, b:) = nil
  end
  t = Tag.new
  p t.method(:kw).to_proc.parameters
  p t.method(:kw).to_proc.parameters(lambda: true)
  p 1.method(:+).to_proc.parameters(lambda: false)
  #---
  @cell = Class.new { attr_accessor :b }.new
  def @cell.b=(x)
    :v
  end
  @cell.b = false
  p(@cell.b ||= 20)
  p @cell.b
  #---
  ks = %w[a]
  ks.first.to_s.replace("b")
  S = Struct.new(*ks.map(&:to_sym))
  p S.members
  #---
  ks = %w[a]
  def chg(s) = s.replace("b")
  chg(*ks.reverse)
  S = Struct.new(*ks.map(&:to_sym))
  p S.members
  #---
  ks = %w[a]
  class X
    def to_str = "x"
    def ==(s)
      s.replace("b")
      true
    end
  end
  ks.count(X.new)
  S = Struct.new(*ks.map(&:to_sym))
  p S.members
  #---
  ks = %w[a].freeze
  2.times do
    p Struct.new(*ks.map(&:to_sym)).members
    ks.first.replace("b")
  end
  #---
  KEYS = %w[a b].freeze
  S = Struct.new(*KEYS.map(&:to_sym))
  KEYS.each { |k| puts k }
  p S.members
  #---
  p IO::Buffer.respond_to?(:for), IO::Buffer.respond_to?(:string)
  #---
  $s = +"abc"
  begin
    IO::Buffer.for($s) { $s <<= "d" }
  rescue RuntimeError => e
    puts e.class
  end
  p $s
  #---
  s = +"abc"
  begin
    IO::Buffer.for(s) do |outer|
      IO::Buffer.for(s) { |inner| p inner.get_string }
    end
  rescue RuntimeError => e
    puts e.class
  end
  #---
  b = IO::Buffer.new(4)
  p b.instance_variable_defined?(:@memory)
  #---
  require "tmpdir"
  Dir.mktmpdir { |d| p File.basename(d).start_with?("d") }
  #---
  require "tmpdir"
  Dir.mktmpdir { |d| puts d.delete_prefix(Dir.tmpdir).size > 4 }
  #---
  require "tmpdir"
  Dir.mktmpdir do |d|
    File.write("#{d}/b", "x")
    File.write("#{d}/a", "y")
    puts Dir.glob("#{d}/*").sort.map { |f| File.basename(f) }
    p Dir.glob("#{d}/a") == ["#{d}/a"]
  end
  #---
  Dir.mkdir("d")
  File.write("d/a", "x")
  p File.stat("d/a").size
  p File.read(File::NULL)
  #---
  class C
    def ==(x) = :ok
  end
  Dir.mkdir("d")
  p(C.new == Dir.pwd)
  #---
  begin
    p(__FILE__.==($0, &raise("boom")))
  rescue RuntimeError => e
    puts e.message
  end
  p(__FILE__ == $0)
  #---
  class Up; attr_reader :n; end
  class Level < Up; end
  puts "x"
  class Up; include Comparable; def initialize(n) = @n = n; def <=>(o) = o.is_a?(Integer) ? n <=> o : nil; end
  l = Level.new(2)
  p l == 2, 2 == l, l > 1
  #---
  def sink(a, b) = 1
  def wrapper(xs, &b); b = 1; sink(*xs, &b); end
  begin; wrapper([]) {}; rescue TypeError, ArgumentError => e; p e.class, e.message; end
  #---
  require "date"
  p Date.valid_ordinal?(1699, -1, 2341977), Date.ordinal(1699, -1, 2341977).to_s
  #---
  b = 1
  p [65].pack("C", &b)
  #---
  def __sr_marshal_leaf(x) = 7
  p __sr_marshal_leaf(1)
  #---
  class P; attr_accessor :a; def self.allocate; puts "alloc"; super; end; end
  x = P.new; x.a = 3
  p Marshal.load(Marshal.dump(x)).a
  #---
  if require "stringio"; puts :loaded; end
  require "stringio"
  p StringIO.new("x").read
  #---
  p(require "time")
  p Date.new(2026, 1, 1).to_s
  #---
  require "time"
  p Date.new(2026, 1, 1).to_s
  #---
  class C; NAMES = ["aa"].freeze; NAMES[0].replace("bb"); attr_reader(*NAMES); end
  p C.new.bb
  #---
  class C; def ==(o) = (puts "eq"; true); end
  begin; format("%c", C.new); rescue TypeError => e; puts e.message; end
  #---
  class Counter
    def bump = 1
  end
  class Foo
    def corner = bump
  end
  begin
    Foo.new.corner
  rescue NameError => e
    puts e.class
  end
  class Foo
    def bump = 1
  end
  p Foo.new.corner
  #---
  class Outer; end
  class Outer::Inner; end
  def t(x) = x
  m = Outer::Inner
  p m.name.equal?(t(Outer::Inner.name))
  p m.name.equal?(t(m.name))
  #---
  Point = Struct.new(:x, :y)
  p Point.new(3, 4).to_h { |k, *r| [k, r] }
  def f(s) = s
  puts f(+"abc")
  def g(lo, hi, m) = (lo..hi).each_with_index.filter_map { |x, i| raise IndexError if i >= m; x + i if x % 2 == 0 }
  p g(1, 4, 9)
  #---
  def limit = 5
  p defined?(limit = 1)
  p limit
  #---
  class E
    def take(&b) = b ? [:own, b.call(5)] : :none
  end
  class F < E
    def take(&b) = [:f, super]
  end
  p(F.new.take { |x| x + 2 })
  class E
    def take(k) = k
  end
  p E.new.take(3)
  #---
  module Cut
    def self.included(base) = base.class_eval { def cut = price - 1 }
  end
  class Item
    include Cut
    attr_reader :price
    def initialize(price) = @price = price
  end
  p Item.new(5).cut
  def price(n) = n * 100
  p price(3)
  #---
  class Money < Numeric
    attr_reader :cents
    def initialize(cents) = @cents = cents
    def <=>(other) = (puts "#{cents} <=> #{other.cents}"; cents <=> other.cents)
  end
  a, b = Money.new(1), Money.new(2)
  p (([a, b]).max).cents, [a, b].max.cents
  #---
  class NilClass
    def nil? = size
  end
  r = Random.new(3)
  p r.rand(5) == Random.new(3).rand(5)
  #---
  x = 5.0e-324
  puts "%f|%.0f|%+f|%012f|%.2f" % [x, x, -x, x, 1542.448764181419]
  #---
  def pass(o, m, *a, &b) = o.public_send(m, *a, &b)
  p pass([3], "e" + "ach_with_index") { |x, i| p [x, i] }
  p pass([3], "e" + "ach_with_index", 1).class
  #---
  class Tint
    def to_hash = { color: 1 }
  end
  class Watch
    def update(name, value) = p([name, value])
  end
  def tell(o, *xs) = o.update(*xs)
  tell(Watch.new, :a, 2)
  p tell({ size: 3 }, { b: 4 }, Tint.new)
  #---
  S = Struct.new(:a, :b) do
    def tag(o) = o.instance_variable_get(:@t)
  end
  class T < S
    def initialize(a) = super(a, 2)
  end
  s = T.new(1)
  x = "q"
  p x.instance_variable_get(:@t)
  p s.tag(x)
  #---
  def f(r, &b) = r.count(&b)
  p f(Enumerator.new { |y| y.yield 1, 2 }) { |x, y| p [x, y]; 3 }
  #---
  def gen; yield 1, 2; end
  def f(r, &b) = r.count(&b)
  p f(to_enum(:gen)) { |x, y| p [x, y]; 3 }
  #---
  def f(r, &b) = r.count(&b)
  f({ a: 1 }.select) { |x, y| p [x, y] }
  #---
  class C
    V = 2
    module A
      class ::D
        def m8 = C::V
      end
    end
    module C
      V = 12
    end
  end
  class C
    V = 18
  end
  p D.new.m8
  #---
  class P
    module C
      V = 5
    end
  end
  class C
    V = 1
    V = 2
  end
  class Q < P
    def m = C::V
  end
  p Q.new.m
  #---
  module A
    class B; end
    module C
      V = 3
    end
  end
  module C
    V = 1
    V = 2
  end
  class A::B
    def m = C::V
  end
  p A::B.new.m
  #---
  class B
    @@n = 1
    def b = @@n
  end
  module M
    class B
      @@n = 7
      def b = @@n
    end
    class ::D < B
      def d = @@n
    end
  end
  p D.new.d, D.new.b, B.new.b
  #---
  def sz(en)
    en.size
  rescue TypeError => ex
    ex.message
  end
  p sz((1.5..5).reverse_each), sz((1..).reverse_each)
  e = Enumerator.new { |y| y << 1 }
  p sz(e)
  f = Fiber.new { loop { e.first; Fiber.yield(1) } }
  p f.resume
  begin
    (1.5..5).each.next
  rescue TypeError => ex
    p ex.message
  end
  #---
  r = (:a..:c)
  p r.each.size, r.reverse_each.size
  q = (:a..)
  p q.each.size, q.each.next
  p q.reverse_each.size
  #---
  class Weight
    include Comparable
    attr_reader :grams
    def initialize(grams) = @grams = grams
    def <=>(other) = grams <=> other.grams
    def inspect = "W"
  end
  box = Weight.new(1)
  begin
    box.zork(1, 2)
  rescue NoMethodError => e
    p e.args, e.receiver
  end
  #---
  class A
    module ::B
      def self.m1 = B::K
      K = 3
    end
  end
  p B.m1
  class ::A
    module B
      V = 7
    end
  end
  begin
    p B.m1
  rescue NameError
    puts "none"
  end
  #---
  module M
    K = 1
  end
  class Z
    K = 5
  end
  class A
    M = Z
    def m = M::K
  end
  p A.new.m
  #---
  class M
    def hi = 1
  end
  class Z
    def hi = 5
  end
  class A
    M = Z
    def m = M.new.hi
  end
  p A.new.m
  #---
  class M < StandardError
  end
  class Z < StandardError
  end
  class A
    M = Z
    def m
      raise Z
    rescue M
      p 5
    end
  end
  A.new.m
  #---
  def area(r)
    r
  end
  class Shape
    def area = 0
  end
  class Line < Shape
    undef area
  end
  begin
    Line.new.area
  rescue NoMethodError => e
    puts e.message
  end
  #---
  words = ["c", "a", "d"]
  w = "a"
  p words[words.index(w)], "a-b".byterindex(/(a|b)/, 2), $1
  #---
  class Rules
    def initialize = @table = {}
    def rule(name, &body)
      @table[name] = body
    end
    def run(name, *values) = @table[name].call(*values)
  end
  rules = Rules.new
  rules.rule(:price) { |a, b = 10| [a, b] }
  p rules.run(:price, 3), rules.run(:price, 3, 5)
  class String
    def run(a) = yield(a)
  end
  p "a".run(1) { |x| x }
  #---
  S = Struct.new(:a, :b)
  def seek(e, &b) = e.find(&b)
  p seek(S.new(1, 2).each_pair, &->(k, v) { v == 2 })
  #---
  S = Struct.new(:a, :b)
  def turn(e, f) = e.map(&f)
  p turn(S.new(1, 2).each_pair, ->(k, v) { [v, k] })
  #---
  class One < Array
    def ==(o) = o == 1
    def include?(x) = :own
    def index(x) = super
  end
  def ask(xs, x) = xs.include?(x)
  x = One[3]
  p ask([x, 5], One.new), ask(x, 3), [x, 5].include?(One.new), [5, x].index(One.new), x.index(4)
  #---
  class Stamp < Time
  end
  module G
    class R
    end
  end
  k = Stamp.at(5) + 1
  puts k.class
  p [Time, G::R].map(&:name)
  #---
  module M
    def inspect = "m"
  end
  class L
    def inspect = "l"
  end
  class L
    include M
  end
  class K
    include M
  end
  class D < K
  end
  p L.new, K.new, D.new
  class D
    def inspect = "d"
  end
  p K.new, D.new
  class K
    def inspect = "k"
  end
  p K.new, D.new
  #---
  S = Struct.new(:a)
  S.new(1).each_pair
  def make
    puts "make"
    {a: 1}
  end
  f = proc { |k, v| v == 1 }
  p make.map(&->(k, v) { [k, v] }).find(&f)
  #---
  class A < String
    def ==(o) = false
    def index(x)
      super(/a/)
      !$~.nil?
    end
  end
  p A.new("abc").index(1)
  #---
  class Stamp < Time
  end
  module G
    class R
    end
  end
  begin
    raise "Time_:sr_v"
  rescue => e
    puts e.message, Stamp.at(1).class, G::R
  end
  #---
  class Basket
    def initialize(v) = @v = v
    def initialize_copy(o = nil) = @v
  end
  basket = Basket.new(3)
  begin
    p basket.dup.initialize_copy
  rescue NoMethodError => e
    puts e.message
  end
  #---
  class Own__
    define_method(:min_by) { |a = 0, b = 1| [:own, a] }
    def select(a = 0) = [:own, a]
  end
  class Pairs
    include Enumerable
    def each
      yield 1, 2
      yield 3, 4
    end
  end
  p Pairs.new.min_by(1, &->() { 5 }), Pairs.new.select(&->(a, b) { a > 1 }), Own__.new.min_by(2)
  #---
  class P
    def f = 5
    def g = 6
  end
  class A < P
    undef f, g
    def f = 8
    remove_method :f
  end
  p A.new.f
  begin
    A.new.g
  rescue NoMethodError => e
    puts e.message
  end
  #---
  class P
    def f = 5
  end
  class A < P
    def f = 0
    remove_method :f
    remove_method :f
  end
  p A.new.f
  #---
  class Own__
    def select!(a = 0) = [:own, a]
  end
  stock = { a: 1, b: 2 }
  p stock.select!.each { |*pair| pair.last > 1 }, stock
  #---
  class Own__
    def reject(a = 0) = [:own, a]
  end
  p({ a: 1, b: 2 }.reject.map { |a, b = 9| b > 1 })
  #---
  class S
    include Enumerable
    def each
      yield 4
      yield 5
    end
    def method_missing(m, *a)
      return super unless m == :zap
      7
    end
  end
  class B
    def method_missing(m, *a) = m
  end
  p B.new.size, S.new.zap, S.new.each_slice(2).to_a, S.new.each_cons(1).to_a
  #---
  class AppError < StandardError
    attr_reader :notes
    def noted(text)
      @notes = [*@notes, text]
      self
    end
  end
  class Hash
    def mark(v) = (@mark = v)
    def marked = @mark
  end
  e = AppError.new("a").noted(1).noted(2)
  h = { a: 1 }
  h.mark(3)
  p e.notes, e.message, h.marked, h.merge({ b: 2 }).marked
  #---
  def ask
    yield
  rescue LocalJumpError => e
    p e.message
  end
  h = Hash.new { |_, k| k == :z ? (break :gone) : k }
  ask { h[:z] }
  class Shouted < StandardError
    def self.new(message) = super("#{message}!")
  end
  p Shouted.new("a").message
  #---
  module Mo; end
  class Kept; def v = 3; end
  Made = [Kept].first
  p Made.new.v
  Held = [Mo].first
  begin
    p Held.new
  rescue NoMethodError => e
    p e.message
  end
  #---
  def m1(&b) = [yield(1, 2), yield(5)]
  x = 1
  p(m1 { |*x| x })
  p x
  p(m1 { |(a, (b, c)), d = 10, e = a, *r| [a, b, c, d, e, r] })
  #---
  module M
    def g = 2
  end
  class P; end
  class C < P
    def g = 5
    puts "x"
    remove_method :g
  end
  begin
    p C.new.g
  rescue NoMethodError => e
    puts e.message
  end
  class C
    include M
  end
  p C.new.g
RUBY
abort "rewrite_found.rb: `#---` の行の字下げがそろっていない" if REWRITE_FOUND.any? { _1.match?(/^\s*#---$/) }
