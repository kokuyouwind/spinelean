# frozen_string_literal: true

# 組み込みのメソッドが、ブロックと lambda に値を渡すときの渡し方（docs/decisions/2026-12-28-block-delivery.md）のランダムな差分テスト。
#
# 受け手（配列・Hash・Range・値を1つか2つ渡す Enumerable・Enumerator・Struct）、メソッド、引数の形、渡し方（じかに書いた lambda、変数、
# メソッドの `&b`、定数、メソッドの返す値、ただのブロック）を組み合わせて、CRuby と意味論の出力を比べる。Spinel は CRuby と違う形があるので比べない。
#
#   $CRUBY harness/block_delivery_check.rb [--seed N] [--count N] [--all] [--form NAME]

require "etc"
require "optparse"
require_relative "runners"
require_relative "rewrite_output"

opts = { seed: 1, count: 600, all: false, form: nil }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
  o.on("--all", "組み合わせを全部流す（約9万通り、数分）") { opts[:all] = true }
  o.on("--form NAME", "渡し方を1つに絞る") { opts[:form] = _1.to_sym }
end.parse!

module DeliveryProgram
  ONE = "class E\n  include Enumerable\n  def each\n    yield 1\n    yield 2\n    self\n  end\nend\n"
  TWO = "class E\n  include Enumerable\n  def each\n    yield 1, 2\n    yield 3, 4\n    self\n  end\nend\n"
  STRUCT = "S = Struct.new(:a, :b)\n"
  # 受け手の式と、要る定義
  RECEIVERS = {
    "[5, 6]" => "", "[[1, 2], [3, 4]]" => "", "{a: 1, b: 2}" => "", "(5..6)" => "", "E.new" => [ONE, TWO], "S.new([1, 2], [3, 4])" => STRUCT, "2.times" => "",
    "[5, 6].each_with_index" => "", "[5, 6].each_with_object(:m)" => "", "[5, 6].map.with_index" => "", "[5, 6, 7].each_slice(2)" => "", "[5, 6, 7].each_cons(2)" => "",
    "{a: 1, b: 2}.each" => "", "{a: 1}.select" => "", "S.new(1, 2).each_pair" => STRUCT
  }.freeze
  CALLS = ["each", "map", "flat_map", "filter_map", "select", "filter", "reject", "find", "find_index", "any?", "all?", "none?", "one?", "count", "sum", "group_by", "partition",
           "min_by", "max_by", "minmax_by", "sort_by", "take_while", "drop_while", "each_entry", "uniq", "to_h", "each_with_index", "inject", "each_slice(2)", "each_cons(1)",
           "zip([7, 8])", "tally_by", "each_with_object(:q)", "to_set", "reverse_each", "cycle(1)", "grep(Object)", "min_by(1)", "max_by(1)", "delete_if", "each_pair", "with_index",
           "find_all", "collect", "detect"].freeze
  SHAPES = { "" => "0", "x" => "x", "x, y" => "[x, y]", "x, y, z" => "[x, y, z]", "x, y = 9" => "[x, y]", "x = 9" => "x", "x = 8, y = 9" => "[x, y]", "*r" => "r",
             "x, *r" => "[x, r]", "x, y, *r" => "[x, y, r]", "(x, y)" => "[x, y]", "(x, y), z" => "[x, y, z]",
             "_1" => "_1", "_1, _2" => "[_1, _2]" }.freeze
  FORMS = %i[lambda word variable argument block proc handed constant made].freeze

  # 同じに動くか、対象外で止まるか、読めないはずの、決まったプログラム（書き換えた文面も CRuby で比べる）
  EDGES = [
    <<~'RUBY',
      class A
        def bar = 1
      end
      def f(a, k) = a&.foo(&k)
      p f(nil, 42)
      begin
        f(A.new, nil)
      rescue NoMethodError => e
        p e.message
      end
      begin
        f(A.new, 42)
      rescue TypeError => e
        p e.message
      end
    RUBY
    <<~'RUBY',
      class Symbol
        def to_proc
          ->(o, **k) { 77 }
        end
      end
      class C
        def f(k:) = k
      end
      q = :f.to_proc
      p q.call(C.new, k: 2)
    RUBY
    <<~'RUBY',
      :foo.to_proc
      class C
        def is_a?(x); puts "extra"; false; end
        def call(k:) = k
      end
      p C.new.call(k: 2)
      c = C.new
      p c.call(k: 3)
    RUBY
    <<~'RUBY',
      class R
        def is_a?(x); puts "extra"; false; end
        def select(&b) = [b.call(1, 2)]
        def map(&b) = b.call(3, 4)
      end
      l = ->(x, y = 9) { [x, y] }
      def go(r, b) = r.select(&b)
      def gm(r, &b) = r.map(&b)
      p go(R.new, l)
      p gm(R.new, &->(a, b, *c) { [a, b, c] })
      p go([[1, 2]].each_with_index.to_a, ->(x) { true })
    RUBY
    <<~'RUBY',
      :foo.to_proc
      class B < BasicObject
        def call(k:) = k
        def select(&b) = b.call(1)
      end
      p B.new.call(k: 2)
      l = ->(x, y = 9) { [x, y] }
      r = B.new
      p r.select(&l)
    RUBY
    <<~'RUBY',
      def raise(*a) = p(:mine)
      def f(&b) = b.lambda?
      begin
        f
      rescue NoMethodError => e
        p e.message
      end
      begin
        Hash.new(&->(x) { x })
      rescue TypeError => e
        p e.message
      end
    RUBY
    <<~'RUBY',
      def f(&b)
        b.lambda?(puts("argument"))
      end
      begin
        f
      rescue => e
        p e.class
      end
    RUBY
    <<~'RUBY',
      begin
        p [1, 2].each_with_index.select(&lambda(puts(:effect)) { |x = 9| true })
      rescue ArgumentError
        puts :bad_args
      end
    RUBY
    <<~'RUBY',
      class Array
        def replace(v)
          puts :replace_called
          self
        end
      end
      [1, 2].each_slice(2) { |x = 0| puts :ok }
    RUBY
    <<~'RUBY',
      class C
        def f(k:) = k
      end
      q = :f.to_proc if false
      begin
        p q.call(C.new, k: 2)
      rescue => e
        p e.class
      end
    RUBY
    <<~'RUBY',
      r = [1, 2].each_with_index if false
      begin
        p r.select(&->(x, y = 9) { true })
      rescue NoMethodError => e
        p e.class
      end
    RUBY
    <<~'RUBY',
      # frozen_string_literal: false
      class String
        def +@
          puts "plus"
          self
        end
      end
      s = 'a'
      p +s
    RUBY
    <<~'RUBY',
      def make = ->(x, y = 9) { p [x, y]; true }
      p [5, 6].each_with_index.select(&make)
      L = ->(x, y = 9) { p [x, y]; true }
      p [5, 6].each_with_index.select(&L)
      @l = L
      p [5, 6].each_with_index.select(&@l)
      h = {a: L}
      p [5, 6].each_with_index.find(&h[:a])
    RUBY
    <<~'RUBY',
      def make = ->(x = 0) { x }
      a = []
      [1, 2, 3].each_slice(2).map(&make).each { |v| a << v }
      p a
    RUBY
    <<~'RUBY',
      class C
        def f(a, k: 1) = [a, k]
      end
      S = :f.to_proc
      begin; p S.call(C.new, 5, k: 2); rescue => e; p e.class; end
      @s = S
      begin; p @s.call(C.new, 5, k: 2); rescue => e; p e.class; end
      begin; p :f.to_proc.call(C.new, 5, k: 2); rescue => e; p e.class; end
    RUBY
    <<~'RUBY',
      S = Struct.new(:a, :b)
      L = ->(k, v = 7) { [k, v] }
      def make = ->(k, v = 7) { [k, v] }
      begin; p S.new(1, 2).to_h(&L); rescue => e; p e.class; end
      begin; p S.new(1, 2).to_h(&make); rescue => e; p e.class; end
      begin; p [1, 2].to_h(&L); rescue => e; p e.class; end
      def f(r, b) = r.to_h(&b.itself)
      begin; p f([1, 2], L); rescue => e; p e.class; end
    RUBY
    <<~'RUBY',
      k = ->(x, y, *r) { [x, y, r] }
      p({a: 1}.each.map(&k))
    RUBY,
    <<~'RUBY',
      class Foo; def is_a?(k) = super; end
      def Proc.===(x) = (puts "Proc.=== called"; false)
      pr = ->(x, y = 9) { true }
      p [5, 6].each_with_index.select(&pr)
    RUBY,
    <<~'RUBY',
      q = ->(h, k) { 7 }
      def q.arity
        puts :extra
        1
      end
      begin
        h = Hash.new(&q)
        p h[:x]
      rescue => e
        p e.class
      end
    RUBY,
    <<~'RUBY',
      class C
        def f(k:) = k
      end
      q = :f.to_proc
      def q.call(*a, **k) = 77
      p q.call(C.new, k: 2)
    RUBY,
    <<~'RUBY',
      def f(a) = a
      m = method(:f)
      def m.to_proc
        puts :extra
        ->(x, y) { x }
      end
      p m.to_proc.parameters
    RUBY,
    <<~'RUBY',
      class C
        def method(s) = self
        def to_proc = ->(x) { x }
        def parameters = [:custom]
      end
      p C.new.method(:f).to_proc.parameters
    RUBY,
    <<~'RUBY',
      module Kernel
        def self.raise(*a)
          puts :extra
          77
        end
      end
      begin
        p Hash.new(&->(x) { x })
      rescue => e
        p e.class
      end
    RUBY,
    <<~'RUBY',
      module Loud
        def lambda? = (p :loud; false)
        def nil? = (p :nil; false)
      end
      q = ->(x, y = 9) { [x, y] == [5, 0] }
      q.extend(Loud)
      p [5, 6].each_with_index.select(&q)
      def g(&b) = b.lambda?
      p g(&q)
    RUBY,
    <<~'RUBY',
      class Integer; def ==(x) = (p :ie; false); end
      k = ->(a, b, c) { a }
      begin
        Hash.new(&k)
      rescue TypeError => e
        puts e.message
      end
      def m(k) = [[1, 2], [3, 4]].map(&k)
      p m(->((a, b)) { a })
    RUBY,
    <<~'RUBY',
      class C
        def raise(*a) = p(:own)
        def f(&b) = b.foo
        def g = Hash.new(&->(x) { x })
        def h(q) = Hash.new(&q)
      end
      [-> { C.new.f }, -> { C.new.g }, -> { C.new.h(->(x) { x }) }].each do |t|
        p t.call
      rescue NoMethodError, TypeError => e
        p e.class
      end
    RUBY,
    <<~'RUBY',
      class C
        def raise(*a) = p(:own)
        def h(x) = x.nosuch
        def j(k) = 5.foo(&k)
      end
      c = C.new
      [-> { c.h(nil) }, -> { c.j(42) }].each do |t|
        p t.call
      rescue NoMethodError, TypeError => e
        p e.class
      end
    RUBY,
    <<~'RUBY',
      P = Proc
      class P
        def arity = (p :ar; 1)
      end
      k = ->(h, x) { 7 }
      begin
        p Hash.new(&k)[:x]
      rescue => e
        p e.class
      end
    RUBY,
    <<~'RUBY',
      module Z; end
      Z::Q = Proc
      class Z::Q
        def lambda? = (p :la; false)
      end
      k = ->(h, x) { 7 }
      p Hash.new(&k)[:x]
      p [[1, 2]].each_with_index.map(&->((a, b)) { a })
    RUBY,
    <<~'RUBY',
      class C; def is_a?(k) = super; end
      def Proc.===(x) = false
      l = ->(h, k) { 7 }
      q = nil
      begin
        p Hash.new(&q)[:x]
      rescue => e
        p e.class
      end
      p [5].each_with_index.select(&q).class
    RUBY,
    <<~'RUBY',
      a = []
      [1, 2, 3, 4].each_cons(2) { |x = 0| y = x; y.clear; a << x }
      p a
    RUBY,
    <<~'RUBY',
      a = []
      [1, 2, 3, 4].each_slice(2) { |x = 0| a << x; a.last << 9 }
      p a
      b = []
      [1, 2, 3, 4].each_slice(2) { |x = 0| b << x; c = b; c << [7] }
      p b
      c = []
      [1, 2, 3, 4].each_cons(2) { |x = 0| c << x.to_a; c[0][0] = 5 }
      p c
      d = []
      [1, 2, 3, 4].each_slice(2) { |x = 0| d << x.map { |v| v + 1 }; d << x }
      p d
    RUBY,
    <<~'RUBY',
      class Two
        include Enumerable
        def each
          yield 1, 2
          yield 3, 4
        end
        def run(&b) = b.call(5, 6)
        alias select run
        alias_method :group_by, :run
        define_method(:min_by) { |&b| b.call(7, 8) }
      end
      def f
        r = Two.new.select(&->(a, b) { return a + b })
        [:after, r]
      end
      def g
        r = Two.new.group_by(&->(a, b) { return a + b })
        [:after, r]
      end
      p f, g
    RUBY
  ].freeze

  module_function

  def all
    RECEIVERS.flat_map { |r, pre| Array(pre).flat_map { |q| CALLS.product(SHAPES.keys, FORMS).map { |c, s, f| [r, q, c, s, f] } } }
  end

  def source(recv, pre, call, params, form)
    seen = "L << #{SHAPES.fetch(params)}; true"
    numbered = params.start_with?("_")
    arrow = numbered ? "-> { #{seen} }" : "->(#{params}) { #{seen} }"
    block = numbered ? "{ #{seen} }" : "{ |#{params}| #{seen} }"
    given = { lambda: "&#{arrow}", word: "&lambda #{block}", variable: "&k", proc: "&k", argument: "&b", handed: "&b", constant: "&K", made: "&made" }[form]
    name, args = call.match(/\A([^(]+)(?:\((.*)\))?\z/).captures
    on = %i[argument handed].include?(form) ? "r" : recv.start_with?("{") ? "(#{recv})" : recv
    text = given ? "#{on}.#{name}(#{[args, given].compact.join(", ")})" : "#{on}.#{call} #{block}"
    head = +"L = []\n#{pre}"
    case form
    when :variable then head << "k = #{arrow}\n"
    when :proc then head << "k = proc #{block}\n"
    when :constant then head << "K = #{arrow}\n"
    when :made then head << "def made = #{arrow}\n"
    when :argument, :handed
      head << "def f(r, &b) = #{text}\n"
      text = form == :argument ? "f(#{recv}, &#{arrow})" : "f(#{recv}) #{block}"
    end
    "#{head}begin\n  v = #{text}\n  p v unless v.is_a?(#{pre.include?("class E") ? "E" : pre.empty? ? "Set" : "S"})\nrescue ArgumentError, NoMethodError, TypeError => e\n  p e.class, e.message\nend\np L\n"
  end
end

DeliveryProgram::EDGES.each do |x|
  _, difference = compare_rewrite(x)
  abort "#{difference}\nblock-delivery-check: 決まったプログラムが違う" if difference
end

abort "block-delivery-check: --form は #{DeliveryProgram::FORMS.join("・")} のどれか" unless opts[:form].nil? || DeliveryProgram::FORMS.include?(opts[:form])

cells = DeliveryProgram.all
cells = cells.select { _1.last == opts[:form] } if opts[:form]
cells = cells.sample(opts[:count], random: Random.new(opts[:seed])) unless opts[:all]
queue = Queue.new
cells.each_with_index { |c, i| queue << [DeliveryProgram.source(*c), i] }
tally = Hash.new(0)
failures = []

compare = lambda do |source, i|
  json = JSON.generate(SpinelAst.program(source, "delivery"), max_nesting: false)
  want, status = output(source)
  next tally[:cruby] += 1 unless status == 0

  got = run_lean(json, "cruby", timeout: 30)
  stopped = got.exc == "LeanOutOfModel"
  # 意味論の対象外で止まるものは、止まる前の出力だけを比べる
  tally[stopped ? :stopped : :same] += 1
  failures << [i, source, want, got.show] unless stopped ? want.b.start_with?(got.stdout.b) : (got.status.zero? && got.stdout.b == want.b)
rescue SpinelAst::Unsupported
  tally[:unread] += 1
end

Array.new(Etc.nprocessors) do
  Thread.new do
    while (item = (queue.pop(true) rescue nil))
      compare.call(*item)
    end
  end
end.each(&:join)

failures.min_by(&:first)&.then do |i, source, want, got|
  puts source, "--- CRuby", want, "--- 意味論", got
  abort "block-delivery-check: #{failures.size} 本が違う（最初は #{i} 本目。--seed #{opts[:seed]}）"
end
abort "block-delivery-check: 比べられたものが少なすぎます: #{tally}" if tally[:same] < cells.size / 4
puts "block-delivery-check: #{cells.size} 本のうち、CRuby と意味論が一致 #{tally[:same]} 本、意味論の対象外 #{tally[:stopped]} 本、読めない #{tally[:unread]} 本"
