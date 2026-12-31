# 自作のクラスに include した Enumerable（試作の読み方の前置き）。`each` が渡す値を1つずつ受けて動く
module Enumerable
  def to_a(*a) = (r = []; each(*a) { |*x| r << (x.length < 2 ? x[0] : x) }; r)
  def entries(*a) = to_a(*a)
  def each_entry(*a) = (return to_enum unless block_given?; each(*a) { |*x| yield(x.length < 2 ? x[0] : x) }; self)
  def map = (return to_enum unless block_given?; r = []; each { |*x| r << yield(*x) }; r)
  def collect = (return to_enum unless block_given?; r = []; each { |*x| r << yield(*x) }; r)
  def flat_map = (return to_enum unless block_given?; r = []; each { |*x| v = yield(*x); v.is_a?(Array) ? r.concat(v) : r << v }; r)
  def select = (return to_enum unless block_given?; r = []; each { |*x| v = x.length < 2 ? x[0] : x; r << v if yield(*x) }; r)
  def filter = (return to_enum unless block_given?; r = []; each { |*x| v = x.length < 2 ? x[0] : x; r << v if yield(*x) }; r)
  def find_all = (return to_enum unless block_given?; r = []; each { |*x| v = x.length < 2 ? x[0] : x; r << v if yield(*x) }; r)
  def reject = (return to_enum unless block_given?; r = []; each { |*x| v = x.length < 2 ? x[0] : x; r << v unless yield(*x) }; r)
  def filter_map = (return to_enum unless block_given?; r = []; each { |*x| v = yield(*x); r << v if v }; r)
  def find(none = nil) = (return to_enum unless block_given?; each { |*x| return(x.length < 2 ? x[0] : x) if yield(*x) }; none&.call)
  def detect(none = nil) = (return to_enum unless block_given?; each { |*x| return(x.length < 2 ? x[0] : x) if yield(*x) }; none&.call)
  def each_with_index = (return to_enum unless block_given?; i = -1; each { |*x| yield(x.length < 2 ? x[0] : x, i += 1) }; self)
  def each_with_object(o) = (return to_enum unless block_given?; each { |*x| yield(x.length < 2 ? x[0] : x, o) }; o)
  def first(*n)
    return to_a.first(*n) if n.length > 1
    if n.empty?
      each { |*x| return(x.length < 2 ? x[0] : x) }
      return nil
    end
    take(*n)
  end
  def take(n)
    return to_a.take(n) unless n.is_a?(Integer) && n >= 0
    r = []
    return r if n == 0
    each { |*x| r << (x.length < 2 ? x[0] : x); return r if r.length >= n }
    r
  end
  def take_while = (return to_enum unless block_given?; r = []; each { |*x| return r unless yield(*x); r << (x.length < 2 ? x[0] : x) }; r)
  def include?(o) = (each { |*x| return true if (x.length < 2 ? x[0] : x) == o }; false)
  def member?(o) = (each { |*x| return true if (x.length < 2 ? x[0] : x) == o }; false)
  def count(*a, &b)
    return to_a.count(*a, &b) unless a.empty?
    n = 0
    b ? each { |*x| n += 1 if b.call(*x) } : each { n += 1 }
    n
  end
  def any?(*a, &b)
    return to_a.any?(*a, &b) unless a.empty?
    b ? each { |*x| return true if b.call(*x) } : each { |*x| return true if (x.length < 2 ? x[0] : x) }
    false
  end
  def all?(*a, &b)
    return to_a.all?(*a, &b) unless a.empty?
    b ? each { |*x| return false unless b.call(*x) } : each { |*x| return false unless (x.length < 2 ? x[0] : x) }
    true
  end
  def none?(*a, &b)
    return to_a.none?(*a, &b) unless a.empty?
    b ? each { |*x| return false if b.call(*x) } : each { |*x| return false if (x.length < 2 ? x[0] : x) }
    true
  end
  def inject(*a, &b)
    return to_a.inject(*a, &b) if b.nil? || a.length > 1
    s = a.length == 1
    m = a[0]
    each { |*x| v = x.length < 2 ? x[0] : x; if s then m = b.call(m, v) else m = v; s = true end }
    m
  end
  def reduce(*a, &b) = inject(*a, &b)
  def sum(z = 0, &b) = to_a.sum(z, &b)
  def to_set = to_a.to_set
  def sort(&b) = to_a.sort(&b)
  def sort_by(&b) = b ? (to_a.sort_by(&b)) : to_enum
  def min(*a, &b) = to_a.min(*a, &b)
  def max(*a, &b) = to_a.max(*a, &b)
  def minmax(&b) = to_a.minmax(&b)
  def min_by(&b) = b ? (to_a.min_by(&b)) : to_enum
  def max_by(&b) = b ? (to_a.max_by(&b)) : to_enum
  def group_by(&b) = b ? (to_a.group_by(&b)) : to_enum
  def partition(&b) = b ? (to_a.partition(&b)) : to_enum
  def tally = to_a.tally
  def uniq(&b) = to_a.uniq(&b)
  def zip(*a) = to_a.zip(*a)
  def drop(n) = to_a.drop(n)
  def drop_while(&b) = b ? (to_a.drop_while(&b)) : to_enum
  def reverse_each(&b) = b ? ((to_a.reverse.each(&b); self)) : to_enum
  def each_slice(n, &b) = b ? (to_a.each_slice(n, &b); self) : to_a.each_slice(n)
  def each_cons(n, &b) = b ? (to_a.each_cons(n, &b); self) : to_a.each_cons(n)
  def to_h(&b) = to_a.to_h(&b)
  def find_index(*a, &b) = to_a.find_index(*a, &b)
  def one?(*a, &b) = to_a.one?(*a, &b)
end
