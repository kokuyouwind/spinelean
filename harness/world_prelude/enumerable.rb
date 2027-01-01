# 自作のクラスに include した Enumerable（クラスの表を使う読み方の前置き）。`each` が渡す値を1つずつ受けて動く。
# ブロックに、渡された値を並べて渡す（map など）か、1つの配列にして渡すか（select など）は、CRuby に合わせた。
module Enumerable
  def __w_all(*a) = (r = []; each(*a) { |*x| r << (x.length < 2 ? x[0] : x) }; r)
  def to_a(*a) = __w_all(*a)
  def entries(*a) = __w_all(*a)
  def each_entry(*a) = (return to_enum(:each_entry, *a) unless block_given?; each(*a) { |*x| x.empty? ? yield : yield((x.length < 2 ? x[0] : x)) }; self)
  def map = (return to_enum(:map) unless block_given?; r = []; each { |*x| r << yield(*x) }; r)
  def collect = (return to_enum(:map) unless block_given?; r = []; each { |*x| r << yield(*x) }; r)
  def flat_map = (return to_enum(:flat_map) unless block_given?; r = []; each { |*x| v = yield(*x); v.is_a?(Array) ? r.concat(v) : r << v }; r)
  def collect_concat = (return to_enum(:flat_map) unless block_given?; r = []; each { |*x| v = yield(*x); v.is_a?(Array) ? r.concat(v) : r << v }; r)
  def select = (return to_enum(:select) unless block_given?; r = []; each { |*x| v = (x.length < 2 ? x[0] : x); r << v if (x.empty? ? yield : yield(v)) }; r)
  def filter = (return to_enum(:select) unless block_given?; r = []; each { |*x| v = (x.length < 2 ? x[0] : x); r << v if (x.empty? ? yield : yield(v)) }; r)
  def find_all = (return to_enum(:select) unless block_given?; r = []; each { |*x| v = (x.length < 2 ? x[0] : x); r << v if (x.empty? ? yield : yield(v)) }; r)
  def reject = (return to_enum(:reject) unless block_given?; r = []; each { |*x| v = (x.length < 2 ? x[0] : x); r << v unless (x.empty? ? yield : yield(v)) }; r)
  def filter_map = (return to_enum(:filter_map) unless block_given?; r = []; each { |*x| v = yield(*x); r << v if v }; r)
  def find(none = nil) = (return to_enum(:find, none) unless block_given?; each { |*x| v = (x.length < 2 ? x[0] : x); return v if (x.empty? ? yield : yield(v)) }; none&.call)
  def detect(none = nil) = (return to_enum(:find, none) unless block_given?; each { |*x| v = (x.length < 2 ? x[0] : x); return v if (x.empty? ? yield : yield(v)) }; none&.call)
  def each_with_index = (return to_enum(:each_with_index) unless block_given?; i = -1; each { |*x| yield((x.length < 2 ? x[0] : x), i += 1) }; self)
  def each_with_object(o) = (return to_enum(:each_with_object, o) unless block_given?; each { |*x| yield((x.length < 2 ? x[0] : x), o) }; o)
  def first(*n)
    return [].first(*n) if n.length > 1
    each { |*x| return(x.length < 2 ? x[0] : x) } if n.empty?
    n.empty? ? nil : __w_take(n[0])
  end
  def take(n) = __w_take(n)
  def __w_take(n)
    return [].take(n) unless n.is_a?(Integer) && n > 0
    r = []
    each { |*x| r << (x.length < 2 ? x[0] : x); return r if r.length >= n }
    r
  end
  def take_while = (return to_enum(:take_while) unless block_given?; r = []; each { |*x| return r unless yield(*x); r << (x.length < 2 ? x[0] : x) }; r)
  def drop_while = (return to_enum(:drop_while) unless block_given?; r = []; on = true; each { |*x| v = (x.length < 2 ? x[0] : x); on = false if on && !(x.empty? ? yield : yield(v)); r << v unless on }; r)
  def include?(o) = (each { |*x| return true if (x.length < 2 ? x[0] : x) == o }; false)
  def member?(o) = (each { |*x| return true if (x.length < 2 ? x[0] : x) == o }; false)
  def count(*a)
    return __w_all.count(*a) unless a.empty?
    n = 0
    block_given? ? each { |*x| n += 1 if yield(*x) } : each { n += 1 }
    n
  end
  def any?(*a)
    return __w_all.any?(*a) unless a.empty?
    block_given? ? each { |*x| return true if yield(*x) } : each { |*x| return true if (x.length < 2 ? x[0] : x) }
    false
  end
  def all?(*a)
    return __w_all.all?(*a) unless a.empty?
    block_given? ? each { |*x| return false unless yield(*x) } : each { |*x| return false unless (x.length < 2 ? x[0] : x) }
    true
  end
  def none?(*a)
    return __w_all.none?(*a) unless a.empty?
    block_given? ? each { |*x| return false if yield(*x) } : each { |*x| return false if (x.length < 2 ? x[0] : x) }
    true
  end
  def one?(*a)
    return __w_all.one?(*a) unless a.empty?
    n = 0
    each { |*x| n += 1 if block_given? ? yield(*x) : (x.length < 2 ? x[0] : x); return false if n > 1 }
    n == 1
  end
  def find_index(*a)
    return __w_all.find_index(*a) unless a.empty?
    return to_enum(:find_index) unless block_given?
    i = -1
    each { |*x| i += 1; return i if yield(*x) }
    nil
  end
  def inject(*a, &b) = __w_inject(a, b)
  def reduce(*a, &b) = __w_inject(a, b)
  def __w_inject(a, b)
    raise ArgumentError, "wrong number of arguments (given #{a.length}, expected 1..2)" if a.length > 2 || (a.empty? && b.nil?)
    a.last.then { |n| raise TypeError, "#{n.inspect} is not a symbol nor a string" unless n.is_a?(Symbol) || n.is_a?(String) } if a.length == 2 || (b.nil? && a.length == 1)
    return __w_all.inject(*a, &b) if b.nil? || a.length > 1
    s = a.length == 1
    m = a[0]
    each { |*x| v = x.length < 2 ? x[0] : x; if s then m = b.call(m, v) else m = v; s = true end }
    m
  end
  def min(*a)
    return __w_all.min(*a) unless a.empty? && block_given?
    s = false
    m = nil
    each { |*x| v = x.length < 2 ? x[0] : x; if !s then s = true; m = v elsif __w_sign(yield(v, m), v, m) < 0 then m = v end }
    m
  end
  def max(*a)
    return __w_all.max(*a) unless a.empty? && block_given?
    s = false
    m = nil
    each { |*x| v = x.length < 2 ? x[0] : x; if !s then s = true; m = v elsif __w_sign(yield(v, m), v, m) > 0 then m = v end }
    m
  end
  def __w_sign(r, a, b) = r.is_a?(Integer) ? r : raise(ArgumentError, "comparison of #{a.class} with #{b.nil? || b == true || b == false || b.is_a?(Integer) || b.is_a?(Float) ? b.inspect : b.class} failed")
  def sum(z = 0) = (return __w_all.sum(z) unless block_given?; r = []; each { |*x| r << yield((x.length < 2 ? x[0] : x)); return r.sum(z) unless r.last.is_a?(Numeric) || !z.is_a?(Numeric) }; r.sum(z))
  def sort_by = (return to_enum(:sort_by) unless block_given?; vs = []; ks = []; each { |*x| vs << (x.length < 2 ? x[0] : x); ks << (x.empty? ? yield : yield(vs.last)) }; i = -1; vs.sort_by { ks[i += 1] })
  def min_by(*a) = (return to_enum(:min_by) unless block_given?; vs = []; ks = []; each { |*x| vs << (x.length < 2 ? x[0] : x); ks << (x.empty? ? yield : yield(vs.last)) }; i = -1; vs.min_by(*a) { ks[i += 1] })
  def max_by(*a) = (return to_enum(:max_by) unless block_given?; vs = []; ks = []; each { |*x| vs << (x.length < 2 ? x[0] : x); ks << (x.empty? ? yield : yield(vs.last)) }; i = -1; vs.max_by(*a) { ks[i += 1] })
  def minmax_by = (return to_enum(:minmax_by) unless block_given?; vs = []; ks = []; each { |*x| vs << (x.length < 2 ? x[0] : x); ks << (x.empty? ? yield : yield(vs.last)) }; i = -1; vs.minmax_by { ks[i += 1] })
  def group_by = (return to_enum(:group_by) unless block_given?; h = {}; each { |*x| v = (x.length < 2 ? x[0] : x); k = (x.empty? ? yield : yield(v)); h.key?(k) ? h[k] << v : h[k] = [v] }; h)
  def partition = (return to_enum(:partition) unless block_given?; t = []; f = []; each { |*x| v = (x.length < 2 ? x[0] : x); ((x.empty? ? yield : yield(v)) ? t : f) << v }; [t, f])
  def uniq = (return __w_all.uniq unless block_given?; vs = []; ks = []; each { |*x| vs << (x.length < 2 ? x[0] : x); ks << yield(*x) }; i = -1; vs.uniq { ks[i += 1] })
  def to_h = (return __w_all.each { |v| raise TypeError, "wrong element type #{v.class} (expected array)" unless v.is_a?(Array) }.to_h unless block_given?; r = []; each { |*x| v = yield(*x); r << v; return [v].to_h unless v.is_a?(Array) && v.length == 2 }; r.to_h)
  def sort(&b) = __w_all.sort(&b)
  def minmax(&b) = __w_all.minmax(&b)
  def to_set = __w_all.to_set
  def tally = __w_all.tally
  def compact = __w_all.compact
  def zip(*a, &b) = (return __w_all.zip(*a, &b) unless b && a.all?(Array); i = -1; each { |*x| i += 1; b.call([(x.length < 2 ? x[0] : x), *a.map { |y| y[i] }]) }; nil)
  def drop(n) = __w_all.drop(n)
  def chunk_while(&b)
    raise ArgumentError, "wrong number of arguments (given 0, expected 1)" unless b
    e = self
    Enumerator.new do |out|
      s = false
      g = []
      e.each do |*x|
        v = x.length < 2 ? x[0] : x
        if !s then s = true
        elsif !b.call(g.last, v) then out << g; g = []
        end
        g << v
      end
      out << g if s
    end
  end
  def slice_when(&b)
    raise ArgumentError, "wrong number of arguments (given 0, expected 1)" unless b
    e = self
    Enumerator.new do |out|
      s = false
      g = []
      e.each do |*x|
        v = x.length < 2 ? x[0] : x
        if !s then s = true
        elsif b.call(g.last, v) then out << g; g = []
        end
        g << v
      end
      out << g if s
    end
  end
  def reverse_each(&b) = b ? ((__w_all.reverse.each(&b); self)) : to_enum(:reverse_each)
  def each_slice(n)
    return [].each_slice(n) unless n.is_a?(Integer) && n > 0
    return to_enum(:each_slice, n) unless block_given?
    r = []
    each { |*x| r << (x.length < 2 ? x[0] : x); if r.length == n then v = r; r = []; yield v end }
    yield r unless r.empty?
    self
  end
  def each_cons(n)
    return [].each_cons(n) unless n.is_a?(Integer) && n > 0
    return to_enum(:each_cons, n) unless block_given?
    r = []
    each { |*x| r.shift if r.length == n; r << (x.length < 2 ? x[0] : x); yield r.dup if r.length == n }
    self
  end
end
