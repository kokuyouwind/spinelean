# 自作のクラスに include した Enumerable（クラスの表を使う読み方の前置き）。`each` が渡す値を1つずつ受けて動く。
# ブロックに、渡された値を並べて渡す（map など）か、1つの配列にして渡すか（select など）は、CRuby に合わせた。
module Enumerable
  def __w_sized? = respond_to?(:size, true)
  def __w_all(*a) = (r = []; each(*a) { |*x| r << (x.length < 2 ? x[0] : x); nil }; r)
  # 個数の引数。Float は切り捨てる。数に直せない値の例外は、空の配列の `take` が起こす
  def __w_int(n)
    return n if n.is_a?(Integer) && n.abs < 2**62
    return n.to_i if n.is_a?(Float) && n.finite? && n.abs < 2.0**62
    [].take(n) if n.nil? || true.equal?(n) || false.equal?(n) || n.is_a?(String) || n.is_a?(Symbol) || n.is_a?(Array) || n.is_a?(Hash)
    __w_stop("a number of elements that is not a small Integer")
  end
  # 配列か。`to_ary` で変換されうる値を引数2つのブロックに渡すと、意味論が対象外で止まる
  def __w_array?(v) = v.is_a?(Array) || (proc { |a, b| nil }.call(v); false)
  def to_a(*a) = __w_all(*a)
  def entries(*a) = __w_all(*a)
  def each_entry(*a) = (return to_enum(:each_entry, *a) unless block_given?; each(*a) { |*x| x.empty? ? yield : yield((x.length < 2 ? x[0] : x)); nil }; self)
  def map = (return to_enum(:map) unless block_given?; r = []; each { |*x| r << yield(*x); nil }; r)
  def collect = (return to_enum(:map) unless block_given?; r = []; each { |*x| r << yield(*x); nil }; r)
  def flat_map = (return to_enum(:flat_map) unless block_given?; r = []; each { |*x| v = yield(*x); __w_array?(v) ? r.concat(v) : r << v; nil }; r)
  def collect_concat = (return to_enum(:flat_map) unless block_given?; r = []; each { |*x| v = yield(*x); __w_array?(v) ? r.concat(v) : r << v; nil }; r)
  def select = (return to_enum(:select) unless block_given?; r = []; each { |*x| v = (x.length < 2 ? x[0] : x); r << v if (x.empty? ? yield : yield(v)); nil }; r)
  def filter = (return to_enum(:select) unless block_given?; r = []; each { |*x| v = (x.length < 2 ? x[0] : x); r << v if (x.empty? ? yield : yield(v)); nil }; r)
  def find_all = (return to_enum(:select) unless block_given?; r = []; each { |*x| v = (x.length < 2 ? x[0] : x); r << v if (x.empty? ? yield : yield(v)); nil }; r)
  def reject = (return to_enum(:reject) unless block_given?; r = []; each { |*x| v = (x.length < 2 ? x[0] : x); r << v unless (x.empty? ? yield : yield(v)); nil }; r)
  def filter_map = (return to_enum(:filter_map) unless block_given?; r = []; each { |*x| v = yield(*x); r << v if v; nil }; r)
  def find(none = nil) = (return to_enum(:find, none) unless block_given?; each { |*x| v = (x.length < 2 ? x[0] : x); return v if (x.empty? ? yield : yield(v)); nil }; none&.call)
  def detect(none = nil) = (return to_enum(:find, none) unless block_given?; each { |*x| v = (x.length < 2 ? x[0] : x); return v if (x.empty? ? yield : yield(v)); nil }; none&.call)
  def each_with_index = (return to_enum(:each_with_index) unless block_given?; i = -1; each { |*x| yield((x.length < 2 ? x[0] : x), i += 1) }; self)
  def each_with_object(o) = (return to_enum(:each_with_object, o) unless block_given?; each { |*x| yield((x.length < 2 ? x[0] : x), o) }; o)
  def first(*n)
    return [].first(*n) if n.length > 1
    each { |*x| return(x.length < 2 ? x[0] : x); nil } if n.empty?
    n.empty? ? nil : __w_take(n[0])
  end
  def take(n) = __w_take(n)
  def __w_take(n)
    n = __w_int(n)
    return [].take(n) if n <= 0
    r = []
    each { |*x| r << (x.length < 2 ? x[0] : x); return r if r.length >= n; nil }
    r
  end
  def take_while = (return to_enum(:take_while) unless block_given?; r = []; each { |*x| return r unless yield(*x); r << (x.length < 2 ? x[0] : x); nil }; r)
  def drop_while = (return to_enum(:drop_while) unless block_given?; r = []; on = true; each { |*x| v = (x.length < 2 ? x[0] : x); on = false if on && !(x.empty? ? yield : yield(v)); r << v unless on; nil }; r)
  def include?(o) = (each { |*x| return true if [x.length < 2 ? x[0] : x].include?(o); nil }; false)
  def member?(o) = (each { |*x| return true if [x.length < 2 ? x[0] : x].include?(o); nil }; false)
  def count(*a)
    return [].count(*a) if a.length > 1
    n = 0
    return (each { |*x| n += 1 if [x.length < 2 ? x[0] : x].include?(a[0]); nil }; n) unless a.empty?
    block_given? ? each { |*x| n += 1 if yield(*x); nil } : each { n += 1; nil }
    n
  end
  def any?(*a)
    return [].any?(*a) if a.length > 1
    return (each { |*x| return true if a[0] === (x.length < 2 ? x[0] : x); nil }; false) unless a.empty?
    block_given? ? each { |*x| return true if yield(*x); nil } : each { |*x| return true if (x.length < 2 ? x[0] : x); nil }
    false
  end
  def all?(*a)
    return [].all?(*a) if a.length > 1
    return (each { |*x| return false unless a[0] === (x.length < 2 ? x[0] : x); nil }; true) unless a.empty?
    block_given? ? each { |*x| return false unless yield(*x); nil } : each { |*x| return false unless (x.length < 2 ? x[0] : x); nil }
    true
  end
  def none?(*a)
    return [].none?(*a) if a.length > 1
    return (each { |*x| return false if a[0] === (x.length < 2 ? x[0] : x); nil }; true) unless a.empty?
    block_given? ? each { |*x| return false if yield(*x); nil } : each { |*x| return false if (x.length < 2 ? x[0] : x); nil }
    true
  end
  def one?(*a)
    return [].one?(*a) if a.length > 1
    n = 0
    return (each { |*x| n += 1 if a[0] === (x.length < 2 ? x[0] : x); return false if n > 1; nil }; n == 1) unless a.empty?
    each { |*x| n += 1 if block_given? ? yield(*x) : (x.length < 2 ? x[0] : x); return false if n > 1; nil }
    n == 1
  end
  def find_index(*a)
    return [].find_index(*a) if a.length > 1
    i = -1
    return (each { |*x| i += 1; return i if [x.length < 2 ? x[0] : x].include?(a[0]); nil }; nil) unless a.empty?
    return to_enum(:find_index) unless block_given?
    each { |*x| i += 1; return i if yield(*x); nil }
    nil
  end
  def inject(*a, &b) = __w_inject(a, b)
  def reduce(*a, &b) = __w_inject(a, b)
  def __w_inject(a, b)
    raise ArgumentError, "wrong number of arguments (given #{a.length}, expected 1..2)" if a.length > 2 || (a.empty? && b.nil?)
    a.last.then { |n| raise TypeError, "#{n.inspect} is not a symbol nor a string" unless n.is_a?(Symbol) || n.is_a?(String) } if a.length == 2 || (b.nil? && a.length == 1)
    b = a.pop.to_sym.then { |op| ->(m, v) { m.public_send(op, v) } } if b.nil? || a.length > 1
    s = a.length == 1
    m = a[0]
    each { |*x| v = x.length < 2 ? x[0] : x; if s then m = b.call(m, v) else m = v; s = true end; nil }
    m
  end
  def min(*a, &b)
    return [].min(*a) if a.length > 1
    unless a.empty? || a[0].nil?
      n = __w_int(a[0])
      return [].min(n) if n <= 0
      __w_stop("min with a count and a block") if b
      return __w_alike("min with a count").min(n)
    end
    s = false
    m = nil
    on = block_given?
    each { |*x| v = x.length < 2 ? x[0] : x; if !s then s = true; m = v elsif __w_sign(on ? yield(v, m) : v <=> m, v, m) < 0 then m = v end; nil }
    m
  end
  def max(*a, &b)
    return [].max(*a) if a.length > 1
    unless a.empty? || a[0].nil?
      n = __w_int(a[0])
      return [].max(n) if n <= 0
      __w_stop("max with a count and a block") if b
      return __w_alike("max with a count").max(n)
    end
    s = false
    m = nil
    on = block_given?
    each { |*x| v = x.length < 2 ? x[0] : x; if !s then s = true; m = v elsif __w_sign(on ? yield(v, m) : v <=> m, v, m) > 0 then m = v end; nil }
    m
  end
  # 個数のない min_by（-1）と max_by（1）
  def __w_by(d)
    s = false
    m = nil
    t = nil
    each { |*x| v = x.length < 2 ? x[0] : x; k = x.empty? ? yield : yield(v); if !s then s = true; m = v; t = k elsif __w_sign(k <=> t, k, t) == d then m = v; t = k end; nil }
    m
  end
  # CRuby は `each` の途中でも比べる。比べて失敗することがある値なら、どこで止まるかが変わるので対象外にする
  def __w_real?(x) = x.is_a?(Integer) || x.is_a?(Rational) || (x.is_a?(Float) && !x.nan?)
  def __w_same(r, m) = (__w_stop("#{m} of values that may not be comparable") unless r.length < 2 || (__w_real?(r[0]) && __w_real?(r.last)) || (r[0].is_a?(String) && r.last.is_a?(String)))
  def __w_alike(m) = (r = []; each { |*x| r << (x.length < 2 ? x[0] : x); __w_same(r, m); nil }; r)
  # 比べた結果の正負。nil のほかは、Float でも自作の数でも `>` と `<` で調べる
  def __w_sign(r, a, b)
    return r > 0 ? 1 : r < 0 ? -1 : 0 unless r.nil?
    raise ArgumentError, "comparison of #{a.class} with #{b.nil? || true.equal?(b) || false.equal?(b) || b.is_a?(Symbol) || b.is_a?(Float) || (b.is_a?(Integer) && b >= -2**62 && b < 2**62) ? b.inspect : b.class} failed"
  end
  def sum(z = 0)
    r = []
    on = block_given?
    each { |*x| r << (on ? yield((x.length < 2 ? x[0] : x)) : x.length < 2 ? x[0] : x); return r.each.sum(z) unless r.last.is_a?(Numeric) || !z.is_a?(Numeric); nil }
    r.each.sum(z)
  end
  def sort_by = (return to_enum(:sort_by) unless block_given?; vs = []; ks = []; each { |*x| vs << (x.length < 2 ? x[0] : x); ks << (x.empty? ? yield : yield(vs.last)); nil }; i = -1; vs.sort_by { ks[i += 1] })
  def min_by(*a) = (return to_enum(:min_by, *a) unless block_given?; return [].min_by(*a) { } if a.length > 1 || (!a[0].nil? && __w_int(a[0]) <= 0); return __w_by(-1) { |*x| yield(*x) } if a[0].nil?; vs = []; ks = []; each { |*x| vs << (x.length < 2 ? x[0] : x); ks << (x.empty? ? yield : yield(vs.last)); __w_same(ks, "min_by with a count"); nil }; i = -1; vs.min_by(*a) { ks[i += 1] })
  def max_by(*a) = (return to_enum(:max_by, *a) unless block_given?; return [].max_by(*a) { } if a.length > 1 || (!a[0].nil? && __w_int(a[0]) <= 0); return __w_by(1) { |*x| yield(*x) } if a[0].nil?; vs = []; ks = []; each { |*x| vs << (x.length < 2 ? x[0] : x); ks << (x.empty? ? yield : yield(vs.last)); __w_same(ks, "max_by with a count"); nil }; i = -1; vs.max_by(*a) { ks[i += 1] })
  def minmax_by = (return to_enum(:minmax_by) unless block_given?; vs = []; ks = []; each { |*x| vs << (x.length < 2 ? x[0] : x); ks << (x.empty? ? yield : yield(vs.last)); __w_same(ks, "minmax_by"); nil }; i = -1; vs.minmax_by { ks[i += 1] })
  def group_by = (return to_enum(:group_by) unless block_given?; h = {}; each { |*x| v = (x.length < 2 ? x[0] : x); k = (x.empty? ? yield : yield(v)); h.key?(k) ? h[k] << v : h[k] = [v]; nil }; h)
  def partition = (return to_enum(:partition) unless block_given?; t = []; f = []; each { |*x| v = (x.length < 2 ? x[0] : x); ((x.empty? ? yield : yield(v)) ? t : f) << v; nil }; [t, f])
  def uniq = (return __w_all.uniq unless block_given?; vs = []; ks = []; each { |*x| vs << (x.length < 2 ? x[0] : x); ks << yield(*x); nil }; i = -1; vs.uniq { ks[i += 1] })
  def to_h
    on = block_given?
    h = {}
    each do |*x|
      v = on ? yield(*x) : x.length < 2 ? x[0] : x
      raise TypeError, "wrong element type #{v.nil? || true.equal?(v) || false.equal?(v) ? v.inspect : v.class} (expected array)" unless __w_array?(v)
      raise ArgumentError, "element has wrong array length (expected 2, was #{v.length})" unless v.length == 2
      h[v[0]] = v[1]
      h
    end
    h
  end
  def sort(&b) = __w_all.sort(&b)
  def minmax(&b)
    __w_stop("minmax with a block") if b
    __w_alike("minmax").minmax
  end
  def to_set(*a, &b)
    __w_stop("to_set with arguments") if b || !a.empty?
    __w_all.to_set
  end
  def tally(*a) = __w_all.tally(*a)
  def compact = __w_all.compact
  # 配列1つを渡すブロックが lambda のとき、CRuby は引数の形によって分けたり分けなかったりする
  def zip(*a, &b) = (__w_stop("zip with a lambda") if b&.lambda?; return __w_all.zip(*a, &b) unless b && a.all?(Array); i = -1; each { |*x| i += 1; b.call([(x.length < 2 ? x[0] : x), *a.map { |y| y[i] }]); nil }; nil)
  def drop(n) = (n = __w_int(n); return [].drop(n) if n < 0; __w_all.drop(n))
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
        nil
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
        nil
      end
      out << g if s
    end
  end
  def reverse_each(&b) = b ? ((__w_all.reverse.each(&b); self)) : to_enum(:reverse_each)
  def each_slice(n)
    n = __w_int(n)
    raise ArgumentError, "invalid slice size" if n <= 0
    return to_enum(:each_slice, n) unless block_given?
    __w_stop("each_slice calls size") if __w_sized?
    r = []
    each { |*x| r << (x.length < 2 ? x[0] : x); if r.length == n then v = r; r = []; yield v end }
    yield r unless r.empty?
    self
  end
  def each_cons(n)
    n = __w_int(n)
    raise ArgumentError, "invalid size" if n <= 0
    return to_enum(:each_cons, n) unless block_given?
    __w_stop("each_cons calls size") if __w_sized?
    r = []
    each { |*x| r.shift if r.length == n; r << (x.length < 2 ? x[0] : x); yield r.dup if r.length == n }
    self
  end
end
