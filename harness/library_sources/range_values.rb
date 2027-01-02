# 端が数でない Range（オブジェクト・Symbol・Time・同一性のある String・nil..nil など）の代わりに使うクラス
# （docs/decisions/2026-12-25-range-values.md）。使うメソッドだけを RangeValuePass（harness/source_rewrite_range_values.rb）が
# ファイルの先頭に入れる。1行に1つの文だけを書く。見せる名前は Range に直す。
class Range__sr_v
  include Enumerable
  def initialize(a, b, x)
    @a = a
    @b = b
    @x = x
  end
  def __sr_library = nil
  def __sr_made
    raise(ArgumentError, "bad value for range") if !@a.nil? && !@b.nil? && __sr_compare(@a, @b).nil?
    self
  end
  def __sr_dup = Range__sr_v.new(@a, @b, @x)
  def __sr_clone
    r = Range__sr_v.new(@a, @b, @x)
    self.frozen? ? r.freeze : r
  end
  def begin = @a
  def end = @b
  def exclude_end? = @x
  def __sr_compare(a, b)
    if a.is_a?(String) && !b.is_a?(String)
      return nil if b.nil? || b.is_a?(Numeric) || b.is_a?(Symbol) || b.is_a?(Array) || b.is_a?(Hash)
      c = b <=> a
      return c.nil? ? nil : -c
    end
    return nil if a.is_a?(Numeric) && (b.nil? || b.is_a?(String) || b.is_a?(Symbol) || b.is_a?(Array) || b.is_a?(Hash))
    a <=> b
  end
  def __sr_less(a, b)
    c = __sr_compare(a, b)
    c.nil? ? 9 : c
  end
  def __sr_strings
    if @b.nil?
      s = "#{@a}"
      while true
        # CRuby は、ブロックを呼ぶ前に次の文字列を作る
        t = s.succ
        yield s
        s = t
      end
    end
    @a.upto(@b, @x) { |s| yield s }
  end
  def __sr_walks?
    return true if @a.is_a?(String) || @a.is_a?(Symbol) || @a.is_a?(Integer)
    return false if @a.nil? || @a.is_a?(Numeric) || @a.is_a?(Array) || @a.is_a?(Hash) || @a.is_a?(TrueClass) || @a.is_a?(FalseClass) || __sr_time?(@a)
    __sr_succ?
  end
  def __sr_check
    raise(TypeError, "can't iterate from #{@a.class}") if !__sr_walks?
    __sr_out_of_model("each of a Range from a Symbol to a value of another class") if (@a.is_a?(Symbol) && !@b.nil? && !@b.is_a?(Symbol)) || (@a.is_a?(String) && !@b.nil? && !@b.is_a?(String))
  end
  def each
    # size が例外になるものは、ブロックを付けて、Enumerator の size を意味論の対象外にする（size のブロックは nil しか読めない）
    return __sr_enum_shown(to_enum(:each) { size }, [self, :each]) if !block_given? && (@a.is_a?(Integer) || !__sr_walks?)
    return __sr_enum_shown(to_enum(:each), [self, :each]) unless block_given?
    __sr_check
    if @a.is_a?(String)
      __sr_strings { |s| yield s }
    elsif @a.is_a?(Symbol)
      s = "#{@a}"
      if @b.nil?
        while true
          yield s.to_sym
          s = s.succ
        end
      end
      s.upto("#{@b}", @x) { |t| yield t.to_sym }
    elsif @b.nil?
      v = @a
      while true
        yield v
        v = v.succ
      end
    else
      v = @a
      c = __sr_less(v, @b)
      while @x ? c < 0 : c <= 0
        yield v
        break if c == 0
        v = v.succ
        c = __sr_less(v, @b)
      end
    end
    self
  end
  def reverse_each
    return __sr_enum_shown(to_enum(:reverse_each) { size }, [self, :reverse_each]) if !block_given? && (@b.nil? || @a.is_a?(Integer) || !__sr_walks?)
    return __sr_enum_shown(to_enum(:reverse_each), [self, :reverse_each]) unless block_given?
    raise(TypeError, "can't iterate from NilClass") if @b.nil?
    __sr_out_of_model("reverse_each of a Range that starts from nil") if @a.nil?
    to_a.reverse.each { |v| yield v }
    self
  end
  def to_a
    raise(RangeError, "cannot convert endless range to an array") if @b.nil?
    a = []
    self.each { |v| a << v }
    a
  end
  def entries = to_a
  def size
    if @a.is_a?(Integer)
      __sr_out_of_model("size of a Range from an Integer to a Rational")
    end
    raise(TypeError, "can't iterate from #{@a.class}") if !__sr_walks?
    nil
  end
  def count(*n, &f)
    raise(ArgumentError, "wrong number of arguments (given #{n.size}, expected 1)") if n.size > 1
    if n.empty? && f.nil?
      return Float::INFINITY if @a.nil? || @b.nil?
    end
    i = 0
    self.each { |v| i += 1 if n.empty? ? f.nil? || f.call(v) : v == n[0] }
    i
  end
  def first(*n)
    raise(ArgumentError, "wrong number of arguments (given #{n.size}, expected 1)") if n.size > 1 && !@a.nil?
    raise(RangeError, "cannot get the first element of beginless range") if @a.nil?
    return @a if n.empty?
    m = __sr_count(n[0], "negative array size (or size too big)")
    a = []
    self.each do |v|
      break if a.size == m
      a << v
    end
    a
  end
  def __sr_count(n, m)
    raise(TypeError, "no implicit conversion from nil to integer") if n.nil?
    __sr_out_of_model("first(n) of a Range with a value other than an Integer") unless n.is_a?(Integer)
    raise(ArgumentError, m) if n < 0
    n
  end
  def take(n)
    m = __sr_count(n, "attempt to take negative size")
    a = []
    return a if m == 0
    self.each do |v|
      a << v
      break if a.size == m
    end
    a
  end
  def last(*n)
    raise(ArgumentError, "wrong number of arguments (given #{n.size}, expected 0..1)") if n.size > 1 && !@b.nil?
    raise(RangeError, "cannot get the last element of endless range") if @b.nil?
    n.empty? ? @b : to_a.last(n[0])
  end
  def min(*n, &f)
    raise(ArgumentError, "wrong number of arguments (given #{n.size}, expected 0..1)") if n.size > 1 && !@a.nil?
    raise(RangeError, "cannot get the minimum of beginless range") if @a.nil?
    unless f.nil?
      raise(RangeError, "cannot get the minimum of endless range with custom comparison method") if @b.nil?
      return n.empty? ? to_a.min { |a, b| f.call(a, b) } : to_a.min(n[0]) { |a, b| f.call(a, b) }
    end
    return first(n[0]) unless n.empty?
    return @a if @b.nil?
    c = __sr_less(@a, @b)
    c > 0 || (c == 0 && @x) ? nil : @a
  end
  def max(*n, &f)
    raise(ArgumentError, "wrong number of arguments (given #{n.size}, expected 0..1)") if n.size > 1 && !@b.nil?
    raise(RangeError, "cannot get the maximum of endless range") if @b.nil?
    if !f.nil? || !n.empty? || (@x && !@b.is_a?(Numeric))
      raise(RangeError, "cannot get the maximum of beginless range with custom comparison method") if @a.nil?
      return n.empty? ? to_a.max : @x ? to_a.max(n[0]) : to_a.last(n[0]).reverse if f.nil?
      return n.empty? ? to_a.max { |a, b| f.call(a, b) } : to_a.max(n[0]) { |a, b| f.call(a, b) }
    end
    __sr_out_of_model("max of a Range that excludes a number") if @x
    return @b if @a.nil?
    __sr_less(@a, @b) > 0 ? nil : @b
  end
  def minmax(&f) = f.nil? ? [max, min].reverse : to_a.minmax { |a, b| f.call(a, b) }
  def cover?(v)
    return __sr_cover_range(v) if v.is_a?(Range) || v.is_a?(Range__sr_v)
    __sr_inside(v)
  end
  def __sr_inside(v)
    return false unless @a.nil? || __sr_less(@a, v) <= 0
    @b.nil? || (@x ? __sr_less(v, @b) < 0 : __sr_less(v, @b) <= 0)
  end
  def __sr_cover_range(r)
    a = r.begin
    b = r.end
    return false if !@b.nil? && b.nil?
    return false if !@a.nil? && a.nil?
    return false if !a.nil? && !b.nil? && (r.exclude_end? ? __sr_less(a, b) >= 0 : __sr_less(a, b) > 0)
    return false if !a.nil? && !cover?(a)
    return !b.nil? || !@x || r.exclude_end? if @b.nil?
    return true if b.nil?
    c = __sr_compare(@b, b)
    return false if c.nil?
    return c >= 0 if @x == r.exclude_end?
    return c > 0 if @x
    return true if c >= 0
    __sr_out_of_model("cover? of a Range that excludes its end")
  end
  def ===(v) = __sr_inside(v)
  def include?(v)
    return __sr_inside(v) if [@a, @b].any? { |e| e.is_a?(Numeric) || __sr_time?(e) || __sr_int?(e) } || (@a.nil? && @b.nil? && (v.is_a?(Numeric) || __sr_time?(v)))
    if @a.is_a?(String) && @b.is_a?(String)
      return false unless v.is_a?(String)
      return true if !@x && v == @b && [@a, @b].all? { |s| s.bytesize == 1 && s.ord < 128 }
      __sr_strings { |s| return true if s == v }
      return false
    end
    raise(TypeError, "cannot determine inclusion in beginless/endless ranges") if @a.nil? || @b.nil?
    self.each { |e| return true if e == v }
    false
  end
  def member?(v) = include?(v)
  def step(*n)
    raise(ArgumentError, "wrong number of arguments (given #{n.size}, expected 0..1)") if n.size > 1
    word = @a.is_a?(String) || @a.is_a?(Symbol)
    raise(ArgumentError, "step is required for non-numeric ranges") if n.empty? && !word && !@a.is_a?(Numeric)
    s = n.empty? ? 1 : n[0]
    __sr_out_of_model("step of a Range between numbers and Rational values") if @a.is_a?(Numeric) || @b.is_a?(Numeric)
    if @a.nil?
      raise(ArgumentError, block_given? ? "#step iteration for beginless ranges is meaningless" : "#step for non-numeric beginless ranges is meaningless")
    end
    return __sr_enum_shown(Enumerator.new { |y| self.step(s) { |v| y << v } }, [self, :step, *n]) unless block_given?
    if word && s.is_a?(Integer) && s >= -4611686018427387904 && s < 4611686018427387904
      i = 0
      self.each do |v|
        yield v if i == 0 || (s > 0 && i % s == 0)
        i += 1
      end
    elsif @b.nil?
      v = @a
      while true
        yield v
        v += s
      end
    else
      d = __sr_less(@a, @b)
      if d == 0
        yield @a unless @x
      elsif d == __sr_less(@a, @a + s)
        v = @a
        c = __sr_less(v, @b)
        while c == d || (c == 0 && !@x)
          yield v
          break if c == 0
          v += s
          c = __sr_less(v, @b)
        end
      end
    end
    self
  end
  def __sr_empty?(a, b, x)
    c = __sr_less(a, b)
    c > 0 || (c == 0 && x)
  end
  def bsearch = raise(TypeError, "can't do binary search for #{@a.class}")
  def overlap?(r)
    raise(TypeError, "wrong argument type #{r.class} (expected Range)") unless r.is_a?(Range) || r.is_a?(Range__sr_v)
    a = r.begin
    b = r.end
    y = r.exclude_end?
    return false if !a.nil? && !@b.nil? && __sr_empty?(a, @b, @x)
    return false if !@a.nil? && !b.nil? && __sr_empty?(@a, b, y)
    if !@a.nil? && !a.nil?
      c = @a <=> a
      return false if c.nil?
      return true if c == 0
    elsif @a.nil? && !@b.nil? && a.nil?
      return b.nil? || !(@b <=> b).nil?
    end
    !(!@a.nil? && !@b.nil? && __sr_empty?(@a, @b, @x)) && !(!a.nil? && !b.nil? && __sr_empty?(a, b, y))
  end
  def __sr_shown = "#{@a}#{@x ? "..." : ".."}#{@b}"
  def inspect = "#{@a.nil? && !@b.nil? ? "" : @a.inspect}#{@x ? "..." : ".."}#{@b.nil? && !@a.nil? ? "" : @b.inspect}"
  def __sr_same?(v) = v.is_a?(Range__sr_v) && @x == v.exclude_end? && @a == v.begin && @b == v.end
  def ==(v) = __sr_same?(v)
  def <=>(v) = __sr_same?(v) ? 0 : nil
  def eql?(v) = v.is_a?(Range__sr_v) && @x == v.exclude_end? && @a.eql?(v.begin) && @b.eql?(v.end)
  def __sr_key(e) = e
  def hash = [__sr_key(@a), __sr_key(@b), @x].hash
end
