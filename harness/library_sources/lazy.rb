# 変数に入れたり渡したりする Enumerator::Lazy の代わりのクラスを、spinelean の Ruby で書いたもの（docs/decisions/2026-12-25-small-forms.md）。
# `@walk` は、値を1つずつ渡す先 k を受け取って元をたどる Proc。k が真を返したら、そこでやめる。1行に1つの文だけを書く。
class Lazy__sr
  # none は、`take(0)` を通ったかの印。CRuby 4.0.4 の `take(0)` は、後ろに each_with_index などがあると効かず、元の値がそのまま出てくる
  def initialize(walk, label, src, many, none = false)
    @walk = walk
    @label = label
    @src = src
    @many = many
    @none = none
    @size = nil
  end
  # size の答えを返す Proc を覚える。覚えていない段の size は、対象外で止める
  def sized(f)
    @size = f
    self
  end
  def size
    __sr_out_of_model("Lazy#size") if @size.nil?
    @size.call
  end
  def self.on(src)
    __sr_out_of_model("lazy of this value") unless src.is_a?(Array) || src.is_a?(Range) || src.is_a?(Hash) || src.is_a?(Enumerator) || src.is_a?(Set)
    raise(TypeError, "can't iterate from #{src.begin.class}") if src.is_a?(Range) && !src.begin.is_a?(Integer) && !src.begin.is_a?(String)
    many = [false]
    Lazy__sr.new(->(k) { src.is_a?(Enumerator) ? __sr_lazy_steps(src, many, k) : __sr_lazy_each(src, k) }, -> { "#<Enumerator::Lazy: #{src.inspect}>" }, src, many).sized(-> { src.is_a?(Range) && src.begin.is_a?(String) ? nil : src.size })
  end
  # name は段の名前か、表示するときに名前を作る Proc（zip に渡した配列は、後から変わるかもしれない）。
  # many は、元の Enumerator が一度に2つ以上の値を渡したかの印。値を変えない段は同じ印を使う。src は、ブロックつきの each が返すもの
  def stage(name, walk, many = [false], src = nil, none = @none)
    label = @label
    Lazy__sr.new(walk, -> { "#<Enumerator::Lazy: #{label.call}:#{name.is_a?(Proc) ? name.call : name}>" }, src, many, none)
  end
  # 一度に2つ以上の値を渡されたとき、引数が1つのブロックが最初の値だけを受け取るか配列を受け取るかは、メソッドごとに違う
  def got(f, x)
    __sr_out_of_model("a block of Lazy that takes one of several values") if @many[0] && (f.arity < 2 || f.lambda?)
    f.call(x)
  end
  def inspect = @label.call
  def map(&f)
    raise(ArgumentError, "tried to call lazy map without a block") if f.nil?
    w = @walk
    stage("map", ->(k) { w.call(->(x) { k.call(got(f, x)) }) }).sized(-> { size })
  end
  def collect(&f)
    raise(ArgumentError, "tried to call lazy map without a block") if f.nil?
    w = @walk
    stage("collect", ->(k) { w.call(->(x) { k.call(got(f, x)) }) }).sized(-> { size })
  end
  def select(&f)
    raise(ArgumentError, "tried to call lazy select without a block") if f.nil?
    w = @walk
    stage("select", ->(k) { w.call(->(x) { got(f, x) ? k.call(x) : false }) }, @many).sized(-> { nil })
  end
  def filter(&f)
    raise(ArgumentError, "tried to call lazy select without a block") if f.nil?
    w = @walk
    stage("filter", ->(k) { w.call(->(x) { got(f, x) ? k.call(x) : false }) }, @many).sized(-> { nil })
  end
  def reject(&f)
    raise(ArgumentError, "tried to call lazy reject without a block") if f.nil?
    w = @walk
    stage("reject", ->(k) { w.call(->(x) { got(f, x) ? false : k.call(x) }) }, @many).sized(-> { nil })
  end
  def filter_map(&f)
    raise(ArgumentError, "tried to call lazy filter_map without a block") if f.nil?
    w = @walk
    stage("filter_map", ->(k) { w.call(->(x) { (y = got(f, x)) ? k.call(y) : false }) }).sized(-> { nil })
  end
  def flat_map(&f)
    raise(ArgumentError, "tried to call lazy flat_map without a block") if f.nil?
    w = @walk
    stage("flat_map", ->(k) { w.call(->(x) { __sr_lazy_flat(got(f, x), k) }) }).sized(-> { nil })
  end
  def take_while(&f)
    raise(ArgumentError, "tried to call lazy take_while without a block") if f.nil?
    w = @walk
    stage("take_while", ->(k) { w.call(->(x) { got(f, x) ? k.call(x) : true }) }, @many).sized(-> { nil })
  end
  def drop_while(&f)
    raise(ArgumentError, "tried to call lazy drop_while without a block") if f.nil?
    w = @walk
    stage("drop_while", ->(k) { on = false; w.call(->(x) { on = true if !on && !got(f, x); on ? k.call(x) : false }) }, @many).sized(-> { nil })
  end
  def take(n)
    __sr_out_of_model("Lazy#take with a value other than an Integer") unless n.is_a?(Integer)
    raise(ArgumentError, "attempt to take negative size") if n.negative?
    w = @walk
    stage("take(#{n})", ->(k) { i = 0; n.zero? ? nil : w.call(->(x) { i += 1; k.call(x) || i >= n }) }, @many, nil, @none || n.zero?).sized(-> { (m = size).nil? ? nil : m < n ? m : n })
  end
  def drop(n)
    __sr_out_of_model("Lazy#drop with a value other than an Integer") unless n.is_a?(Integer)
    raise(ArgumentError, "attempt to drop negative size") if n.negative?
    w = @walk
    stage("drop(#{n})", ->(k) { i = 0; w.call(->(x) { i += 1; i > n ? k.call(x) : false }) }, @many).sized(-> { (m = size).nil? ? nil : m > n ? m - n : 0 })
  end
  def uniq(&f)
    w = @walk
    stage("uniq", ->(k) { seen = {}; w.call(->(x) { y = f.nil? ? x : got(f, x); seen.key?(y) ? false : (seen[y] = true; k.call(x)) }) }, @many).sized(-> { nil })
  end
  def compact
    w = @walk
    stage("compact", ->(k) { w.call(->(x) { x.nil? ? false : k.call(x) }) }, @many).sized(-> { nil })
  end
  def with_index(n = 0, &f) = numbered("with_index(#{n.inspect})", n, f, nil)
  def each_with_index(&f)
    __sr_out_of_model("Lazy#each_with_index after take(0)") if @none
    return numbered("each_with_index", 0, nil, @src) if f.nil?
    i = -1
    @walk.call(->(x) { i += 1; f.call(x, i); false })
    @src
  end
  def each(*a, &f)
    __sr_out_of_model("Lazy#each with arguments") unless a.empty?
    return self if f.nil?
    @walk.call(->(x) { got(f, x); false })
    @src
  end
  def each_slice(n, &f)
    __sr_out_of_model("Lazy#each_slice with a block or a value other than a positive Integer") unless n.is_a?(Integer) && n.positive? && f.nil?
    w = @walk
    stage("each_slice(#{n})", ->(k) { ys = []; stop = false; w.call(->(x) { ys << x; ys.size < n ? false : (zs = ys; ys = []; stop = k.call(zs)) }); k.call(ys) unless stop || ys.empty? }, [false], self, false)
  end
  def each_cons(n, &f)
    __sr_out_of_model("Lazy#each_cons with a block or a value other than a positive Integer") unless n.is_a?(Integer) && n.positive? && f.nil?
    w = @walk
    stage("each_cons(#{n})", ->(k) { ys = []; w.call(->(x) { ys.shift if ys.size == n; ys << x; ys.size < n ? false : k.call(ys.dup) }) }, [false], self, false)
  end
  def chunk_while(&f)
    raise(ArgumentError, "tried to create Proc object without a block") if f.nil?
    w = @walk
    Lazy__sr.new(->(k) { ys = []; stop = false; w.call(->(x) { ys.empty? || f.call(ys[-1], x) ? (ys << x; false) : (zs = ys; ys = [x]; stop = k.call(zs)) }); k.call(ys) unless stop || ys.empty? }, -> { __sr_out_of_model("inspect of Lazy#chunk_while") }, nil, [false])
  end
  def slice_when(&f)
    raise(ArgumentError, "wrong number of arguments (given 0, expected 1)") if f.nil?
    chunk_while { |x, y| !f.call(x, y) }
  end
  def numbered(name, n, f, src)
    __sr_out_of_model("Lazy#with_index with a value other than an Integer") unless n.is_a?(Integer)
    w = @walk
    stage(name, ->(k) { i = n - 1; w.call(->(x) { i += 1; f.nil? ? k.call([x, i]) : (f.call(x, i); k.call(x)) }) }, [f.nil?], src).sized(-> { size })
  end
  def zip(*ys, &f)
    __sr_out_of_model("Lazy#zip with a block or a value other than an Array") unless f.nil? && ys.all? { |y| y.is_a?(Array) }
    w = @walk
    stage(-> { "zip(#{ys.map { |y| y.inspect }.join(", ")})" }, ->(k) { i = -1; w.call(->(x) { i += 1; k.call([x] + ys.map { |y| y[i] }) }) }).sized(-> { size })
  end
  def to_a
    out = []
    @walk.call(->(x) { out << x; false })
    out
  end
  def force = to_a
  def first(n = :__sr_unset)
    out = []
    if n == :__sr_unset
      @walk.call(->(x) { out << x; true })
      return out[0]
    end
    __sr_out_of_model("Lazy#first with a value other than an Integer") unless n.is_a?(Integer)
    raise(ArgumentError, "attempt to take negative size") if n.negative?
    @walk.call(->(x) { out << x; out.size >= n }) unless n.zero?
    out
  end
  def include?(v)
    hit = false
    @walk.call(->(x) { hit = true if x == v; hit })
    hit
  end
  def find(*a, &f)
    __sr_out_of_model("Lazy#find with arguments") unless a.empty?
    __sr_out_of_model("Lazy#find without a block") if f.nil?
    out = nil
    @walk.call(->(x) { got(f, x) ? (out = x; true) : false })
    out
  end
  def find_index(*a, &f)
    __sr_out_of_model("Lazy#find_index without a block or a value") if f.nil? && a.empty?
    __sr_out_of_model("Lazy#find_index after take(0)") if @none
    i = -1
    hit = false
    @walk.call(->(x) { i += 1; hit = true if a.empty? ? got(f, x) : x == a[0]; hit })
    hit ? i : nil
  end
  def any?(*a, &f)
    __sr_out_of_model("Lazy#any? with arguments") unless a.empty?
    hit = false
    @walk.call(->(x) { hit = true if f.nil? ? x : got(f, x); hit })
    hit
  end
  def all?(*a, &f)
    __sr_out_of_model("Lazy#all? with arguments") unless a.empty?
    miss = false
    @walk.call(->(x) { miss = true unless f.nil? ? x : got(f, x); miss })
    !miss
  end
  def none?(*a, &f) = !any?(*a, &f)
  def sum(n = 0, &f) = f.nil? ? to_a.sum(n) : to_a.sum(n) { |x| got(f, x) }
  def count(*a, &f)
    __sr_out_of_model("Lazy#count with arguments") unless a.empty?
    f.nil? ? to_a.count : to_a.count { |x| got(f, x) }
  end
  def min(*a, &f)
    __sr_out_of_model("Lazy#min with arguments") unless a.empty?
    f.nil? ? to_a.min : to_a.min { |x, y| f.call(x, y) }
  end
  def max(*a, &f)
    __sr_out_of_model("Lazy#max with arguments") unless a.empty?
    f.nil? ? to_a.max : to_a.max { |x, y| f.call(x, y) }
  end
  def sort(&f) = f.nil? ? to_a.sort : to_a.sort { |x, y| f.call(x, y) }
  def sort_by(&f)
    __sr_out_of_model("Lazy#sort_by without a block") if f.nil?
    to_a.sort_by { |x| got(f, x) }
  end
  def min_by(*a, &f)
    __sr_out_of_model("Lazy#min_by with arguments") unless a.empty?
    __sr_out_of_model("Lazy#min_by without a block") if f.nil?
    to_a.min_by { |x| got(f, x) }
  end
  def max_by(*a, &f)
    __sr_out_of_model("Lazy#max_by with arguments") unless a.empty?
    __sr_out_of_model("Lazy#max_by without a block") if f.nil?
    to_a.max_by { |x| got(f, x) }
  end
  def minmax(&f)
    __sr_out_of_model("Lazy#minmax with a block") unless f.nil?
    to_a.minmax
  end
  def group_by(&f)
    __sr_out_of_model("Lazy#group_by without a block") if f.nil?
    to_a.group_by { |x| got(f, x) }
  end
  def partition(&f)
    __sr_out_of_model("Lazy#partition without a block") if f.nil?
    to_a.partition { |x| got(f, x) }
  end
  def tally(*a)
    __sr_out_of_model("Lazy#tally with arguments") unless a.empty?
    to_a.tally
  end
  def to_h(&f) = f.nil? ? to_a.to_h : to_a.to_h { |x| got(f, x) }
  def to_set = to_a.to_set
  def each_with_object(memo, &f)
    __sr_out_of_model("Lazy#each_with_object after take(0)") if @none
    __sr_out_of_model("Lazy#each_with_object without a block") if f.nil?
    @walk.call(->(x) { f.call(x, memo); false })
    memo
  end
  def inject(first = :__sr_unset, &f)
    __sr_out_of_model("Lazy#inject without a block") if f.nil?
    first == :__sr_unset ? to_a.inject { |x, y| f.call(x, y) } : to_a.inject(first) { |x, y| f.call(x, y) }
  end
  def reduce(first = :__sr_unset, &f)
    __sr_out_of_model("Lazy#reduce without a block") if f.nil?
    first == :__sr_unset ? to_a.inject { |x, y| f.call(x, y) } : to_a.inject(first) { |x, y| f.call(x, y) }
  end
end

def __sr_lazy_each(src, k)
  src.each { |x| break if k.call(x) }
  nil
end

# Enumerator は、一度に渡した2つ以上の値を1つの配列にして受け取る。each_slice のように配列を1つ渡したのとは、名前で見分ける
def __sr_lazy_steps(src, many, k)
  src.with_index do |x, i|
    many[0] = true if x.is_a?(Array) && src.inspect.match?(/_index|with_object|each_pair|Generator/)
    break if k.call(x)
  end
  nil
end

def __sr_lazy_flat(y, k)
  return k.call(y) unless y.is_a?(Array) || y.is_a?(Lazy__sr)
  stop = false
  (y.is_a?(Array) ? y : y.to_a).each { |z| break if (stop = k.call(z)) }
  stop ? true : false
end

def __sr_lazy(x) = x.is_a?(Lazy__sr) ? x : Lazy__sr.on(x)
