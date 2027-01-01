# 組み込みの Random・rand・shuffle・sample の代わり（docs/decisions/2026-12-25-random-input.md）。source_rewrite_random_draws.rb が、使うファイルの
# 先頭に置く。乱数の値は、外から渡す 0 以上の整数の列（`__sr_random`。harness/ast.rb が定数 `$%random` に読む）を先頭から取り出して作る。
#
# 種を渡した乱数は、同じ種から同じ順に同じ取り出し方をすれば同じ値になる。どの種でも、取り出し方が違えば値の間の関係はわからない。
# そこで、いままでの取り出し方を木の節で覚える。@at は { 取り出し方 => [取り出した整数の並び, 次の節] } で、まだない取り出し方のときだけ
# 新しい整数を取り出す。
class Random__sr_v
  def initialize(seed = :none)
    @seed = Random__sr.whole(seed)
    @at = seed == :none ? {} : Random__sr.start(@seed)
  end
  def seed
    __sr_out_of_model("the seed of a random generator made without a seed") if @seed == :none
    @seed
  end
  # 値が1通りしかない取り出し方（`rand(1)`・`[x].shuffle`・`bytes(0)` など）は、CRuby でも Spinel でも列を進めない
  def __sr_random_take(way, count)
    return [] if count == 0
    @at[way] = [Array.new(count) { Random__sr.draw }, {}] unless @at.key?(way)
    e = @at[way]
    @at = e[1]
    e[0]
  end
  def rand(*xs)
    raise(ArgumentError, "wrong number of arguments (given #{xs.size}, expected 0..1)") if xs.size > 1
    xs.empty? ? Random__sr.float(self) : Random__sr.own(self, xs[0])
  end
  def __sr_random_state = [@seed, @at]
  def bytes(n)
    raise(TypeError, "no implicit conversion of nil into Integer") if n.is_a?(NilClass)
    __sr_out_of_model("Random#bytes with a size that is not an Integer") unless n.is_a?(Integer)
    raise(ArgumentError, "negative string size (or size too big)") if n < 0
    s = "".b
    __sr_random_take("b#{n}", n).each { |x| s << x % 256 }
    s
  end
  def random_number(*xs)
    __sr_out_of_model("Random#random_number with an argument that is not a positive Integer") unless xs.empty? || (xs.size == 1 && xs[0].is_a?(Integer) && xs[0] > 0)
    rand(*xs)
  end
  def to_s = __sr_out_of_model("to_s with the address of an object")
  def inspect = __sr_out_of_model("inspect with the address of an object")
end
module Random__sr
  def self.draw
    x = __sr_random.shift
    __sr_out_of_model("more random numbers than the input has") if x.nil?
    x
  end
  def self.whole(seed)
    return seed if seed == :none || seed.is_a?(Integer)
    raise(TypeError, "no implicit conversion of String into Integer") if seed.is_a?(String)
    __sr_out_of_model("a random seed that is not an Integer") unless seed.is_a?(Float) && seed.finite?
    begin
      seed.to_i
    rescue RangeError
      # 64ビットに収まらない Float は、Spinel では、型が決まっていれば種になり、決まっていなければ RangeError になる
      __sr_out_of_model("a random seed that is a Float outside 64 bits")
    end
  end
  def self.start(seed)
    $__sr_random_seeds[seed] = {} unless $__sr_random_seeds.key?(seed)
    $__sr_random_seeds[seed]
  end
  def self.srand(seed)
    was = $__sr_random_main
    $__sr_random_main = Random__sr_v.new(seed)
    was.seed
  end
  def self.reseed(seed)
    $__sr_random_main = Random__sr_v.new(seed)
    nil
  end
  # 種もいままでの取り出し方も同じなら等しい。取り出し方だけが違うときは、等しいこともある（`rand(1)` など）
  def self.same(a, b)
    return true if a.equal?(b)
    s, x = a.__sr_random_state
    t, y = b.__sr_random_state
    __sr_out_of_model("comparing random generators made without a seed") if s == :none || t == :none
    __sr_out_of_model("comparing random generators with the same seed after different uses") if s == t && !x.equal?(y)
    s == t
  end
  def self.main = $__sr_random_main
  def self.float(g) = g.__sr_random_take("f", 1)[0] % 9007199254740992 / 9007199254740992.0
  def self.int(g, n) = n == 1 ? 0 : g.__sr_random_take("i#{n}", 1)[0] % n
  def self.kernel(x)
    raise(TypeError, "no implicit conversion of String into Integer") if x.is_a?(String)
    return range(main, x) if x.is_a?(Range)
    __sr_out_of_model("rand with an argument that is not a number") unless x.is_a?(Integer) || x.is_a?(Float)
    raise(FloatDomainError, x.nan? ? "NaN" : x > 0 ? "Infinity" : "-Infinity") if x.is_a?(Float) && !x.finite?
    n = x.to_i.abs
    n == 0 ? float(main) : int(main, n)
  end
  def self.own(g, x)
    raise(TypeError, "no implicit conversion of String into Integer") if x.is_a?(String)
    if x.is_a?(Range)
      v = range(g, x)
      raise(ArgumentError, "invalid argument - #{x}") if v.nil?
      return v
    end
    __sr_out_of_model("Random#rand with an argument that is not a number") unless x.is_a?(Integer) || (x.is_a?(Float) && x.finite?)
    raise(ArgumentError, "invalid argument - #{x}") if x < 0 || (x == 0 && x.is_a?(Integer))
    return int(g, x) if x.is_a?(Integer)
    x == 0 ? float(g) : float(g) * x
  end
  def self.range(g, r)
    lo = r.begin
    hi = r.end
    __sr_out_of_model("rand with a range that is not made of numbers") unless [lo, hi].all? { |x| x.is_a?(Integer) || (x.is_a?(Float) && x.finite?) }
    if lo.is_a?(Integer) && hi.is_a?(Integer)
      hi -= 1 if r.exclude_end?
      return hi < lo ? nil : lo if hi <= lo
      return lo + g.__sr_random_take("r#{lo},#{hi}", 1)[0] % (hi - lo + 1)
    end
    lo = lo.to_f
    size = hi.to_f - lo
    __sr_out_of_model("rand with a range that is too wide") unless size.finite?
    return nil if size < 0 || (size == 0 && r.exclude_end?)
    n = r.exclude_end? ? 9007199254740992 : 9007199254740993
    x = g.__sr_random_take("d#{lo},#{hi},#{r.exclude_end?}", 1)[0]
    x % n / 9007199254740992.0 * size + lo
  end
  def self.array(xs, name)
    raise(NoMethodError, "undefined method '#{name}' for nil") if xs.nil?
    # クラスの名前を切って書くのは、その名前のあるファイルを読まない書き換えを止めないため
    raise(NoMethodError, "undefined method '#{name}' for an instance of #{xs.class}") if xs.class.to_s == "Enum" + "erator"
    __sr_out_of_model("a random choice from a value that is not an Array") unless xs.is_a?(Array)
    xs
  end
  def self.source(g)
    __sr_out_of_model("random: with a value that is not a Random") unless g.is_a?(Random__sr_v)
    g
  end
  # 0 から n - 1 のうち、最初の k 個を選んだ並び
  def self.order(g, way, n, k)
    xs = Array.new(n) { |i| i }
    at = g.__sr_random_take(way, k < n ? k : [n - 1, 0].max)
    at.each_with_index do |x, i|
      j = i + x % (n - i)
      v = xs[i]
      xs[i] = xs[j]
      xs[j] = v
    end
    xs.take(k)
  end
  def self.shuffle(list, g)
    xs = array(list, "shuffle")
    order(source(g), "s#{xs.size}", xs.size, xs.size).map { |i| xs[i] }
  end
  def self.shuffle!(list, g)
    xs = array(list, "shuffle!")
    raise(FrozenError, "can't modify frozen Array: #{xs.inspect}") if xs.frozen?
    xs.replace(shuffle(xs, g))
  end
  def self.sample(list, g)
    xs = array(list, "sample")
    source(g)
    xs.empty? ? nil : xs[order(g, "p#{xs.size}", xs.size, 1)[0]]
  end
  # `srand(7); xs.sample(3)` と `xs.sample(3, random: Random.new(7))` は、Spinel では同じにならないので、取り出し方を分ける
  def self.sample_n(list, n, g)
    xs = array(list, "sample")
    raise(TypeError, "no implicit conversion of String into Integer") if n.is_a?(String)
    __sr_out_of_model("a random sample with a size that is not an Integer") unless n.is_a?(Integer)
    raise(ArgumentError, "negative sample number") if n < 0
    source(g)
    order(g, "n#{g.equal?(main) ? "m" : "g"}#{xs.size},#{n}", xs.size, n < xs.size ? n : xs.size).map { |i| xs[i] }
  end
end
