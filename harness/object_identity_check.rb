# frozen_string_literal: true

# ものの同一性（`equal?`）・`frozen?`・`encoding`・`==` のランダムな差分テスト（docs/decisions/2026-12-27-object-identity.md）。
#
# 7つの種類のプログラムを作る。
# - made: 組み込みのメソッドが返す String（`:a.name`・`nil.to_s`・`m[0]`・`h.keys[0]` など。意味論の表 `strMade`）が、同じ値の
#   ほかの String と同じオブジェクトか、凍結しているか、書き換えられるか
# - errors: 投げた例外・`$!`・`cause`・`exception` の値が同じオブジェクトか
# - nested: `==` を定義したクラスのオブジェクトを、配列・Hash・Struct に入れて比べ、探す。`==` を呼んだ順も出力する
# - encoding: 計算した String の `encoding`
# - sets: Set の演算に、`each` の途中で受け手の Set を読み書きする Enumerable を渡す（`merge` は、その後ろにも引数を続ける）。`select!`・`map!` などは、ブロックの中で受け手を読み書きする
# - merges: `merge`・`update` のブロックと、Hash の `each`・`transform_keys!` などのブロックの中で、受け手（と引数）の Hash を書き換える
#   （docs/decisions/2026-12-27-merge-block-mutation.md）
# - searches: 配列を探すメソッドの途中で、`==` がその配列を読む・例外を投げる
# 1本ずつ CRuby と意味論（CRuby モード）で比べ、意味論の対象外で止まったものは数えない（ASCII だけの String の `encoding` は、
# CRuby では UTF-8 と US-ASCII を区別しないので、いつも対象外）。意味論（Spinel モード）で止まらなかったものは、
# 種類ごとに1つのプログラムにまとめて Spinel と比べる。
#
#   harness/object_identity_check.rb [--seed N] [--count N（種類ごとの数）] [--kind K（その種類だけ）]

require_relative "runners"

seed = 1
count = 40
only = nil
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--kind" then only = args.shift
  else abort "usage: harness/object_identity_check.rb [--seed N] [--count N] [--kind K]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }

HEADS = {
  "made" => "def id(x) = x\nclass Foo; end\n",
  "errors" => "class Own < StandardError; end\n",
  "encoding" => "class Foo; end\n",
  "searches" => <<~'RUBY',
    class Peek
      attr_reader :n

      def initialize(n, &f)
        @n = n
        @f = f
      end

      def ==(other)
        @f.call(@n)
        other.is_a?(Peek) && @n == other.n
      end
    end
  RUBY
  "sets" => <<~'RUBY',
    require "set"
    class Poking
      include Enumerable
      def initialize(*xs, &f)
        @xs = xs
        @f = f
      end

      def each
        @xs.each_with_index { |x, i| @f.call(x, i); yield x }
        @f.call(nil, @xs.size)
        self
      end
    end
  RUBY
  "merges" => <<~'RUBY',
    class Tag
      attr_reader :n, :serial
      def initialize(n)
        @n = n
        @serial = $serial = $serial.to_i + 1
      end
      def hash = @n.hash
      def eql?(o) = o.is_a?(Tag) && @n == o.n
      def ==(o) = eql?(o)
      def inspect = "T#{@n}-#{@serial}"
    end
  RUBY
  "nested" => <<~'RUBY'
    class Key
      attr_reader :n
      def initialize(n) = @n = n
      def ==(o)
        puts "#{@n} == #{o.is_a?(Key) ? o.n : o.inspect}"
        o.is_a?(Key) ? @n == o.n : @n == o
      end
      def inspect = "K#{@n}"
    end
    Pair = Struct.new(:a, :b)
    Item = Data.define(:a)
  RUBY
}.freeze

MADE = [
  ":ab.name", ":ab.to_s", ":ab.id2name", ":ab.inspect", ":ab[0]", ":ab.upcase", "true.to_s", "true.inspect", "false.to_s", "nil.to_s", "nil.inspect",
  "Foo.name", "Foo.to_s", "Foo.inspect", "Integer.name", "12.to_s", "12.inspect", "97.chr", "1.5.to_s", "(1..2).to_s", "Rational(1, 2).to_s", "[1, 2].to_s",
  "[1, 2].join", "[1].inspect", "{ a: 1 }.to_s", "{ \"ab\" => 1 }.keys[0]", "{ \"ab\" => 1 }.key(1)", "\"ab\".match(/b/)[0]", "\"ab\".match(/b/).pre_match",
  "\"ab\".match(/b/).string", "\"ab\".upcase", "\"ab\"[0]", "\"ab\" + \"c\"", "\"ab\" * 2", "\"ab\"", "\"ab\".freeze", "-\"ab\"", "\"ab\".dup", "+\"ab\"",
  "-(\"a\" + \"b\")", "-1.to_s", "-true.to_s", "id(:ab).name", "id(nil).to_s", "id(12).to_s", "id(:ab).to_s", "id(\"ab\").to_s", "String(12)", "String(\"ab\")", "\"%d\" % 3"
].freeze
SIDE = ["\"ab\"", ":ab.name", "true.to_s", "\"\"", "Foo.name", "-\"ab\"", "\"true\""].freeze
CATCH = ["raise e", "raise Own", "raise Own, \"m\"", "raise e, \"other\"", "raise e.exception", "raise e.exception(\"x\")", "raise \"text\"", "Integer(\"z\")", "raise Own.new(\"n\")", "nil.foo", "1 / 0"].freeze
KEYS = %w[Key.new(1) Key.new(2) 1 2 "s" nil].freeze

made = lambda do
  a, b = pick.(MADE), rng.rand(3).zero? ? pick.(SIDE) : nil
  b ||= a
  out = "a = #{a}\nb = #{b}\np a.equal?(b), a.equal?(a)\n"
  out += "p a.frozen?, b.frozen?\n" if rng.rand(3) > 0
  out += "p (-a).equal?(-b)\n" if rng.rand(3).zero?
  out += "begin\n  a << \"!\"\nrescue FrozenError\n  puts \"frozen\"\nend\np a, b\n" if rng.rand(3).zero?
  out
end

errors = lambda do
  own = pick.(%w[Own StandardError])
  <<~RUBY
    e = #{own}.new("first")
    begin
      begin
        #{pick.(CATCH).gsub("Own", own)}
      rescue StandardError => x
        p x.equal?(e), $!.equal?(x), x.class
        #{pick.(["raise", "raise x", "raise e", "raise #{own}, \"second\"", "p x.exception.equal?(x)", "p x.exception(\"y\").equal?(x)", "p x.frozen?"])}
      end
    rescue StandardError => y
      p y.equal?(x), y.equal?(e), y.cause.equal?(x), y.cause.equal?(e), y.class
    end
    p x.equal?(x), x.equal?(y)
  RUBY
end

nested = lambda do
  k = -> { pick.(KEYS) }
  box = lambda do |d|
    case rng.rand(d > 1 ? 1 : 5)
    when 0 then k.()
    when 1 then "[#{box.(d + 1)}, #{box.(d + 1)}]"
    when 2 then "{ a: #{box.(d + 1)}, b: #{box.(d + 1)} }"
    when 3 then "Pair.new(#{box.(d + 1)}, #{box.(d + 1)})"
    else "Item.new(a: #{box.(d + 1)})"
    end
  end
  twin = ->(s) { rng.rand(2).zero? ? s : s.sub("1", "2") }
  x = box.(0)
  xs = "[#{box.(1)}, #{x}, #{twin.(x)}]"
  h = "{ a: #{box.(1)}, b: #{x} }"
  ask = pick.([
    "x == y", "x != y", "x == x", "xs.include?(y)", "xs.index(y)", "xs.rindex(y)", "xs.count(y)", "xs.find_index(y)", "h.value?(y)", "h.key(y)", "h.rassoc(y)",
    "[[y, 1], [x, 2]].assoc(x)", "[[1, x], [2, y]].rassoc(y)", "(case x when y then :hit else :miss end)", "(case x; in ^y then :hit; else :miss; end)",
    "xs.delete(y)", "xs.member?(y)", "xs == [x, x, y]", "h == { b: y, a: x }", "xs.any?([y])", "xs.none?([y])", "xs.all?([y])", "xs.one?([y])", "xs.grep([y])"
  ])
  "x = #{x}\ny = #{twin.(x)}\nxs = #{xs}\nh = #{h}\np #{ask}\np xs.size\n"
end

encoding = lambda do
  a = pick.(["\"ab\"", "\"é\"", "12.to_s", ":ab.name", "[1, 2].join", "\"a\" + 1.to_s", "\"\#{1}\"", "[1].inspect", "\"ab\".b", "\"ab\".upcase", "nil.to_s", "\"ab\"[0]", "1.5.to_s",
             "[\"a\", 1].join(\"-\")", "String.new", "String.new(\"ab\")", "97.chr", "\"x\" * 2", "\"a b\".split[0]", "\"%d\" % 1", "\"%s\" % \"é\"", "Foo.name", "[].join", "\"\".dup"])
  "a = #{a}\np a.encoding#{pick.(["", " == Encoding::UTF_8", ".name", ".to_s"])}\np a\n"
end

MEMBERS = %w[1 2 3 4 5 nil [1,2] :a 2.0].freeze
sets = lambda do
  list = ->(n) { Array.new(rng.rand(0..n)) { pick.(MEMBERS) }.join(", ") }
  op = pick.(%w[| + union - difference & intersection ^ merge subtract replace intersect? disjoint?])
  act = pick.(["t << 7", "t.delete(2)", "t.clear", "t.merge([4, 8])", "t.subtract([1, 3])", "raise \"stop\"", "t.compare_by_identity", "p t", "t.replace([2, 9])", "t.freeze", "t.freeze", "h[t] = :v",
               "t.select! { |z| z != 1 }", "p t.size"])
  # `merge` は、受け手を書き換える引数の後にも引数を続ける。凍結した後と Hash のキーにした後に足す形を、4本に1本は作る
  # （どちらも、最後の要素を渡した後にする。先にすると、その引数の要素で止まることがある）
  late = rng.rand(4).zero?
  given = Array.new(rng.rand(0..(late ? 1 : 4))) { pick.(MEMBERS) }
  op, act = "merge", pick.(["t.freeze", "h[t] = :v"]) if late
  more = -> { op == "merge" ? Array.new(late ? 1 + rng.rand(2) : rng.rand(3)) { ", #{pick.(["[#{list.(2)}]", "Set[#{list.(2)}]", "7..8", "o"])}" }.join : "" }
  <<~RUBY
    h = {}
    t = Set[#{list.(4)}]
    #{"t.compare_by_identity" if rng.rand(5).zero?}
    o = Poking.new(#{given.join(", ")}) { |x, i| #{act} if i == #{late ? given.size : rng.rand(3)} }
    begin
      p t.#{!late && rng.rand(3).zero? ? "#{pick.(%w[select! filter! reject! delete_if keep_if map! collect!])} { |x| i = x; #{act} if x == #{rng.rand(1..3)}; #{pick.(["x != 1", "x == 2", "x.nil?", "[x]"])} }" : "#{op}(o#{more.()})"}
    rescue => e
      p e.class
    end
    p t, t.frozen?, t.compare_by_identity?, h.key?(t), h[t]
  RUBY
end

HASH_KEYS = [":a", ":b", ":c", "1", "2", "\"s\"", "[1]", "[[1]]", "Tag.new(1)", "Tag.new(2)", "nil"].freeze
merges = lambda do
  keys = HASH_KEYS.sample(4, random: rng)
  # `eql?` で同じでも別のオブジェクトのキーを、2本に1本は受け手と引数の両方に入れる（ブロックに渡るのは受け手のキー）
  keys |= [twin = pick.(["[1]", "[[1]]", "Tag.new(1)", "Tag.new(1)"])] if rng.rand(2).zero?
  hash = ->(n) { "{ #{Array.new(1 + rng.rand(n)) { |i| "#{i.zero? && twin || pick.(keys)} => #{rng.rand(1..9)}" }.uniq { _1.split(" => ")[0] }.join(", ")} }" }
  key = -> { pick.([*keys, "k", "k"]) }
  act = lambda do
    pick.(["h[#{key.()}] = 7", "h[#{key.()}] = 7", "h.delete(#{key.()})", "h.delete(#{key.()})", "h.clear", "h.shift", "h.freeze", "h.compact!", "h.rehash", "h.replace(#{hash.(2)})", "h.select! { |x, _| x != #{key.()} }",
           "h.reject! { |x, _| x == #{key.()} }", "h.update(#{hash.(3)})", "h.update(#{hash.(2)}, h)", "h.select! { |x, _| h.freeze; x == #{key.()} }", "(k << 2 if k.is_a?(Array))", "(k[0] << 2 if k.is_a?(Array) && k[0].is_a?(Array))", "p k", "h.merge!(#{hash.(2)}) { |_, a, b| a + b }", "o[#{key.()}] = 8", "o.delete(#{key.()})", "o.clear", "raise \"stop\"", "p h", "break",
           "h.store(#{key.()}, 6)", "p h.size, h.key?(#{key.()})", "h = { a: 5 }"])
  end
  body = -> { Array.new(1 + rng.rand(2)) { "#{act.()}#{" if (n += 1) == #{rng.rand(1..2)}" if rng.rand(3).zero?}" }.join("; ") }
  call = case rng.rand(8)
         when 0..2 then "h.#{pick.(%w[update merge! update merge])}(o#{", #{hash.(3)}" if rng.rand(3).zero?}#{", h" if rng.rand(5).zero?}) { |k, a, b| #{body.()}; #{pick.(["b", "a + b", "[k, a, b]", "[k, a, b]", "h.size"])} }"
         when 3 then "h.each { |k, v| #{body.()} }"
         when 4 then "h.#{pick.(%w[transform_values! each_key each_value])} { |k| #{body.()}; 3 }"
         when 5, 6 then "h.#{pick.(%w[select! filter! keep_if reject! delete_if])} { |k, v| #{body.()}; #{pick.(["true", "false", "nil", "v > 4", "k == #{keys[0]}"])} }"
         else "h.transform_keys! { |k| #{body.()}; #{pick.(["k", ":z", "[k]"])} }"
         end
  <<~RUBY
    n = 0
    g = h = #{hash.(4)}
    o = #{hash.(4)}
    begin
      p(#{call})
    rescue => e
      p e.class
    end
    p g, h, o, g.frozen?, #{keys.map { |k| "g[#{k}]" }.join(", ")}
  RUBY
end

searches = lambda do
  show = pick.(["x.n", "x[0].n"])
  wrap = ->(s) { show == "x.n" ? s : "[#{s}]" }
  f = pick.(["delete", "delete", "delete", "include?", "index", "rindex", "count", "member?", "find_index"])
  act = pick.(["p l.map { |x| #{show} }", "raise \"stop\" if n == #{rng.rand(1..3)}", "p n"])
  <<~RUBY
    l = []
    [#{Array.new(rng.rand(1..6)) { rng.rand(1..3) }.join(", ")}].each { |k| l << #{wrap.("Peek.new(k) { |n| #{act} }")} }
    #{"l.freeze" if rng.rand(4).zero?}
    q = #{wrap.("Peek.new(#{rng.rand(1..4)}) { |n| p [:q, n] }")}
    begin
      r = l.#{f}(q)
      p #{f == "delete" ? "r.nil?" : "r"}
    rescue => e
      p e.class
    end
    p l.map { |x| #{show} }
  RUBY
end

# Spinel のバグに当たる形（報告候補）。CRuby とだけ比べる: 自作の例外クラスのオブジェクトを raise すると別のオブジェクトになる、
# Rational の to_s の結果に << を使うと中身が消える、
# transform_keys!・replace のあるブロックで受け手の変数に代入すると TypeError になる、
# 中身を書き換えた Array のキーを reject! などで消すと終わらない
SPINEL_BUGS = [/Own/, /Rational.*<<|<<.*Rational/m, /\bh = \{ a: 5 \}/,
               /k(?:\[0\])? << 2.*h\.(?:select!|reject!)|h\.(?:select!|filter!|keep_if|reject!|delete_if).*k(?:\[0\])? << 2/].freeze

KINDS = { "made" => made, "errors" => errors, "nested" => nested, "encoding" => encoding, "merges" => merges, "searches" => searches, "sets" => sets }.select { |k, _| only.nil? || k == only }.freeze
abort "object-identity-check: --kind #{only} という種類はない" if KINDS.empty?
join = ->(kind, cases) { HEADS[kind] + cases.each_with_index.map { |c, i| "def case#{i}\n#{c.gsub(/^(?=.)/, '  ')}end\nputs \"case#{i}\"\ncase#{i}\n" }.join }

build = File.join(ROOT, "build", "object_identity_check")
FileUtils.mkdir_p(build)
bad = 0
compare = lambda do |label, path, expected, actual|
  next if actual.to_h == expected.to_h

  bad += 1
  puts "object-identity-check: #{label} が違う（#{path}）\n期待: #{expected.show[0, 400]}\n実際: #{actual.show[0, 400]}"
end
read = ->(src, path) { File.write(path, src) && JSON.generate(SpinelAst.program(src, path)) }

kept = Hash.new { |h, k| h[k] = [] }
agreed = KINDS.to_h { |k, _| [k, 0] }
queue = Queue.new
KINDS.each { |kind, one| count.times { |i| queue << [kind, i, one.call] } }
lock = Mutex.new
Array.new(3) do
  Thread.new do
    until (kind, i, body = (queue.pop(true) rescue nil)).nil?
      path = File.join(build, "#{seed}_#{kind}_#{i}.rb")
      json = lock.synchronize do
        read.(join.(kind, [body]), path)
      rescue SpinelAst::Unsupported
        nil
      end
      next if json.nil?

      want = run_cruby(path, timeout: 30)
      got = run_lean(json, "cruby", timeout: 60)
      spinel = run_lean(json, "spinel", timeout: 60)
      lock.synchronize do
        kept[kind] << body unless spinel.exc == "LeanOutOfModel" || SPINEL_BUGS.any? { body.match?(_1) }
        next puts("object-identity-check: 時間切れで比べられない（#{path}）") if [want, got].any? { _1.exc == "Timeout" }
        next if got.stopped? && got.agrees?(want)

        compare.("CRuby と意味論(cruby)", path, want, got)
        agreed[kind] += 1
      end
    end
  end
end.each(&:join)

# まとめると、ほかのプログラムの書き方で値の流れが変わり、対象外で止まることや、Spinel がコンパイルできないことがある。
# そのときは半分に分けて比べる
together = lambda do |kind, cases, part = ""|
  path = File.join(build, "#{seed}_all_#{kind}#{part}.rb")
  halves = -> { cases.size == 1 ? 0 : cases.each_slice((cases.size + 1) / 2).each_with_index.sum { |half, i| together.(kind, half, "#{part}_#{i}") } }
  got = run_lean(read.(join.(kind, cases), path), "spinel", timeout: 120)
  want = run_spinel(path, build, timeout: 120)
  next halves.() if want.exc.to_s.start_with?("SpinelCompileError") || [want, got].any? { _1.exc == "Timeout" }
  # 対象外で止まったときも、止まる前の出力は比べる
  next halves.() if got.stopped? && got.agrees?(want)

  compare.("Spinel と意味論(spinel)", path, want, got)
  cases.size
end
with_spinel = kept.to_h { |kind, cases| [kind, together.(kind, cases)] }
abort "object-identity-check: 失敗（#{bad} 件）" unless bad.zero?
abort "object-identity-check: 比べられたプログラムが少なすぎる（#{agreed}、#{with_spinel}）" if KINDS.keys.any? { |k| agreed[k] * 3 < count || with_spinel[k].to_i * 5 < count }
puts "object-identity-check: ok（種類ごとに #{count} 本のうち、意味論の対象外を除く #{agreed.map { |k, n| "#{k} #{n}" }.join("・")} 本で一致。Spinel とは #{with_spinel.map { |k, n| "#{k} #{n}" }.join("・")} 本）"
