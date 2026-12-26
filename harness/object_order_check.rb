# frozen_string_literal: true

# ユーザーのクラスのオブジェクトを、並べ替え（sort・min・max・`<=>`）、inspect・join、Hash のキー・dig に使う形のランダムな差分テスト
# （docs/decisions/2026-12-26-object-order.md）。
#
# クラスは3つ: `<=>` を定義した K、Comparable も include した Q、`inspect` だけを定義した N。それぞれの `<=>` は、呼ばれた順がわかるように
# 相手を LOG に残し、比べられない相手には nil を返す。CRuby では値・例外・呼んだ順を意味論（CRuby モード）と比べる。Spinel は例外の文が CRuby と
# 違うので、値・例外のクラスと、並べ替えが呼んだ順を意味論（Spinel モード）と比べる。Spinel の `min`・`max` の向きはプログラムのほかの部分で変わり、
# 型の混ざった配列の `"a" <=> obj` は obj の `<=>` を呼ばないので、それらの順は比べない。
# 意味論が対象外で止まったもの（CRuby で3つ以上を並べ替える形など。順が libc で変わる）は、止まる前の出力だけを比べる。
#
#   harness/object_order_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 80
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/object_order_check.rb [--seed N] [--count N]"
  end
end

R = Random.new(seed)
def pick(xs) = xs.sample(random: R)

CLASSES = <<~RUBY
  LOG = []
  class K
    attr_reader :k, :t
    def initialize(k, t); @k = k; @t = t; end
    def <=>(o)
      LOG << "\#{t}\#{o.is_a?(K) ? o.t : "-"}"
      o.is_a?(K) ? k <=> o.k : nil
    end
    def inspect = "\#{k}\#{t}"
    def to_s = "k\#{k}"
  end
  class Q
    include Comparable
    attr_reader :k, :t
    def initialize(k, t); @k = k; @t = t; end
    def <=>(o) = o.is_a?(Q) ? k <=> o.k : nil
    def inspect = "q\#{k}\#{t}"
  end
  class N
    attr_reader :k, :t
    def initialize(k, t); @k = k; @t = t; end
    def inspect = "<\#{k.inspect}>"
  end
RUBY

TAGS = %w[a b c d e f].freeze
def object(klass = pick(%w[K K Q N]), tag = pick(TAGS)) = "#{klass}.new(#{R.rand(4)}, :#{tag})"
def plain = pick(["1", "2.5", '"a"', '"b"', ":a", "nil", "[1, 0]", "true"])
def value = R.rand(3).zero? ? plain : object

# 同じ種類の要素を並べることが多く、ときどき混ぜる
def list(size = R.rand(5).zero? ? R.rand(6) : R.rand(1..3))
  kind = R.rand(6)
  "[#{Array.new(size) { |i|
    case kind
    when 0 then value
    when 1, 2 then object("K", TAGS[i])
    when 3 then object("Q", TAGS[i])
    when 4 then "[#{R.rand(2)}, #{object("K", TAGS[i])}]"
    else R.rand(4).to_s
    end
  }.join(", ")}]"
end

BLOCKS = ["x <=> y", "y <=> x", "x.inspect <=> y.inspect", "0", "(x <=> y) || 0", "nil", "x.inspect.size <=> y.inspect.size"].freeze
KEYS = ["x", "x.inspect", "0", "[x]", "x.inspect.size"].freeze
ORDER = [
  -> { "xs.sort" }, -> { "xs.sort!" }, -> { "xs.min" }, -> { "xs.max" }, -> { "xs.minmax" }, -> { "xs.#{pick(%w[min max])}(#{R.rand(3)})" },
  -> { "xs.sort { |x, y| #{pick(BLOCKS)} }" }, -> { "xs.sort! { |x, y| #{pick(BLOCKS)} }" }, -> { "xs.sort_by { |x| #{pick(KEYS)} }" },
  -> { "xs.#{pick(%w[min max])} { |x, y| #{pick(BLOCKS)} }" }, -> { "xs.#{pick(%w[min_by max_by])} { |x| #{pick(KEYS)} }" },
  -> { "xs <=> #{list}" }, -> { "#{plain} <=> #{object}" }, -> { "#{object("Q")}.clamp(#{object("Q")}, #{object("Q")})" }
].freeze
SHOW = [
  -> { "xs.inspect" }, -> { "xs.join(#{pick(['"-"', '""', ""])})" }, -> { "{ xs => #{value} }.inspect" }, -> { "[xs, { a: #{value} }].to_s" },
  -> { "\"\#{xs} \#{#{value}.inspect}\"" }, -> { "[#{object("N")}, #{value}].inspect" }, -> { "{ #{object("N")} => #{value} }.to_s" }
].freeze
KEYED = [
  -> { "h = { o => 1, #{value} => 2 }; [h[o], h.key?(#{value}), h.size]" }, -> { "h = {}; h[o] = 1; h[o] = 2; h[#{value}] = 3; h" },
  -> { "{ a: [o, #{value}] }.dig(:a, #{R.rand(3)})" }, -> { "[[o, { b: #{value} }]].dig(0, 1, :b)" }, -> { "xs.uniq.size" },
  -> { "[o, o, #{value}].tally.size" }, -> { "[o, #{value}, o].group_by { |v| v }.keys" }, -> { "xs.index(o)" }, -> { "xs.include?(xs[0])" }
].freeze

# 同じ例を、CRuby と比べる文面と Spinel と比べる文面にする
def example(i)
  op = pick(pick([ORDER, ORDER, SHOW, KEYED])).call
  xs = list
  o = object
  { "cruby" => ['"#{e.class} #{e.message}"', "p LOG"], "spinel" => ["e.class", op.start_with?("xs.sort") && !xs.include?('"') ? "p LOG" : "LOG.clear"] }.transform_values do |error, log|
    <<~RUBY
      def case#{i}
        xs = #{xs}
        o = #{o}
        r = begin
          #{op}
        rescue => e
          #{error}
        end
        p r
        #{log}
        p xs
      end
      case#{i}
    RUBY
  end
end

build = File.join(ROOT, "build", "object_order_check")
FileUtils.mkdir_p(build)
work = Queue.new
count.times { |i| work << [i, example(i)] }
SLOTS = 4
SLOTS.times { work << nil }
bad = Queue.new
stops = Queue.new
Array.new(SLOTS) do
  Thread.new do
    while (i, bodies = work.pop)
      bodies.each do |mode, body|
        path = File.join(build, "order_#{seed}_#{i}_#{mode}.rb")
        File.write(path, CLASSES + body)
        json = JSON.generate(SpinelAst.program(File.read(path), path))
        want = mode == "cruby" ? run_cruby(path, timeout: 60) : run_spinel(path, build, timeout: 120)
        got = run_lean(json, mode, timeout: 60)
        # 参照の実行が失敗していたら、止まる前の出力が合っていても一致とは言えない
        unless want.status == 0 && want.exc.nil?
          bad << [mode, body, want, got]
          next
        end
        stops << mode if got.stopped?
        bad << [mode, body, want, got] unless got.agrees?(want)
      end
    end
  end
end.each(&:join)

until bad.empty?
  mode, body, want, got = bad.pop
  puts "object-order-check: 意味論(#{mode}) が違う:\n#{body}期待: #{want.show}\n実際: #{got.show}"
  failed = true
end
abort "object-order-check: 失敗" if failed
stopped = Array.new(stops.size) { stops.pop }.tally
done = %w[cruby spinel].to_h { |mode| [mode, count - stopped.fetch(mode, 0)] }
done.each { |mode, n| abort "object-order-check: 最後まで比べられた #{mode} の例が半分に満たない（#{n}/#{count}）" if n * 2 < count }
puts "object-order-check: ok（#{count} 個の例で CRuby と意味論(cruby)、Spinel と意味論(spinel) が一致。" \
     "対象外で止まった例は cruby #{stopped.fetch('cruby', 0)}・spinel #{stopped.fetch('spinel', 0)}）"
