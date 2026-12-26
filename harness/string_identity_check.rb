# frozen_string_literal: true

# String の `equal?`・`frozen?` と、書き換えのランダムな差分テスト（docs/decisions/2026-12-25-string-identity.md）。
#
# リテラル・計算した String・メソッドの戻り値・`a || b` などの枝の値を、変数・配列・Hash・インスタンス変数にしまい、同じオブジェクトか、
# 凍結しているか、書き換えたときの値か例外を表示する。`# frozen_string_literal: true` のあるものとないものを半分ずつ作る。
# 1本ずつ CRuby と意味論（CRuby モード）で比べ、意味論の対象外で止まったものは数えない。意味論（Spinel モード）で止まらなかったものを、
# 1つのプログラムにまとめて Spinel と比べる。`+x` のあるファイルはリテラルの読み方が変わるので、分けてまとめる。
#
#   harness/string_identity_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 160
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/string_identity_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }

HEAD = <<~'RUBY'
  class Box
    attr_accessor :s
    def initialize(s) = @s = s
    def get = @s
    def label = "b#{1}"
    def either(f, o) = f ? @s : o
  end
  def id(s) = s
  def fresh(n) = "f#{n}"
  def lit = "lit"
  def part(s, i) = s[i, 2]
  def text(x) = x.to_s
  def halves(s) = [s[0, 1], s.slice(1..-1)]
  def arm(f, s) = f ? s : "#{s}?"
  def early(f, s)
    return s if f
    s.upcase
  end
RUBY
# `+s` のあるファイルはリテラルの読み方が変わるので、使うときだけ入れる
GROW = %(def grow(s, t = +s) = (t << "+"; t)\n)

# 前に作った変数の名前 vs から、String の式を1つ作る
VALUES = [
  ->(_) { "\"abc\"" }, ->(_) { "\"\"" }, ->(_) { "\"n\#{#{rng.rand(9)}}\"" }, ->(_) { "fresh(#{rng.rand(9)})" }, ->(_) { "lit" },
  ->(_) { "+\"ab\"" }, ->(_) { "\"cd\".dup" }, ->(_) { "\"ef\".freeze" }, ->(_) { "String.new(\"gh\")" }, ->(_) { "Box.new(\"in\").get" },
  ->(_) { "Box.new(\"in\").label" }, ->(_) { "nil || \"x\#{1}\"" }, ->(_) { "false || \"lit\"" }, ->(_) { "true && \"y\#{2}\"" },
  ->(v) { "id(#{v})" }, ->(v) { "#{v} || \"z\"" }, ->(v) { "arm(#{pick.(%w[true false])}, #{v})" }, ->(v) { "early(#{pick.(%w[true false])}, #{v})" },
  ->(v) { "Box.new(#{v}).get" }, ->(v) { "Box.new(\"in\").either(#{pick.(%w[true false])}, #{v})" }, ->(v) { "[#{v}, \"e\"].first" },
  ->(v) { "[#{v}, \"e\"].last" }, ->(v) { "{ k: #{v} }[:k]" }, ->(v) { "#{v}.upcase" }, ->(v) { "#{v}.dup" }, ->(v) { "#{v}.itself" }, ->(v) { "#{v}.to_s" },
  ->(v) { "#{v} + \"p\"" }, ->(v) { "(#{pick.(%w[true false])} ? #{v} : \"q\")" }, ->(v) { "(#{v}.empty? ? \"r\" : \"s\#{3}\")" }, ->(v) { "+#{v}" }, ->(v) { "#{v}.freeze" },
  # 受け手のクラスが文面からわからないもの（docs/decisions/2026-12-25-string-receivers.md）
  ->(v) { "text(#{pick.([v, '12', '1.5', ':sym', '[1]', 'nil', '{ k: 1 }', 'Rational(1, 2)'])})" }, ->(v) { "part(#{v}, #{rng.rand(3)}).to_s" },
  ->(v) { "halves(#{v})[0]" }, ->(v) { "id(#{pick.([v, '3', ':t', '[2]'])}).inspect" }, ->(v) { "text(#{v}) * 2" }, ->(v) { "grow(#{v})" },
  ->(v) { "[id(#{v}).to_s, 1][0]" }, ->(v) { "id(#{v}).b" }, ->(v) { "id(#{v}).delete(\"a\")" }, ->(v) { "\"ab\".match(/(?<k>b)/).named_captures[\"k\"] + #{v}" },
  ->(_) { "\"ab\".match(/(?<k>b)/)[1]" }, ->(_) { "\"ab\".match(/(?<k>b)/).named_captures[\"k\"]" }, ->(v) { "-#{v}" }, ->(_) { "-\"mn\"" }
].freeze
WRITES = [->(v) { "#{v} << \"!\"" }, ->(v) { "#{v}.upcase!" }, ->(v) { "#{v}.replace(\"new\")" }, ->(v) { "#{v}.concat(\"c\", \"d\")" }].freeze

one = lambda do
  # 同一性も凍結も聞かないものも作る
  quiet = rng.rand(3).zero?
  names = %w[a b c d].first(rng.rand(2..4))
  lines = names.each_with_index.map { |n, i| "#{n} = #{(i.zero? ? VALUES.first(14).sample(random: rng) : pick.(VALUES)).call(names[rng.rand([i, 1].max)])}" }
  lines += Array.new(rng.rand(1..3)) do
    x = pick.(names)
    case rng.rand(quiet ? 3..3 : 0..3)
    when 0 then "p #{x}.frozen?"
    when 1 then "p #{x}.equal?(#{pick.(names)})"
    when 2 then "p((#{pick.(VALUES).call(x)}).frozen?)"
    else "begin\n  #{pick.(WRITES).call(x)}\nrescue FrozenError, NoMethodError => e\n  puts e.message\nend"
    end
  end
  "#{lines.join("\n")}\np #{names.join(', ')}\n"
end
join = ->(magic, cases) { "#{"# frozen_string_literal: true\n\n" if magic}#{HEAD}#{GROW if cases.any? { _1.include?("grow(") }}" + cases.each_with_index.map { |c, i| "def case#{i}\n#{c.gsub(/^(?=.)/, '  ')}end\ncase#{i}\n" }.join }

build = File.join(ROOT, "build", "string_identity_check")
FileUtils.mkdir_p(build)
bad = 0
compare = lambda do |label, path, expected, actual|
  next if actual.to_h == expected.to_h
  bad += 1
  puts "string-identity-check: #{label} が違う（#{path}）\n期待: #{expected.show[0, 400]}\n実際: #{actual.show[0, 400]}"
end
read = ->(src, path) { File.write(path, src) && JSON.generate(SpinelAst.program(src, path)) }

kept = Hash.new { |h, k| h[k] = [] }
agreed = { true => 0, false => 0 }
jobs = Array.new(count) { |i| [i, i.even?, one.call] }
queue = Queue.new
jobs.each { queue << _1 }
lock = Mutex.new
Array.new(3) do
  Thread.new do
    until (i, magic, body = (queue.pop(true) rescue nil)).nil?
      path = File.join(build, "#{seed}_#{i}.rb")
      json = lock.synchronize { read.(join.(magic, [body]), path) }
      want = run_cruby(path, timeout: 30)
      got = run_lean(json, "cruby", timeout: 60)
      spinel = run_lean(json, "spinel", timeout: 60)
      lock.synchronize do
        kept[[magic, body.match?(/\+[a-d]\b|\bgrow\(/)]] << body unless spinel.exc == "LeanOutOfModel"
        next if got.stopped? && got.agrees?(want)

        compare.("CRuby と意味論(cruby)", path, want, got)
        agreed[magic] += 1
      end
    end
  end
end.each(&:join)

# まとめると、ほかのプログラムの書き方で値の流れが変わり、対象外で止まることがある。そのときは半分に分けて比べる
together = lambda do |magic, plus, cases, part = ""|
  path = File.join(build, "#{seed}_all_#{magic}_#{plus}#{part}.rb")
  got = run_lean(read.(join.(magic, cases), path), "spinel", timeout: 120)
  if got.exc == "LeanOutOfModel"
    next cases.size == 1 ? 0 : cases.each_slice((cases.size + 1) / 2).each_with_index.sum { |half, i| together.(magic, plus, half, "#{part}_#{i}") }
  end

  compare.("Spinel と意味論(spinel)", path, run_spinel(path, build, timeout: 120), got)
  cases.size
end
with_spinel = kept.sum { |(magic, plus), cases| together.(magic, plus, cases) }
sizes = agreed.values
abort "string-identity-check: 失敗（#{bad} 件）" unless bad.zero?
abort "string-identity-check: 比べられたプログラムが少なすぎる（#{sizes}）" if sizes[0] * 4 < count / 2 || sizes[1].zero?
puts "string-identity-check: ok（#{count} 本のうち、意味論の対象外を除く #{sizes.sum} 本で一致。凍結の印のあるもの #{sizes[0]}、ないもの #{sizes[1]}。Spinel とは #{with_spinel} 本）"
