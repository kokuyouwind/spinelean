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
  def arm(f, s) = f ? s : "#{s}?"
  def early(f, s)
    return s if f
    s.upcase
  end
RUBY

# 前に作った変数の名前 vs から、String の式を1つ作る
VALUES = [
  ->(_) { "\"abc\"" }, ->(_) { "\"\"" }, ->(_) { "\"n\#{#{rng.rand(9)}}\"" }, ->(_) { "fresh(#{rng.rand(9)})" }, ->(_) { "lit" },
  ->(_) { "+\"ab\"" }, ->(_) { "\"cd\".dup" }, ->(_) { "\"ef\".freeze" }, ->(_) { "String.new(\"gh\")" }, ->(_) { "Box.new(\"in\").get" },
  ->(_) { "Box.new(\"in\").label" }, ->(_) { "nil || \"x\#{1}\"" }, ->(_) { "false || \"lit\"" }, ->(_) { "true && \"y\#{2}\"" },
  ->(v) { "id(#{v})" }, ->(v) { "#{v} || \"z\"" }, ->(v) { "arm(#{pick.(%w[true false])}, #{v})" }, ->(v) { "early(#{pick.(%w[true false])}, #{v})" },
  ->(v) { "Box.new(#{v}).get" }, ->(v) { "Box.new(\"in\").either(#{pick.(%w[true false])}, #{v})" }, ->(v) { "[#{v}, \"e\"].first" },
  ->(v) { "[#{v}, \"e\"].last" }, ->(v) { "{ k: #{v} }[:k]" }, ->(v) { "#{v}.upcase" }, ->(v) { "#{v}.dup" }, ->(v) { "#{v}.itself" }, ->(v) { "#{v}.to_s" },
  ->(v) { "#{v} + \"p\"" }, ->(v) { "(#{pick.(%w[true false])} ? #{v} : \"q\")" }, ->(v) { "(#{v}.empty? ? \"r\" : \"s\#{3}\")" }, ->(v) { "+#{v}" }, ->(v) { "#{v}.freeze" }
].freeze
WRITES = [->(v) { "#{v} << \"!\"" }, ->(v) { "#{v}.upcase!" }, ->(v) { "#{v}.replace(\"new\")" }, ->(v) { "#{v}.concat(\"c\", \"d\")" }].freeze

one = lambda do
  names = %w[a b c d].first(rng.rand(2..4))
  lines = names.each_with_index.map { |n, i| "#{n} = #{(i.zero? ? VALUES.first(14).sample(random: rng) : pick.(VALUES)).call(names[rng.rand([i, 1].max)])}" }
  lines += Array.new(rng.rand(1..3)) do
    x = pick.(names)
    case rng.rand(4)
    when 0 then "p #{x}.frozen?"
    when 1 then "p #{x}.equal?(#{pick.(names)})"
    when 2 then "p((#{pick.(VALUES).call(x)}).frozen?)"
    else "begin\n  #{pick.(WRITES).call(x)}\nrescue FrozenError => e\n  puts e.message\nend"
    end
  end
  "#{lines.join("\n")}\np #{names.join(', ')}\n"
end
join = ->(magic, cases) { "#{"# frozen_string_literal: true\n\n" if magic}#{HEAD}" + cases.each_with_index.map { |c, i| "def case#{i}\n#{c.gsub(/^(?=.)/, '  ')}end\ncase#{i}\n" }.join }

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
        kept[[magic, body.match?(/\+[a-d]\b/)]] << body unless spinel.exc == "LeanOutOfModel"
        next if got.stopped? && got.agrees?(want)

        compare.("CRuby と意味論(cruby)", path, want, got)
        agreed[magic] += 1
      end
    end
  end
end.each(&:join)

kept.each do |(magic, plus), cases|
  path = File.join(build, "#{seed}_all_#{magic}_#{plus}.rb")
  json = read.(join.(magic, cases), path)
  compare.("Spinel と意味論(spinel)", path, run_spinel(path, build, timeout: 120), run_lean(json, "spinel", timeout: 120))
end
sizes = agreed.values
abort "string-identity-check: 失敗（#{bad} 件）" unless bad.zero?
abort "string-identity-check: 比べられたプログラムが少なすぎる（#{sizes}）" if sizes[0] * 4 < count / 2 || sizes[1].zero?
puts "string-identity-check: ok（#{count} 本のうち、意味論の対象外を除く #{sizes.sum} 本で一致。凍結の印のあるもの #{sizes[0]}、ないもの #{sizes[1]}。Spinel とは #{kept.values.sum(&:size)} 本）"
