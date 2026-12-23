# frozen_string_literal: true

# docs/decisions/2026-12-22-sort-enumerator-rest.md: ブロックつきの sort と、gsub!・2引数の upto の Enumerator の差分テスト。
#
# ランダムな列と文字列で、4つのプログラムを実行して比べる。
#   - sort_ties: 等しい組のある比べ方と、順序にならない比べ方（`{ |v| v }` など）の sort・sort!。CRuby の結果は libc の qsort_r で
#     決まるので、Spinel と意味論（Spinel モード）だけで比べる
#   - sort_order: 等しい組が同じ値になる比べ方の sort・sort!。CRuby・Spinel・意味論（両モード）
#   - enum_common: gsub! の Enumerator の with_index・each_with_index・each と、2引数の upto の Enumerator。CRuby・Spinel・意味論（両モード）
#   - enum_cruby: gsub! の Enumerator の to_a・map・select など。CRuby は一致したところを nil で置き換えるが、Spinel は置き換えない
#     （reports/2026-12-22-gsub-enumerator-replace.md）ので、CRuby と意味論（CRuby モード）で比べる
#
#   harness/sort_enum_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 60
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/sort_enum_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
WORDS = %w[pear fig apple kiwi date plum lime nut yam bean corn pea leek kale].freeze

# 受け手の式と、要素の種類
receiver = lambda do |max|
  n = rng.rand(0..max)
  case rng.rand(6)
  when 0 then a = rng.rand(-5..5); ["(#{a}..#{a + n})", :int]
  when 1 then ["Set#{Array.new(n) { rng.rand(-20..20) }.inspect}", :int]
  when 2 then ["#{Array.new(n) { WORDS.sample(random: rng) }.inspect}", :str]
  when 3 then ["#{Array.new(n) { rng.rand(-20..20) }.inspect}.each", :int]
  else ["#{Array.new(n) { rng.rand(-20..20) }.inspect}", :int]
  end
end
show = ->(i, recv, blk) { "p((#{recv}).sort #{blk})\n" + (recv.start_with?("[") && !recv.end_with?(".each") ? "s#{i} = #{recv}\ns#{i}.sort! #{blk}\np s#{i}\n" : "") }

TIES = { int: ["{ |v| v }", "{ |a, b| a % 3 <=> b % 3 }", "{ |a, b| b / 7 <=> a / 7 }", "{ |a, b| 0 }", "{ |a, b| -1 }", "{ |a, b| 1 }",
               "{ |a, b| a + b }", "{ |a, b| (a * b) % 5 - 2 }", "{ |a, b| a.abs <=> b.abs }"],
         str: ["{ |a, b| a.size <=> b.size }", "{ |a, b| b[0] <=> a[0] }", "{ |a, b| a.size - 4 }"] }.freeze
ORDER = { int: ["{ |a, b| a <=> b }", "{ |a, b| b <=> a }", "{ |a, b| a - b }", "{ |a, b| [a % 3, a] <=> [b % 3, b] }"],
          str: ["{ |a, b| b <=> a }", "{ |a, b| [a.size, a] <=> [b.size, b] }"] }.freeze

progs = { "sort_ties" => +"", "sort_order" => +"", "enum_common" => +"", "enum_cruby" => +"" }
count.times do |i|
  recv, kind = receiver.call(rng.rand(4).zero? ? 40 : 12)
  progs["sort_ties"] << show.call(i, recv, TIES[kind].sample(random: rng))
  recv, kind = receiver.call(12)
  progs["sort_order"] << show.call(i, recv, ORDER[kind].sample(random: rng))
end
# 比べ方を変数・メソッドの引数にしたもの
progs["sort_ties"] << "def by_mod(xs, m)\n  xs.sort { |a, b| a % m <=> b % m }\nend\np by_mod([9, 4, 7, 2, 12, 3, 8], 5)\n"

COMMON = ["with_index { |m, i| \"\#{i}\#{m}\" }", "with_index(3) { |m, i| (i * 2).to_s }", "each_with_index { |m, i| m * i }",
          "each { |m| m.upcase }"].freeze
CRUBY_ONLY = ["to_a", "map { |m| m.upcase }", "select { |m| m == \"a\" }", "reject { |m| m == \"a\" }", "filter_map { |m| m }",
              "flat_map { |m| [m, m] }", "partition { |m| m == \"b\" }", "sort", "uniq", "take_while { |m| true }",
              "map.with_index { |m, i| i }", "select.with_index { |m, i| i > 0 }", "reverse_each { |m| m }"].freeze
count.times do |i|
  s = Array.new(rng.rand(0..10)) { "abc-".chars.sample(random: rng) }.join
  pat = ['"a"', '"ab"', '"z"', "/[ab]/", "/b+/", "/-./"].sample(random: rng)
  { "enum_common" => COMMON, "enum_cruby" => CRUBY_ONLY }.each do |name, forms|
    progs[name] << "x#{i} = +#{s.inspect}\np x#{i}.gsub!(#{pat}).#{forms.sample(random: rng)}\np x#{i}\n"
  end
  a = [*"a".."f", "08", "1", "az"].sample(random: rng)
  b = a =~ /\d/ ? rng.rand(1..14).to_s : [*"c".."j", "bc"].sample(random: rng)
  excl = [true, false].sample(random: rng)
  progs["enum_common"] << "u#{i} = #{a.inspect}.upto(#{b.inspect}, #{excl})\n" \
                          "puts \"\#{u#{i}.to_a.inspect} \#{u#{i}.map { |c| c + \"!\" }.inspect} \#{u#{i}.first(2).inspect}\"\n" \
                          "u#{i}.with_index(1) { |c, j| print c, j, \" \" }\nputs\n"
end

build = File.join(ROOT, "build", "sort_enum_check")
FileUtils.mkdir_p(build)
ok = true
check = lambda do |name, base_name, base, who, r|
  next if r.to_h == base.to_h

  ok = false
  bl = base.stdout.to_s.lines
  rl = r.stdout.to_s.lines
  idx = bl.each_index.find { |j| bl[j] != rl[j] }
  puts "sort-enum-check: #{name} の #{who} が違う（#{idx ? "#{idx + 1} 行目: #{base_name} #{bl[idx]&.chomp} / #{rl[idx]&.chomp}" : r.show[0, 300]}）"
end
results = progs.map do |name, prog|
  Thread.new do
    path = File.join(build, "#{name}.rb")
    File.write(path, prog)
    json = JSON.generate(SpinelAst.program(prog, path))
    runs = {}
    runs["CRuby"] = run_cruby(path, timeout: 60) unless name == "sort_ties"
    runs["意味論(cruby)"] = run_lean(json, "cruby", timeout: 600) unless name == "sort_ties"
    runs["Spinel"] = run_spinel(path, build, timeout: 300) unless name == "enum_cruby"
    runs["意味論(spinel)"] = run_lean(json, "spinel", timeout: 600) unless name == "enum_cruby"
    [name, runs]
  end
end.map(&:value)
results.each do |name, runs|
  base_name, base = runs.first
  abort "sort-enum-check: #{base_name} の実行が失敗した（#{name}）: #{base.show[0, 300]}" unless base.status.zero?
  runs.drop(1).each { |who, r| check.call(name, base_name, base, who, r) }
end
abort "sort-enum-check: 失敗（プログラムは #{build}）" unless ok
puts "sort-enum-check: ok（sort #{count * 2} 個は、等しい組があるもの・順序にならないものは Spinel と意味論、ほかは CRuby・Spinel・意味論で一致。" \
     "Enumerator #{count * 3} 個も一致）"
