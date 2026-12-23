# frozen_string_literal: true

# freeze と frozen? のランダムな差分テスト（docs/decisions/2026-12-22-freeze.md）。
#
# Array・Hash・String・ユーザーのクラス・Struct のオブジェクトを作り、半分は凍結して、読むメソッドと書き換えるメソッドをランダムに呼ぶ
# プログラムを作る。FrozenError のクラスとメッセージ、呼び出しの値、呼んだ後の中身を、CRuby と意味論（CRuby モード）、Spinel と
# 意味論（Spinel モード）で比べる。Spinel が CRuby と違う形（凍結したものの gsub!・sort! のブロックを FrozenError より先に呼ぶ、空の凍結した
# String の tr!・delete! が FrozenError になる）は --cruby-only だけで作る。
#
#   harness/freeze_check.rb [--seed N] [--count N] [--cruby-only]

require_relative "runners"

seed = 1
count = 300
cruby_only = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--cruby-only" then cruby_only = true
  else abort "usage: harness/freeze_check.rb [--seed N] [--count N] [--cruby-only]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }
int = -> { rng.rand(-3..4).to_s }

ARRAY_OPS = [
  -> { "x << #{int.()}" }, -> { "x.push(#{int.()}, 5)" }, -> { "x.unshift(#{int.()})" }, -> { "x.pop" }, -> { "x.shift" }, -> { "x.clear" },
  -> { "x[#{rng.rand(0..4)}] = #{int.()}" }, -> { "x.concat([#{int.()}])" }, -> { "x.replace([7])" }, -> { "x.insert(1, #{int.()})" },
  -> { "x.delete(#{int.()})" }, -> { "x.delete_at(#{rng.rand(0..5)})" }, -> { "x.compact!" }, -> { "x.reverse!" }, -> { "x.rotate!" },
  -> { "x.sort!" }, -> { "x.uniq!" }, -> { "x.fill(#{int.()})" }, -> { "x.slice!(0)" }, -> { "x.flatten!" },
  -> { "x.map! { |v| puts v; v + 1 }" }, -> { "x.select! { |v| puts v; v > 0 }" }, -> { "x.reject! { |v| puts v; v > 0 }" },
  -> { "x.keep_if { |v| puts v; v > 0 }" }, -> { "x.delete_if { |v| puts v; v > 0 }" }, -> { "x.size > 1 && x.uniq.size == x.size ? x.sort_by! { |v| puts v; -v } : 0" },
  -> { "x.uniq! { |v| v.abs }" },
  -> { "x.size" }, -> { "x.sum" }, -> { "x.sort" }, -> { "x.max" }, -> { "x.first(2)" }, -> { "x.map { |v| v * 2 }" }, -> { "x + [1]" },
  -> { "[1] + x" }, -> { "x == [1, 2]" }, -> { "x.include?(1)" }, -> { "x.dup.frozen?" }, -> { "x.each_slice(2).to_a" }, -> { "x.reverse" },
  -> { "x.zip(x)" }, -> { "x.inject { |a, b| a + b }" }, -> { "x - [1]" }, -> { "x.join(\"-\")" }, -> { "[x, [1]].flatten" },
  -> { "x.each { |v| x << v if x.size < 6 }" }
].freeze
HASH_OPS = [
  -> { "x[:#{pick.(%w[a b c])}] = #{int.()}" }, -> { "x.store(:a, 9)" }, -> { "x.delete(:#{pick.(%w[a b z])})" }, -> { "x.clear" },
  -> { "x.merge!({b: 5})" }, -> { "x.update({c: 6})" }, -> { "x.replace({z: 1})" }, -> { "x.shift" }, -> { "x.compact!" },
  -> { "x.default = 3" }, -> { "x.transform_values! { |v| puts v; v + 1 }" }, -> { "x.transform_keys! { |k| puts k; k.to_s.to_sym }" },
  -> { "x.select! { |k, v| puts k; v > 0 }" }, -> { "x.reject! { |k, v| puts k; v > 0 }" }, -> { "x.keep_if { |k, v| puts k; v > 0 }" },
  -> { "x.delete_if { |k, v| puts k; v > 0 }" },
  -> { "x[:a]" }, -> { "x.fetch(:a, 0)" }, -> { "x.keys" }, -> { "x.values" }, -> { "x.size" }, -> { "x.to_a" }, -> { "x.merge({d: 1})" },
  -> { "x.map { |k, v| v }" }, -> { "x.select { |k, v| v > 0 }" }, -> { "x == {a: 1}" }, -> { "x.key?(:a)" }, -> { "x.sum { |k, v| v }" },
  -> { "x.min_by { |k, v| v }" }, -> { "x.each { |k, v| x[:q] = v }" }, -> { "x.invert" }, -> { "x.any? { |k, v| v > 1 }" }
].freeze
STRING_OPS = [
  -> { "x << \"z\"" }, -> { "x.concat(\"y\")" }, -> { "x.prepend(\"p\")" }, -> { "x.replace(\"r\")" }, -> { "x.clear" }, -> { "x.insert(0, \"i\")" },
  -> { "x.upcase!" }, -> { "x.downcase!" }, -> { "x.capitalize!" }, -> { "x.swapcase!" }, -> { "x.strip!" }, -> { "x.chomp!" }, -> { "x.chop!" },
  -> { "x.squeeze!" }, -> { "x.reverse!" }, -> { "x.succ!" }, -> { "x.sub!(\"a\", \"b\")" }, -> { "x.gsub!(\"q\", \"b\")" }, -> { "x.slice!(0)" },
  -> { "x[0] = \"w\"" }, -> { "x.delete_prefix!(\"a\")" }, -> { "x.tr!(\"a\", \"e\")" }, -> { "x.delete!(\"b\")" },
  -> { "x.size" }, -> { "x.upcase" }, -> { "x + \"t\"" }, -> { "x == \"abc\"" }, -> { "x[0]" }, -> { "x.sub(\"a\", \"b\")" }, -> { "x.each_char.to_a" },
  -> { "x.include?(\"b\")" }, -> { "x * 2" }, -> { "x.dup.frozen?" }, -> { "(+x).equal_size" }, -> { "x.gsub(\"a\") { |m| puts m; m * 2 }" },
  -> { "x.to_s.frozen?" }, -> { "\"<\#{x}>\"" }
].freeze
OBJECT_OPS = [
  -> { "x.v = #{int.()}" }, -> { "x.up" }, -> { "x.add(4)" }, -> { "x.v" }, -> { "x.list" }, -> { "x.list << #{int.()}" }, -> { "x.show" }
].freeze
STRUCT_OPS = [
  -> { "x.v = #{int.()}" }, -> { "x.v" }, -> { "x.list << #{int.()}" }, -> { "x.to_a" }, -> { "x == R.new(1, [2])" }, -> { "x" }, -> { "x.up" }
].freeze
CRUBY_ONLY = [
  ["[3, 1]", -> { "x.sort! { |a, b| puts a; a <=> b }" }], ["+\"aba\"", -> { "x.gsub!(\"a\") { |m| puts m; m * 2 }" }],
  ["+\"\"", -> { "x.tr!(\"a\", \"b\")" }], ["+\"\"", -> { "x.delete!(\"a\")" }]
].freeze

HEAD = <<~RUBY
  class C
    attr_accessor :v
    attr_reader :list
    def initialize(v, list); @v = v; @list = list; end
    def up; @v += 1; end
    def add(n)
      @list << n
      @v = n
    end
    def show; "\#{@v} \#{@list.size}"; end
  end
  R = Struct.new(:v, :list) do
    def up; self.v = v + 1; end
  end
RUBY

# メッセージを読むプログラム（:values）と、ユーザーのクラスのオブジェクトを凍結するプログラム（:objects）に分ける（オブジェクトの表示は
# アドレスを含むので、メッセージを値として読むと意味論の対象外）
one = lambda do |mode|
  if cruby_only && mode == :values && rng.rand(4).zero?
    recv, op = pick.(CRUBY_ONLY)
    kind = :other
  else
    kind, recv, ops = mode == :objects ? [:object, "C.new(#{int.()}, [1])", OBJECT_OPS] : pick.([[:array, "[#{Array.new(rng.rand(1..4)) { int.() }.join(', ')}]", ARRAY_OPS],
                             [:hash, "{#{%w[a b c].sample(rng.rand(1..3), random: rng).map { "#{_1}: #{int.()}" }.join(', ')}}", HASH_OPS],
                             [:string, "+\"#{pick.(['abc', 'Hello', ' aab ', 'zz'])}\"", STRING_OPS],
                             [:struct, "R.new(1, [2])", STRUCT_OPS]])
    op = pick.(ops)
  end
  call = op.call.sub(".equal_size", ".size")
  message = kind == :object ? "e.class" : "\"\#{e.class}: \#{e.message}\""
  after = kind == :object ? "x.show" : "x"
  "x = #{recv}\n#{'x.freeze' if kind == :other || rng.rand(2).zero?}\nbegin\n  p(#{call})\nrescue FrozenError, RuntimeError => e\n" \
    "  puts #{message}\nend\np #{after}, x.frozen?\n"
end

build = File.join(ROOT, "build", "freeze_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  want = expected.stdout.lines
  got = actual.stdout.lines
  i = want.zip(got).index { |a, b| a != b } || want.size
  puts "freeze-check: #{label} が違う（#{i + 1} 行目から。#{expected.exc} / #{actual.exc}）:\n期待: #{want[i, 4]&.join}\n実際: #{got[i, 4]&.join}"
end

{ values: count, objects: count / 6 }.each do |mode, n|
  # x に型の違う値を入れ直すと Spinel の型推論が広がりすぎるので、1つずつメソッドに分ける
  prog = HEAD + Array.new(n) { |i| "def case#{i}\n#{one.call(mode).gsub(/^(?=.)/, '  ')}end\ncase#{i}\n" }.join
  path = File.join(build, "#{mode}#{cruby_only ? '_cruby_only' : ''}.rb")
  File.write(path, prog)
  json = JSON.generate(SpinelAst.program(prog, path))
  c = run_cruby(path, timeout: 60)
  abort "freeze-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
  compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
  compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300)) unless cruby_only
end

abort "freeze-check: 失敗" unless ok
puts "freeze-check: ok（#{count + count / 6} 個の呼び出しで CRuby と意味論(cruby)#{cruby_only ? '' : '、Spinel と意味論(spinel)'} が一致）"
