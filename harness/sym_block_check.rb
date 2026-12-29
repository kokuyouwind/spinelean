# frozen_string_literal: true

# docs/decisions/2026-12-08-symbol-block.md: 組み込みのメソッドに `&:sym` で渡す Symbol の読み替えの差分テスト。
#
# harness/ast.rb は `x.m(&:sym)` をブロック `{ |__sym_x| __sym_x.sym }`（inject・reduce は `{ |__sym_x, __sym_y| __sym_x.sym(__sym_y) }`）に
# 読む（信頼する基盤）。本物の `&:sym`（Symbol#to_proc）は渡された値の1つ目をレシーバ、残りを引数にするので、メソッドがブロックに
# 渡す値の数が読み替えのブロックの引数の数と違うと答えが違う。そういう形は意味論の対象外になる（blockO）ことを、
# レシーバ（Array・Range・Hash・Enumerator・Enumerable を include したクラス・Integer・String）とメソッドと Symbol の組で確かめる。
#   - 1件ずつのプログラムを CRuby（本物の `&:sym`）と意味論（読み替え、CRuby モード）で動かし、意味論が答えを出したら CRuby と一致すること
#   - 一致した組をまとめたプログラムを、Spinel（本物の `&:sym`）と意味論（Spinel モード）でも動かして CRuby と比べる
#   - 読めて答えが出る組が MIN_AGREE 件より少なければ失敗（読み替えが効いていないのに通らないように）
#
#   harness/sym_block_check.rb

require_relative "runners"

# Box は each を定義するので、Box を使う組にだけ置く（ファイルの中で定義した名前のメソッドには `&:sym` を読まない）
BOX = <<~RUBY
  class Box
    include Enumerable
    def initialize(a)
      @a = a
    end

    def each
      @a.each { |x| yield x }
      self
    end
  end
RUBY
PRELUDE = <<~RUBY
  Pt = Struct.new(:x, :y)
  class Money
    attr_reader :cents
    def initialize(c)
      @cents = c
    end
  end
RUBY

RECEIVERS = {
  "[3, 1, 2]" => %w[odd? to_s succ -@ abs zero?],
  "(1..4)" => %w[even? to_s -@],
  "{ a: 1, b: 2 }" => %w[first last size inspect reverse],
  "[[1, 2], [3, 4]]" => %w[first last sum size reverse],
  '["ab", "c"]' => %w[upcase size reverse],
  "[1, 2].each_with_index" => %w[to_s succ inspect],
  "[1, 2, 3].each_slice(2)" => %w[sum first size],
  "[4, 5].map" => %w[to_s succ],
  "[4, 5].each" => %w[to_s succ],
  "Box.new([2, 7])" => %w[odd? to_s],
  "Box.new([[1, 2]])" => %w[first sum],
  "[Pt.new(1, 2), Pt.new(3, 4)]" => %w[x y to_a],
  "[Money.new(30), Money.new(10)]" => %w[cents],
  '"hello".each_char' => %w[upcase ord],
  "[1, 2].each.with_index" => %w[to_s inspect],
  "[1, 2].map.with_index(1)" => %w[to_s],
  "[1, 2].each_with_object([])" => %w[to_s],
  "[1, 2].each_with_index.each_slice(1)" => %w[first size],
  "[1, 2].each_with_index.map" => %w[to_s],
  "{ a: 1 }.each" => %w[first last],
  "{ a: 1 }.each_with_index" => %w[first],
  "{ a: 1 }.map" => %w[first],
  "[1, 2, 4].chunk_while { |a, b| b == a + 1 }" => %w[sum size],
  "[1, 2, 4].slice_when { |a, b| b > a + 1 }" => %w[sum],
  "[1, 2, 3].chunk { |x| x.odd? }" => %w[first last],
  "1.step(7, 3)" => %w[to_s succ],
  "(1..6).step(2)" => %w[to_s],
  "[3, 1].reverse_each" => %w[to_s],
  "3.times" => %w[succ to_s],
  "1.upto(3)" => %w[to_s],
}.freeze
ONE = %w[map select reject filter_map flat_map find count sum min_by max_by sort_by group_by partition any? all? none? uniq
         take_while drop_while each find_index].freeze
EXTRA = [
  "5.times.map(&:succ)", "p(3.times(&:to_s))", "1.upto(3).map(&:to_s)", "p(1.upto(3, &:to_s))", "p(3.downto(1, &:succ))",
  '"abc".each_char.map(&:upcase)', "[1, 2, 3, 4].each_slice(2, &:sum)", "p([1, 2, 3].each_slice(2).map(&:sum))",
  "[1, 2, 3].inject(&:+)", "(1..4).reduce(&:*)", "[[1], [2, 3]].inject(&:+)", "[1, 2].inject(10, &:-)", "[3].reduce(&:+)",
  "[].inject(&:+)", '["a", "b"].inject(&:+)', "{ a: 1, b: 2 }.inject(&:+)", "Box.new([1, 2, 3]).inject(&:+)", "[1, 2].inject(&:foo)",
  "[1, 2, 3].sum(10, &:succ)", "[2, 7].each_with_index.inject(&:+)", "1.step(7, 3).map(&:to_s)", "p(1.step(7, 3, &:to_s))",
  # Hash 自身のキーと値を分けて2つ渡すメソッド（CRuby は値を sym の引数にする。ast.rb の SYM_BLOCK_HASH_TWO）
  "{ 1 => 10 }.select(&:odd?)", "{ 1 => 10 }.filter(&:odd?)", "{ 1 => 10 }.reject(&:odd?)", "{ 1 => 10 }.select!(&:odd?)",
  "{ 1 => 10 }.filter!(&:odd?)", "{ 1 => 10 }.reject!(&:odd?)", "{ 1 => 10 }.keep_if(&:odd?)", "{ 1 => 10 }.delete_if(&:odd?)",
].freeze
MIN_AGREE = 300
# Spinel はブロックなしの `map`（Hash の `{ a: 1 }.map.all?(&:first)` は NotImplementedError）が返す Enumerator にすぐ続けてメソッドを呼ぶと NoMethodError（`[4, 5].map.map { |x| x }`。
# 変数に入れてから呼ぶと動く。reports/2026-12-08-blockless-map-chain.md）。Spinel は `each`・`each_char`・`reverse_each` の
# Enumerator の `uniq(&:sym)` が要素を配列に包む（`[4, 5].each.uniq(&:to_s)` が `[[4], [5]]`。ブロックなら動く。
# reports/2026-12-08-enumerator-uniq-symbol-wraps.md）。Spinel は each_with_index の Enumerator の each_slice・map を
# コンパイルしない（`[1, 2].each_with_index.map.select { |x| x }` も unsupported call）。Spinel は Hash の `inject(&:+)` を
# NoMethodError にする（ブロックなら動く。reports/2026-12-12-hash-inject-symbol-block.md。配列の `+` を意味論に入れて
# 意味論が答えを出すようになった）。Spinel は `1.step(7, 3).each(&:to_s)`・`(1..6).step(2).each(&:to_s)` で、ArithmeticSequence の代わりに
# 1・1..6 を返す（ブロックでも同じ。変数に入れてから呼ぶと正しい。reports/2026-12-24-step-each-value.md）。この5つの形は CRuby と意味論で比べる
SPINEL_SKIP = /\.step\([^)]*\)\.each\(&|[\]}]\.map\.(?!with_index)|\.(each|each_char|reverse_each)\.uniq\(&|\.each_with_index\.(each_slice|map)\b|\}\.inject\(&/

cases = []
RECEIVERS.each do |recv, syms|
  ONE.each { |m| syms.each { |s| cases << "p(#{recv}.#{m}(&:#{s}))" } }
end
EXTRA.each { |e| cases << (e.start_with?("p(") ? e : "p(#{e})") }

build = File.join(ROOT, "build", "sym_block_check")
FileUtils.mkdir_p(build)

def lean_json(src, path)
  JSON.generate(SpinelAst.program(src, path))
rescue SpinelAst::Unsupported => e
  e
end

# 1件ずつのプログラムを4本ずつ並べて動かす
results = Array.new(cases.size)
queue = Queue.new
cases.each_index { |i| queue << i }
Array.new(4) do
  Thread.new do
    while (i = (queue.pop(true) rescue nil))
      c = cases[i]
      path = File.join(build, "c#{i}.rb")
      src = (c.include?("Box") ? BOX : "") + PRELUDE + c + "\n"
      File.write(path, src)
      json = lean_json(src, path)
      results[i] =
        if json.is_a?(Exception) then [:unreadable]
        else
          l = run_lean(json, "cruby", timeout: 60)
          want = run_cruby(path, timeout: 60)
          l.stopped? && l.agrees?(want) ? [:oom] : [:ran, l, want]
        end
    end
  end
end.each(&:join)

ok = true
agree = []
skipped = Hash.new(0)
cases.zip(results).each do |c, (kind, l, r)|
  case kind
  when :unreadable then skipped["読めない"] += 1
  when :oom then skipped["意味論の対象外"] += 1
  else
    if l.to_h == r.to_h
      agree << [c, r] if r.status.zero?
    else
      ok = false
      puts "sym-block-check: #{c} が違う: CRuby #{r.show[0, 200]} / 意味論 #{l.show[0, 200]}"
    end
  end
end

# 一致した組（CRuby が例外を出さないもの）を Spinel と意味論（Spinel モード）でもまとめて動かす。Box を使う組は Box と一緒の
# 別のプログラムにする（Box の each があると、ほかの組の `each(&:sym)` を読まない）
agree.reject { |c, _| c.match?(SPINEL_SKIP) }.partition { |c, _| c.include?("Box") }.zip(["box", "plain"]).each do |group, name|
  next if group.empty?

  path = File.join(build, "all_#{name}.rb")
  src = (name == "box" ? BOX : "") + PRELUDE + group.map(&:first).join("\n") + "\n"
  File.write(path, src)
  expected = group.map { |_, r| r.stdout }.join
  s = run_spinel(path, build, timeout: 300)
  sl = run_lean(JSON.generate(SpinelAst.program(src, path)), "spinel", timeout: 600)
  [["Spinel", s], ["意味論(spinel)", sl]].each do |who, res|
    next if res.status.zero? && res.stdout == expected

    ok = false
    # どの組も `p` で1行を出すので、行ごとに比べて違う組をすべて出す
    rl = res.stdout.to_s.lines
    group.each_with_index do |(c, r), j|
      puts "sym-block-check: all_#{name}.rb の #{who} が違う: #{c}: CRuby #{r.stdout.chomp} / #{rl[j]&.chomp}" if rl[j] != r.stdout
    end
    puts "sym-block-check: all_#{name}.rb の #{who}: #{res.show[0, 300]}" unless res.status.zero?
  end
end
if agree.size < MIN_AGREE
  ok = false
  puts "sym-block-check: 意味論が答えを出して CRuby と一致した組が #{agree.size} 件（#{MIN_AGREE} 件より少ない）"
end
abort "sym-block-check: 失敗（プログラムは #{build}）" unless ok
puts "sym-block-check: ok（#{cases.size} 組。#{agree.size} 組が CRuby・意味論で一致（Spinel も。SPINEL_SKIP の形は除く）、" \
     "#{skipped.map { |k, v| "#{k} #{v}" }.join('・')}。答えの違う組はない）"
