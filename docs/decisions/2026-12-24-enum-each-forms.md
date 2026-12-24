# Enumerable のクラスの `each` の引数と、値を2つ以上渡す `yield`（2026-12-24）

`include Enumerable` したクラスの `each` は、引数をとらず、`yield` に値を1つだけ渡すものしか読めなかった。Ruby のコードに多い次の形を、
読む前の書き換えで読めるようにした。`Eval.lean` は変えていない。

```ruby
def each(&b) = @xs.each(&b)          # def each = @xs.each { |x| yield x }
def each(...) = @xs.each(...)        # 同じ
def each(*r, &b) = @xs.each(*r, &b)  # 同じ
def each(n = 2); …; end              # def each; n = 2; …; end
def each; yield @a, @b; end          # def each; yield [@a, @b]; end
```

## 値を2つ以上渡す `yield`

CRuby の Enumerable のメソッドには、値が2つ以上なら配列1つにまとめるもの（`to_a`・`select`・`first`・`each_with_index` など）と、
そのままブロックに渡すもの（`map`・`each`・`flat_map`・`count` など。`GeneratorPass::RAW`）がある。

- まとめるメソッドは、`yield [a, b]` にしても同じに動く
- そのまま渡すメソッドも、ブロックの引数が2つ以上なら、Ruby が配列を分けるので同じに動く
- そのまま渡すメソッドで、ブロックの引数が1つなら、受けるのは1つ目の値だけ。受け手がこのクラスのオブジェクトと決まり、`each` の `yield` が
  どれも2つ以上の値を渡すときに、使わない引数を足す（`map { |x| x }` → `map { |x, t| x }`）。`for x in e` も同じ

どれにも当てはまらない使い方が1つでもあるファイルは、書き換えない（前と同じく「読めない」と知らせる）。値の数が見える `lazy`・`next_values`・
`method`・`zip` などがあるファイルも書き換えない。

受け手のクラスは、`C.new(…)`、そこからだけ代入した変数、クラスの中の `self`、`return to_enum(:each) unless block_given?` で始まる `each` の
Enumerator までたどる。変数は、同じ名前でもブロックや def ごとに分ける。

## 引数

`each` に引数を渡す呼び出しがファイルに1つもなければ、渡さなくてよい引数はいつも既定の値になる。`n = 2`・`k: 3`・`*r`・`**k` を、本体の先頭の
代入に直す。`@xs.each(*r, **k)` の `*r` と `**k` は消す。`to_a(3)` のように引数を `each` へ渡す Enumerable のメソッド、`send`・`method` などがあるファイルは書き換えない。

## `&b`

`@xs.each(&b)` を `@xs.each { |x| yield x }` にする書き換え（`YieldPass`）は、lambda や、値を2つ渡す `yield` がファイルのどこかにあると止まっていた。
`b` に lambda が来ると引数の数の誤りになり、Hash の `each` は引数が2つの lambda に値を2つ渡すため。次の2つが文面から決まるときは止めないようにした。

- `@xs` に入る値が Array・Hash・Range だけ（リテラル、`*rest`、`C.new(…)` に渡したリテラル）
- `each` にブロックを `&x` で渡すところがない（`&:sym`、受け取った `&b` をそのまま渡すもの、`map(&f)` のように Enumerable が間に入るものを除く）

`each(&b)` が1つでも残ると、意味論では、ほかのクラスの `each` に渡すブロックも Proc になる。そこで、Enumerable のクラスがあるファイルでは、
Enumerable でないクラスの `each(&b)` も直す。

## 確かめ方と結果

- `harness/generator_check.rb --kind each`（`make check` の `generator-check`）が、乱数で作ったプログラムを CRuby と意味論で比べる。種を変えた 12,000 本で違いは 0
- `harness/source_rewrite_check.rb` を、文面が変わる 44 本で流し、書き換えの前後が CRuby で同じ
- Spinel のテストでは、一致が 6 本増え、減ったものと不一致は 0。ほかに 9 本が読めるようになり、意味論の対象外で止まる

## 残り

- Enumerable・Comparable のクラスの継承（Spinel のテストで 26 本）。`ClassDef.ok` が断るので、`Eval.lean` の変更が要る
- ブロックなしの `each_with_index`・`each_entry`・`each_slice(n)` を、Enumerable のクラスで呼ぶ形
- `each` に引数を渡す呼び出し（`c.each(3)`・`c.to_a(3)`）
- 1つの `each` が値の数の違う `yield` を持ち、引数が1つのブロックで `map` する形
