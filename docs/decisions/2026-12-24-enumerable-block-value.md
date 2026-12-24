# include Enumerable したクラスの `each` に返るブロックの値（2026-12-24）

`include Enumerable` したクラスの `each` が `yield` の値を使うと、`to_a`・`count`・`map` などで意味論が CRuby と違う値になっていた。
`to_enum` の書き換え（[2026-12-24-to-enum.md](2026-12-24-to-enum.md)）を作るときに見つけた誤り。`Eval.lean` を変えて直した。

```ruby
class Asker
  include Enumerable
  def initialize(n) = @n = n
  def each
    i = 0
    while i < @n
      i += 1
      return i if yield(i)   # ブロックが真を返したら抜ける
    end
    nil
  end
end
Asker.new(4).count   # CRuby は 4。直す前の意味論は 1
```

## CRuby の値

CRuby の Enumerable のメソッドは、C の関数をブロックとして `each` に渡す。その値はメソッドごとに決まっている（CRuby 4.0.4 で実測）。

| メソッド | `yield` の値 |
| --- | --- |
| `each_with_index`・`each_with_object` | 利用者のブロックの値 |
| `each_slice(n)` | 区切りの途中は nil、区切り目は利用者のブロックの値 |
| `each_cons(n)` | `n` 個そろうまでは nil、そろったら利用者のブロックの値 |
| `to_h` | 作っている途中の Hash |
| ほか（`to_a`・`map`・`select`・`count`・`sum`・`inject`・`min`・`each_entry`・`reverse_each` など） | nil |

意味論が写す Enumerable のメソッドは Ruby の式で書いてあり、`self.each { |x| r << x }` のように、途中の値がそのままブロックの値になっていた。

## 決めたこと

**`yield` の値を使いうるクラスにだけ、値を CRuby に合わせた本体を写す。** `include Enumerable` の印を処理する `ClassDef.inclMethods` で、
クラスの定義と前に定義したメソッドを調べ（`ClassDef.eachUsesYield`）、使いうるときは、写す本体の `self.each { … }` のブロックを
`MethodDef.blkVals` で書き換える。

| 案 | 採らなかった理由 |
| --- | --- |
| すべてのクラスで本体を書き換える | ブロックの値を捨てるクラスでは結果が変わらないのに、Enumerable の一般の補題と、それを使う仕様の証明を全部直すことになる |
| 値を使うクラスを意味論の対象外にする | 実際に書かれる形（真が返ったら抜ける `each`）を読めなくなる |

使いうるかは、式の形で判断する（`Expr.dropsYield`）。`yield` が文として置かれるだけ、または式の最後の値になるだけなら捨てている。代入・条件・引数・
`p` の中にあれば使いうる。`each`・`each_slice`・`times` などに渡すブロックの値になる `yield` は、呼ばれるメソッドが使わなければ見えない。
呼ばれるのがこのファイルのメソッドのときのため、クラスより前に定義した `each` などのメソッドも同じように調べる（`Methods.usesYield`）。
決められない形は使いうるとみなす。余分に書き換えても、CRuby と同じ値を返すだけなので安全な側になる。

**後から値を使うクラスが現れる形は、意味論の対象外にする。** 値を捨てる `each` のクラスを先に定義すると、もとの本体が写る。その `each` が
ほかのオブジェクトの `each` を回すだけのもので（`def each = @inner.each { |x| yield x }`）、`yield` の値を使うクラスを後で定義すると、
もとの本体の値が見えてしまう。このときは後のクラスの定義を対象外にする（`ClassDef.ok` の `Methods.eachDelegates`）。使うクラスを先に書けば読める。

## 定理への影響

前からある定理の主張も証明も変えていない。`tests/programs/` で `include Enumerable` するクラスのうち、`yield` の値を使わないものには、
これまでと同じ本体が写るため。

値を使うクラスの仕様は、新しい補題（`lean/SpinelSem/EnumBlockValLemmas.lean`）で書く。前からある `EachYields` は「ブロックがどんな値を返しても、
すべての要素を渡す」と読むので、真が返ったら抜ける `each` では成り立たない。`EachYieldsNil` は値が nil のブロックに限った約束で、
`count` の補題 `enum_count_nil_call` はこれだけを仮定する。例の `Asker` では、どんな自然数 `n` でも、整数のモードに収まり、繰り返しの上限より小さければ、
`Asker.new(n).count` が `n` になることを証明した（`Specs/UntilAnswered.lean` の `count_call`）。直す前の意味論では、この主張は `n ≥ 2` で偽だった。

## Spinel との違い

Spinel も途中の値を返すので、`yield` の値を使う `each` では CRuby と違う結果になる（上の `count` は 1）。README に書かれた仕様差ではないので、
報告候補にした。Spinel モードの意味論も、CRuby と同じ値を返す。テストには `# spinel-bug:` をつけた。

## 確かめ方

- `harness/enum_block_value_check.rb`（`make check` の `enum-block-value-check`）: 62 通りの呼び方と 4 通りの `each` の総当たりに、ランダムに組み立てた
  `each` を足して、CRuby と意味論の出力を比べる。`make check` では 348 本。`--count 3000` を種 2・3 で動かした 6,496 本でも違いはなく、
  21 本は途中まで一致して意味論の対象外で止まった
- 作るときには、82 通りの呼び方（Enumerator を返すもの・`lazy` なども含む）と 4 通りの `each` の 328 本を比べた。直す前は 162 本が CRuby と違い、
  直した後は 0 本。48 本は、前から意味論の対象外の書き方
- `harness/coverage.rb spinel`、16,921 本: 一致 4552、不一致 0 のまま変わらない

## 残したもの

- `to_enum` などの Enumerator が覚えた `each` に渡るブロックの値は、直していない。書き換えの側で、値が見える形を断っている
  （2026-12-24-to-enum.md の「書き換えないとき」）
- 上の、`yield` の値を使うクラスを後で定義する形
