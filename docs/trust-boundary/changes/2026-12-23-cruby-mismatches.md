# Spinel のテストで見つかった CRuby との食い違い8件を直す

docs/decisions/2026-12-23-cruby-mismatches.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`rangeIntLast_guard`** | `last(n)` の入口の検査: 端を含まない Range で始まりが終わり以上なら空の配列（RangeLastLemmas） |
| **`rangeIntLast_clamp`** | `last(n)` が `n` を長さまでに縮める条件は `始まり > 終わり - n`（Spinel モードであふれる値を作らない書き方でも同じ） |

`range_last_call`・`beginless_last_call` など、`last(n)` の定理は新しい本体で証明し直した。

## 主張の変更

変えていない。

## 意味論の範囲

意味論の誤りの修正:

- `flatten(n)`・`flatten!(n)` の深さが C の `int` に収まらなければ RangeError
- `transform_values!` は、いま渡している組の値を置き換える（キーを探し直さない）。その組が消されていたら対象外
- Float の `modulo`・`fdiv`・`quo`・`div`・`remainder`・`divmod` と Integer の `modulo`・`divmod`・`<=>` は、Rational の引数で計算する
- `Rational#fdiv` は、除数が -0.0 のとき 0.0 で割る
- `Range#last(n)` は、終わりが int64 の端に近い Range でも Spinel モードであふれない
- 逆順の文字の範囲のメッセージは、両端が ASCII のときだけ範囲を書く

意味論の対象外にしたもの:

- 同じ Array のオブジェクトが2つ目のキーになる Hash（書き換えたキーをもう一度足したとき）
- Integer の `remainder`・`ceildiv` への Rational の引数と、上のメソッドへの Complex の引数（前は TypeError にしていた）

テストプログラム: `array_flatten_level.rb`・`hash_transform_values_bang.rb`・`num_rational_methods.rb`・`rational_fdiv_zero.rb`・
`range_last_int64.rb`・`string_charset_range.rb`・`string_charset_range_spinel_bugs.rb`。

## 信頼する基盤

`harness/ast.rb` は、Ruby が暗黙に呼ぶフックの名前（`HOOK_METHOD_NAMES`: `included`・`extended`・`inherited` など）の `def self.` を
読まずに断る。前は読んで、呼ばずに無視していた。
