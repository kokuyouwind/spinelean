# 段階191: ブロックが受け手の配列を伸ばす配列の each_cons

docs/decisions/2026-12-10-array-cons-grow.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`arr_each_cons_grow`** | 配列の `each_cons(n) { ... }` で、利用者のブロックが受け手の配列を書き換えて（伸ばして）よい形。読む要素の列 `F` を前もって与え、利用者のブロックの不変条件が「`i` 番目を読むときの配列の `i` 番目は `F[i]`」と「読み終えたときの配列は `F` の長さ以下」を言えば、窓 `(F.drop j).take n` を順に渡す（`ArrConsEnumrLemmas`） |
| **`Specs.ArrayConsGrow.repeat_cons_call`** | `xs.each_cons(k) { \|w\| xs << w[0] if xs.size < m }; xs` は、`0 < k ≤ L ≤ m`（`L` は呼んだ時点の長さ）なら配列を `xs` を繰り返して長さ `m` にしたもの（`cycleTo xs m`）に伸ばして返す（`tests/programs/array_cons_grow.rb`） |

## 主張の変更

凍結した主張は変えていない。`arr_each_cons_stopsGEF` は、`arr_each_cons_grow` の、配列を書き換えない場合として主張を変えずに
証明し直した。

## 意味論の範囲

意味論は変えていない。CRuby の `Enumerable#each_cons` は受け手の `size` が窓の大きさより小さければ `each` を呼ばずに返す
（`enum_size_over_p`）が、組み込みの受け手では窓が満ちずにブロックが呼ばれないだけなので見分けがつかない。テストプログラム
`tests/programs/array_cons_grow.rb` を足した（CRuby・Spinel・意味論が一致）。

## 信頼する基盤

変更なし。
