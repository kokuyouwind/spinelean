# 段階192: ブロックが受け手の Hash の既にあるキーを書き換える Hash の each_cons

docs/decisions/2026-12-10-hash-cons-rewrite.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`hash_each_cons_mut`** | Hash の `each_cons(n) { ... }` で、利用者のブロックが受け手の Hash の既にあるキーの値を書き換えてよい形。読む組の列 `F` を前もって与え、利用者のブロックの不変条件が「`i` 番目を読むときの Hash の `i` 番目の組は `F[i]`」を言えば、窓 `assocConsR F n` を順に渡す。終わった状態は、不変条件の成り立つ状態の `each` の数を1つ戻したもの（`HashSliceConsWiRevLemmas`） |
| **`Specs.HashConsRewrite.cycle_vals_call`** | キーが `0, 1, …, L - 1` の Hash で、`h.each_cons(k) { \|w\| x = w[0][0] + k; h[x] = w[0][1] if h.key?(x) }; h` は、`0 < k ≤ L` なら値をはじめの `k` 個を繰り返したもの（`j` の値が `f (j % k)`）に書き換えて Hash を返す（`tests/programs/hash_cons_rewrite.rb`） |

## 主張の変更

凍結した主張は変えていない。`hash_each_cons_stopsETXI` は、`hash_each_cons_mut` の、Hash を書き換えない場合として主張を変えずに
証明し直した（それを系に持つ `*_stopsETXH`・`*_stopsETX`・`*_stopsETH`・`*_stopsETB`・`*_stopsET` もそのまま）。

## 意味論の範囲

意味論は変えていない。`%each_assoc` は組を回すたびにそのときのヒープから読み、`Hash#[]=` は回している最中でも既にあるキーなら値を
書き換えるので、CRuby の `Enumerable#each_cons` と同じ動きをする。テストプログラム `tests/programs/hash_cons_rewrite.rb` を足した
（CRuby と意味論が一致。Spinel は回す前の値で組を作るので `# spinel-bug:` の注釈つき）。

## 信頼する基盤

変更なし。
