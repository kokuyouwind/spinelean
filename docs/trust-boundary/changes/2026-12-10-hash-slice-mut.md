# 段階193: ブロックが受け手の Hash を書き換える Hash の each_slice

docs/decisions/2026-12-10-hash-slice-mut.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`hash_each_slice_mut`** | Hash の `each_slice(N) { ... }` で、利用者のブロックが受け手の Hash を書き換えてよい形。読む組の列 `F` を前もって与え、利用者のブロックの不変条件が「`i` 番目を読むときの Hash の `i` 番目の組は `F[i]`」を言えば、区切り `assocSliceR F n` を順に渡す（`n` は `N` を組の数で抑えた大きさ）。満ちた区切りは回している最中に、満ちていない最後の区切りは `each` の数を戻した状態で渡す（`HashSliceMutLemmas`） |
| **`Specs.HashSliceTail.slice_tail_call`** | キーが `0, 1, …, L - 1` の Hash で、`slice_tail(h, k)`（満ちた区切りは次の区切りの最初の組の値を区切りの最初の組の値に書き換え、満ちていない最後の区切りは新しいキーに区切りの大きさを足す）は、`0 < k ≤ L` なら `k` の倍数のキーの値を最初の値にし、割り切れなければキー `(L / k + 1) * k` に `L % k` を足して Hash を返す（`tests/programs/hash_slice_tail.rb`） |

## 主張の変更

凍結した主張は変えていない。既存の補題の主張も変えていない（新しい補題を足しただけ）。

## 意味論の範囲

意味論は変えていない。`%each_assoc` は組を回すたびにそのときのヒープから読み、Hash の `each_slice` は回し終えて `each` の数を
戻してから満ちていない最後の区切りを渡すので、CRuby の `Enumerable#each_slice` と同じ動きをする。テストプログラム
`tests/programs/hash_slice_tail.rb` を足した（CRuby と意味論が一致。Spinel は回す前の値で組を作り、回している最中に新しいキーを
足しても例外にしないので `# spinel-bug:` の注釈つき）。

## 信頼する基盤

変更なし。
