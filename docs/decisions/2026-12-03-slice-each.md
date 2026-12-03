# 段階61: ブロックを覚える `chunk_while`・`slice_when` の Enumerator の `each` の一般の仕様（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階60 の「次の候補」から
「`chunk_while`・`slice_when` の Enumerator の `each` の一般の仕様」を選び、区切りの中身を使う例（区切りの長さの和）も入れた。
凍結した主張は変えていない。意味論（`Eval.lean`）と `harness/ast.rb` は変えていない（段階60 で入れた `%chunk_while_e` などをそのまま使う）。

## 決めたこと

### 区切りのモデル `sliceRuns`

`lean/SpinelSem/SliceEachLemmas.lean`。

- `sliceRuns cut ys`: となりどうし `a`・`b` で `cut a b` が真のところで切った区切りの列。`slicewhen_ii` と同じく、ためている区切りと
  最後の要素を状態にして左から畳み込む（`sliceStep`）
- `sliceCut inv g`: Proc の値が `g a b` のとき、`slice_when`（`inv = false`）は `g a b`、`chunk_while`（`inv = true`）は `!g a b` で切る。
  意味論の本体 `enumSliceWhenPE inv` の `inverted` と同じ引数
- 性質: `sliceRuns_flatten`（つなぐと元の列）、`sliceRuns_sum_length`（長さの和は要素の数）、`sliceRuns_ne_nil`（空の区切りはない）、
  `sliceRuns_length_le`（区切りの数は要素の数以下）

### 一般の仕様（段階60 の `ChunkYields` の形）

- `arr_slice_p_yields inv`: 中心の繰り返し `%chunk_while_p`・`%slice_when_p`。前提は、Proc の呼び出しが状態を変えずに、
  配列の要素どうし（`a ∈ ys`・`x ∈ ys`）で `.bool (g a x)` を返すこと。渡す値は区切りの配列そのもの（`chunk` の `[キー, 要素の配列]` と違い、
  新しい配列を作らずに、ためていた配列 `%s` を渡す）で、`sliceR` は「`i` 番目の値は、そのときのヒープで中身が `i` 番目の区切りの配列」
- `arr_slice_y_yields inv`・`enumr_slice_each_yields inv`: 組の配列の `%chunk_while_y`・`%slice_when_y` と Enumerator の `each`。
  段階60 の受け渡しの段 `chunkYields_fwd` をそのまま使う
- `arr_slice_enumr inv`: `x.%chunk_while_e(pr)`・`x.%slice_when_e(pr)` がヒープの末尾に組の配列と Enumerator を作る

`chunk` と違い、キーを `==` で比べないので `PlainKey` の前提はいらない（Proc の値の真偽だけを使う）。Proc の値は true / false に限った
（`nil` やほかの値を返すブロックは、真偽の扱いの補題を足せば広げられる）。段階67 で広げた（2026-12-03-truthy-proc.md の `_v` 版）。

### 例（`tests/programs/slice_each.rb`、`Specs/SliceEach.lean`）

- `count_equal_runs_call`: `xs.chunk_while { |a, b| a == b }.each { |_r| n += 1 }` の数は `equalRuns xs` の長さ
- `total_slice_size_call`: `xs.slice_when { |a, b| b < a }.each { |r| t += r.size }` の和は `xs.length`（区切りの中身を使う）

Proc の本体は `a == b`・`b < a` にした（`b == a + 1` は Spinel のモードで足し算があふれうるので、前提が増える）。
`slice_each.rb` は CRuby・Spinel・意味論で一致する（`make harness`）。

## 対象外にしたもの・次の候補

- `longest_ascending`（区切りの長さの最大）の仕様。`total_slice_size` と同じ形で書ける
- Proc が true / false 以外を返すとき（`nil` や Integer を返すブロック）
- `chunk` の `map`（`%each_pack` を通る形）、Symbol・nil のキー、外部イテレータ（`next`・`peek`。意味論の対象外のまま）
