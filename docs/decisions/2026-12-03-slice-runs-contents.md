# 段階62: 区切りの中身を使う仕様（`slice_when`・`chunk_while` の区切りの性質と `longest_ascending`）（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階61 の「次の候補」から
「区切りの中身を使う仕様（`longest_ascending`）」を選んだ。意味論（`Eval.lean`）・`harness/ast.rb`・テストプログラムは変えていない
（`longest_ascending` は段階61 で `tests/programs/slice_each.rb` に入れてあり、全体の出力の定理にも含まれている）。凍結した主張は変えていない。

## 決めたこと

### 区切りの中身の性質（`lean/SpinelSem/SliceRunLemmas.lean`）

段階61 の `sliceRuns cut xs` について、区切りの長さや数だけでなく、**中身**を述べる性質を証明した。

- `AdjAll P l`: となりどうしの要素がどれも `P` を満たす。Batteries の `List.Chain'` にあたるが、依存を足さないためにここで定めた
- `sliceRuns_adj`: どの区切りの中も、となりどうしで `cut` が偽（`slice_when` では切る条件が成り立たず、`chunk_while` では Proc の値が真）
- `sliceRuns_infix`: どの区切りも元の列の連続した部分（`xs = l ++ r ++ m`。`sliceRuns_flatten` から）
- `sliceRuns_covers`（極大性）: 元の列の連続した空でない部分で、となりどうしで `cut` が偽のものは、どれかの区切りより長くない。
  証明は末尾に1つずつ足す帰納法で、状態の不変条件 `SliceMax`（ためている区切りは、いまの列の後ろの部分で切られていないものの中でいちばん長い）を保つ
- `maxLen L`: 区切りの長さの最大（Ruby の `best = r.size if r.size > best` を左から畳み込んだもの）。`le_maxLen`（どの区切りもそれより長くない）と
  `maxLen_mem`（空でなければどれかの区切りの長さ）

### 例（`Specs/SliceEach.lean`）

- `longest_ascending_call`: `xs.slice_when { |a, b| b <= a }.each { |r| best = r.size if r.size > best }` の値は `maxLen (ascRuns xs)`
- `ascRuns_maxLen_spec`・`longest_ascending_spec`: その値は「`xs` の連続した部分で狭義に増えていく（となりどうしが `<`）ものの長さの最大」。
  どの狭義に増えていく連続した部分もそれより長くなく、ちょうどその長さの部分がある。主張は `Int` の列だけで書き、区切りのモデルは出てこない
- `equalRuns_contents`: `count_equal_runs` が数える `chunk_while { |a, b| a == b }` の区切りは、どれも連続した部分で、中のとなりどうしが等しい

`longest_ascending` は足し算をしないので、Spinel のモードでも数の範囲の前提はいらない（前提は要素の数が繰り返しの上限より小さいことだけ）。

## 対象外にしたもの・次の候補

- `chunk_while` の区切りの極大性を使う「同じ値が続く最長」などの例（`sliceRuns_covers` をそのまま使える）
- `chunk` の `map`（`%each_pack` を通る形）、Proc が true / false 以外を返すとき、Symbol・nil のキー
- 外部イテレータ（`next`・`peek`。意味論の対象外のまま）
