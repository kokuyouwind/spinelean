# Spinel の Enumerator を1つずつ回す helper の実証（2026-12-15）

docs/roadmap.md の実証の候補「Enumerator の helper」。Spinel の `builtins/enumerator.rb`（2026.10.25、2814693f6）は、
`break` するブロックを Enumerator に渡す `enum.m(args) { ... }` を、コンパイルの前に `__enumw_m(enum, args) { ... }` に書き換え、
`recv.each { |x| ... yield ... }` で1つずつ回すトップレベルのメソッドで動かす。その書き換えが結果を変えないことを、
受け手が配列のときについて示した。Enumerator（`Enumerator` の値）と Array だけを使う題材なので、並行で広げている
Float・Range・Symbol・String とはぶつからない。

## 写し方

`tests/programs/enumw_helpers.rb` に、`map`・`select`・`reject`・`filter_map`・`each_with_object`・`inject0`・`inject1`・
`with_index`・`each_entry` の9つを書き換えずに写した（意味論・CRuby・Spinel で全体の出力が一致する）。String の部品を回す
`__enumw_str_*_with_index` と、`dup`・`shift` を使う `each_slice`・`each_cons` は写していない。

## 示したこと（`lean/SpinelSem/Specs/EnumwHelpers.lean`）

- `__enumw_each_entry(xs) { |ps| body }` は、**どんなブロックでも** 組み込みの `xs.each { |ps| body }` と同じ結果になる
  （値・出力・ヒープ・`break`・`next`・ブロックの中の `return`・例外。ブロックの引数の数は問わず、ブロックが `xs` を書き換えてもよい）。
  証明は `Integer#times` の実証（`Specs/IntTimes.lean`）と同じ形で、helper の中のブロック `{ |x| yield x }` を1回呼んだ結果と、
  組み込みの `each` にブロックを直接渡した結果を、失敗の種類ごとに対応させる（`StepRel`・`LoopRel`）
- `__enumw_map`・`__enumw_select`・`__enumw_reject` は、状態を変えず関数のようにふるまうブロックなら、組み込みの `map`・`select`・
  `reject` と結果がちょうど一致する

### fuel 切れの境目

helper の中の `recv.each` は、呼び出しの式より 2 少ない fuel を繰り返しの上限にする。値の段階（`each_entry_call`）は同じ上限で比べ、
「同じ結果か、どちらも fuel 切れ」と言える。式の段階（`each_entry_eq_each`）は同じ fuel の式どうしを比べるので、
「helper の呼び出しが fuel 切れでない結果になるなら同じ」の形にした（組み込みの繰り返しは上限を増やしても、fuel 切れでない結果は
変わらない: `blockLoop_mono`）。fuel は意味論の評価器の作りで、Ruby の挙動ではない。

### map などを「どんなブロックでも」にしなかった理由

helper は結果の配列 `acc = []` を繰り返しの前に作り、組み込みの `map` は繰り返しの後に作る。ブロックがヒープに新しいものを作ると、
結果の配列の番地がずれる（中身の対応は保たれるが、状態はちょうどは一致しない）。ヒープの番地の付け替えを入れた対応は大きくなるので、
今回は状態を変えないブロックに限った。
