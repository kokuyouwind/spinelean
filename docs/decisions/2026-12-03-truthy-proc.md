# 段階67: 真偽値以外を返す Proc（`chunk_while`・`slice_when`）（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階66 の「次の候補」から
「true / false 以外を返す Proc（truthiness）」を選んだ。意味論（`Eval.lean`）と `harness/ast.rb` は変えていない。
凍結した主張は変えていない。

## 何が問題だったか

Ruby の条件は真偽値に限らない。`nil` と `false` だけが偽で、`0` も `""` も真になる。意味論の評価器はもともと `Value.truthy` で
この規則どおりに動く（`%chunk_while_p`・`%slice_when_p` の本体も、Proc の値を `if` と `!` に渡すだけ）。

ところが、段階61〜66 の `chunk_while`・`slice_when` の一般の補題（`arr_slice_p_yieldsF` から `enumr_slice_partition_sel` までの 15 個）は、
Proc の呼び出しが **`.bool (g a x)` を返す** ことを前提にしていた（段階61 の決定記録にも「Proc の値は true / false に限った」と書いた）。
そのため `chunk_while { |a, b| a == b && a }`（`a` か `false` を返す）や `slice_when { |a, b| b if b < a }`（`b` か `nil` を返す）の
ような、ふつうに書く Ruby の仕様が証明できなかった。

`select`・`find`・`all?`・`partition`・`take_while` などほかの一般の補題は、はじめから `(q x).truthy` の形で値の真偽だけを使っていた。
真偽値の前提が残っていたのは `chunk_while`・`slice_when` の Proc の補題だけだった（`grep '(.ok (.bool (g a x)), s)'` で確かめた）。

## 決めたこと

### 前提を「値は何でもよく、その真偽が `g a x`」にした `_v` 版（`SliceEachLemmas.lean`・`SliceMapLemmas.lean`・`PartitionLemmas.lean`）

- Proc の前提を `∃ v, table ... procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x` にした版を、15 個それぞれに
  `<元の名前>_v` として足した。区切りのモデル（`sliceRuns (sliceCut inv g) ys`）は元のまま。`g` は値の真偽を表す
- 中心の証明は `arr_slice_p_yieldsF_v` だけ。切るかどうかの条件の評価を `slice_cond_run_v`（`chunk_while` は `!v` で真偽値、
  `slice_when` は `v` そのもの）にして、`if` が見る真偽が `sliceCut inv g` と一致することを示す。ほかの 14 個は下の補題を `_v` 版に替えただけ
- **元の 15 個は主張を変えずに `_v` 版の系にした**（`v := .bool (g a x)`、`(.bool b).truthy = b`）。一般化なので承認は待たない
  （CLAUDE.md の運用）。既存の Specs（`SliceEach`・`SliceMap`・`EnumrPartition`）は元の名前のまま通る

### 例（`tests/programs/truthy_proc.rb`、`Specs/TruthyProc.lean`）

- `count_same_runs`: `xs.chunk_while { |a, b| a == b && a }.each { |_r| n += 1 }`。ブロックは `a`（`0` も真）か `false`
- `count_desc_cuts`: `xs.slice_when { |a, b| b if b < a }.each { |_r| n += 1 }`。ブロックは `b` か `nil`
- 仕様（`count_same_runs_call`・`count_desc_cuts_call`）は、段階61 の `a == b`・`b < a` と同じ区切りのモデル
  （`SliceEach.equalRuns`・`SliceEach.descCutRuns`）の数になること。値の真偽だけが区切りを決めることがそのまま定理になる
- 全体の出力の定理は `bin/balas add` が作った。CRuby と Spinel の出力も一致する（`make check` の `ruby-lean`・差分テスト）

## 入れなかったもの・次の候補

- ブロックつきですぐ配列にする `%chunk_while`・`%slice_when`（Enumerator を作らない形）の一般の補題は、もともと無い（全体の出力の定理だけ）
- `drop_while`、`chunk`・`slice_when` の Enumerator の `take_while`、`select` の仕様に区切りの極大性、Symbol・nil のキー
