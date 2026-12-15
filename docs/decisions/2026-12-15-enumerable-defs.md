# Spinel の Enumerable の Ruby 定義と組み込みのメソッドの一致（2026-12-15）

段階277（docs/decisions/2026-12-15-enumw-helpers.md）と同じ形の実証。Spinel の `builtins/enumerable.rb`（2026.10.25、2814693f6）は、
`include Enumerable` したクラスの `obj.m(args) { ... }` を、コンパイルの前に `__enum_m(obj, args) { ... }` に書き換え、
`recv.each { |x| ... yield ... }` で回すトップレベルのメソッドで動かす。その定義が、意味論の組み込みの Enumerable のメソッドと
同じ結果になることを、受け手が配列のときについて示した。

## 写し方

`tests/programs/enumerable_defs.rb` に、`tally`・`partition`・`group_by`・`min_by`・`max_by`・`minmax_by`・`minmax`・`filter_map`・
`flat_map`・`count`・`any?`・`all?`・`none?`・`one?`・`find`・`find_index`・`take_while`・`drop_while`・`grep`・`grep_v` と、
`none?` などが使う `__no_false` を写した（意味論・CRuby・Spinel で全体の出力が一致する）。書き換えは、Spinel が書き換えのときに
足す受け手を最初の引数 `recv` にし、`each` を `recv.each` にしただけ。`min_by(n)`・`max_by(n)` の枝は写していない
（Spinel の書き換えが n つきを helper に渡さない）。`each_with_object`・`cycle`・`each_with_index`・`inject`・`reduce` は、
段階277 の Enumerator の helper と重なるか、書き換えの対象でないので写していない。

## 読めるようにした Ruby の書き方（harness/ast.rb）

定義をそのまま写すために、Ruby の AST の読み方を2つ足した（信頼する基盤の変更）。

- `r[k] ||= v`・`r[k] &&= v`（`tally`・`group_by` が使う）: CRuby と同じく `r` と `k` を1回だけ評価し、`r[k]` が偽（`&&=` は真）
  のときだけ `v` を評価して `r[k] = v` を呼ぶ。式の値は `r[k]` か `v`。`r[k] += v`（`call_op_write`）と同じく、副作用のありうる
  `r`・`k` は隠れた変数に入れる。
- 式展開の値の位置の `x.class`（`"comparison of #{a.class} with #{b} failed"` のような例外のメッセージ）: 意味論にはクラスの値が
  ないので、値の種類を `is_a?` で順に調べてクラスの名前の String にする。式展開は値の `to_s` だけを使い、`Class#to_s` は
  クラスの名前なので、出力は同じ。調べるのは組み込みの値のクラス（Integer・Float・String・Symbol・NilClass・TrueClass・
  FalseClass・Array・Hash・Range・Proc）と、そのファイルで定義したクラス（後に定義したものから。子クラスは親より後に
  定義されるので、子の名前が先に当たる）。どれでもない値（例外のオブジェクト・Set・Enumerator など）は意味論の対象外にする。
  式展開の外の `x.class` は今までどおり読まない。

## 示したこと（`lean/SpinelSem/Specs/EnumerableDefs.lean`）

ブロックが状態を変えずに関数 `q` のようにふるまうとき（`hq`）:

- `any?`・`all?`・`none?`・`find`・`find_index`・`take_while`・`drop_while`・`count`: 組み込みの `Array` のメソッドと
  結果（値と状態）がちょうど一致する（`*_eq_builtin`）。`find_index`・`count` は Spinel モードで数が int64 に収まる長さを前提にする
- `min_by`・`max_by`: ブロックの値が Integer のとき一致する
- `partition`: どちらも新しい配列を3つ作り、3つ目の `[真の要素の配列, 偽の要素の配列]` を返す。Spinel の定義は真の要素の配列を
  先に、組み込み（CRuby の `enum_partition` と同じ）は偽の要素の配列を先に作るので、ヒープの番地の並びだけが違う
  （`partition_vs_builtin` は両方の結果を具体的に書いて並べた）

`group_by`・`tally`・`minmax` などの残りは、全体の出力の定理（`program_output`）でだけ確かめている。
