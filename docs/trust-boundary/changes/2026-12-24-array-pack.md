# `Array#pack`・自作の `===`・名前を実行時に決める書き方（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-array-pack.md](../../decisions/2026-12-24-array-pack.md)。

## 補題と定理

`lean/SpinelSem/Specs/CaseBands.lean`（`tests/programs/case_bands.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）。
`===` を定義したクラス `Band` のオブジェクトで `case` の場合分けをするプログラム:

- `case_eq_call`: `Band.new(low, high) === x` は、`low ≤ x` かつ `x ≤ high` のときちょうど true
- `responds`・`eqq_call`: 書き換えた後の `__sr_eqq(p, x)` は、`Band` のオブジェクトなら、その `===` の答えを返す
- `label_call`: `label(x, cold, hot)` の答え。出力も、前からあるオブジェクトも変えない
- `label_cold`・`label_mild`・`label_hot`: 答えごとの条件。2つの範囲が重ならなければ、`when` を書く順は答えに関係しない
- `program_output`: ファイル全体の出力

前提は、`x` と範囲の両端が Integer であること（大きさの条件はない）と、`Band` という Struct が作られていないこと（`class Band` で定義したので、いつも成り立つ）。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、`Array#pack` と数の書式の `String#unpack`、自作の `===`、識別子でない名前の Symbol、`const_get`、
`inject(op)`、`instance_variable_get`・`instance_variable_set`・`instance_variable_defined?`、`respond_to?(m, all)`、`Hash.new { … }` の既定値を読むほかの書き方、
`Set.new(xs) { … }` に広がった。

## 信頼する基盤

`harness/source_rewrite_pack.rb`・`harness/library_sources/pack.rb`・`harness/source_rewrite_case_eq.rb`・`harness/source_rewrite_reflection.rb` と、
`source_rewrite_dispatch.rb` に足した部分、`harness/ast_pattern.rb` の `===` の呼び分けが、Ruby ソースから意味論の AST への変換に加わる。
ここに誤りがあると、元と違うプログラムについての証明になる。

- `library_sources/pack.rb` が、CRuby の pack と同じバイト列・同じ例外を返すこと
- `===` が暗黙に呼ばれるところ（`rescue`・`grep`・`slice_before` など）を漏れなく数えること
- `const_get`・`instance_variable_get` が選べる名前を、ファイルの文面から漏れなく数えること。漏れた名前は対象外で止まるか nil になる
- `respond_to?(m, true)` が見る private なメソッドの一覧。読むときの CRuby（4.0.4）から作る

定理の読み方にも注意が要る。`CaseBands` の定理は、書き換えた後の `__sr_case_eq`・`__sr_eqq` についての主張で、元の `===` と `when` と同じであることは、
書き換え（`CaseEqPass`）の信頼に含まれる。
