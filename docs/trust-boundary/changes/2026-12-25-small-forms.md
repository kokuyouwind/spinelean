# まだ読めない小さな書き方をまとめて読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-small-forms.md](../../decisions/2026-12-25-small-forms.md)。

## 補題と定理

`lean/SpinelSem/Specs/StoredLazy.lean`（`tests/programs/stored_lazy.rb`）の `program_output`: ファイル全体の出力。
公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。変数に入れた Lazy、`object_id` の比べ方、`instance_variables`、`redo`、ブロックなしの `loop`、
`bytesplice` などの小さな書き方を、書き換えて読めるようになった。

これまで読んでいた String の `clamp` は、返す文字列の同一性が誤っていた。それが見えるファイルでは、比べて選ぶ関数に書き換える。

## 信頼する基盤

- `harness/source_rewrite_lazy.rb` と `harness/library_sources/lazy.rb`: 代わりのクラスが、Lazy の段と同じ順に、同じ値だけを元から取り出すこと
- `harness/ast.rb`（`lazy_take_lost?`）: CRuby で `take(0)` が効かなくなる段の並びを、全部見つけること
- `harness/source_rewrite_object_ids.rb`: `object_id` の値そのものが結果に出る使い方を、全部見つけて止めること
- `harness/source_rewrite_ivar_lists.rb`: 文面から決めた、変数に値を入れる順
- `harness/source_rewrite_redo.rb`・`harness/source_rewrite_small_calls.rb`・`harness/library_sources/small_calls.rb`: 書き換えの前後が同じに動くこと
- `harness/source_rewrite_fill.rb`: `clamp` の結果の同一性が見えるファイルを、全部見つけること

確かめているのは `harness/small_forms_check.rb`（`make check` の `small-forms-check`）と `harness/source_rewrite_check.rb`。
