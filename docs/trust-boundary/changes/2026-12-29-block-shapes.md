# 引数とブロックの残りの形を読む（2026-12-29）

決定の記録は [docs/decisions/2026-12-29-block-shapes.md](../../decisions/2026-12-29-block-shapes.md)。

## 補題と定理

`tests/programs/parcel_postage.rb` の全体の出力の定理（`Specs/ParcelPostage.lean` の `program_output`）と、`postage` の仕様
`postage_call`（1000 以下なら `n * 3 + 50`）・`postage_over`（1000 より大きければ TypeError）を足した。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

どれも、読む前の文面の書き換え（`harness/`）。前後が CRuby で同じに動くことを信頼する。

- `source_rewrite_many_procs.rb`（`LateProcPass`・`ManyProcPass`）: 書き換えた Proc が、`yield` と組み込みのメソッドのブロックでは
  使われないこと。使われたときは、意味論が対象外で止める
- `source_rewrite_enum_methods.rb`（`EnumMethodPass`）: CRuby の Enumerable のメソッドが、each の渡した値をまとめるかどうかの表
- `source_rewrite_unblocked.rb`（`UnblockedPass`）: ブロックを渡す呼び出しが、文面にあるものだけであること。`send`・`method`・`eval` などの
  あるファイルでは使わない
- `source_rewrite_raise_forms.rb`（`RaiseFormPass`）・`source_rewrite_call_breaks.rb`（`CallBreakPass`）・
  `source_rewrite_parameter_shapes.rb`（`ParameterShapePass`）・`source_rewrite_block_call_forms.rb`（`BlockCallFormPass`）
- `source_rewrite_eval_bodies.rb`: 見えるものを作らないブロックの `class_eval` を `instance_eval` と読むこと
- `source_rewrite_packed_procs.rb`: 受け手が `K.new(…)` と決まる呼び出しを、K のメソッドの呼び出しと数えること

確かめているのは `harness/block_shape_check.rb`・`harness/changed_programs.rb`・`harness/rewrite_mix_check.rb`。
