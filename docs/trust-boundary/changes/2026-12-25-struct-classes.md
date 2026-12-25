# `Struct` を継承するクラスと、開き直した `Struct`（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-struct-classes.md](../../decisions/2026-12-25-struct-classes.md)。

## 補題と定理

`lean/SpinelSem/Specs/SpanRecord.lean`（`tests/programs/span_record.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `read_call`・`write_call`: 書き換えが作る `attr_accessor` の読み書き
- `width_call`: `width` は上の端と下の端の差（差が Spinel モードの範囲に収まるとき）
- `stretch_call`: `stretch(n)` は、同じオブジェクトの上の端を n 増やし、自分を返す
- `width_stretch`: `stretch(n)` の後の `width` は、前の `width` に n を足した値
- `program_output`: ファイル全体の出力

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変えていない。テストプログラムは `span_record.rb`・`struct_classes.rb`。

## 信頼する基盤

- 足した書き換え: `StructBasePass`（`harness/source_rewrite_struct_bases.rb`）。`harness/ast.rb` が、ほかの書き換えでは読めなかったファイルにだけ使う。
  親にするクラス `harness/library_sources/core_struct.rb` も信頼する基盤で、CRuby の `Struct` と同じに動くことを `struct-base-check` が確かめる
- `lean/SpinelRun.lean`（`lean-src`）が、メソッドの名前 `==` も Lean の文字列として書き出す
