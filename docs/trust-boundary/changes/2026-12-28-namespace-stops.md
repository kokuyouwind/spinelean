# 入れ子のクラスとモジュールの書き換えが、ファイル全体をやめる形を減らす（2026-12-28）

決定の記録は [docs/decisions/2026-12-28-namespace-stops.md](../../decisions/2026-12-28-namespace-stops.md)。

## 補題と定理

`tests/programs/export_formats.rb` の全体の出力の定理（`Specs/ExportFormats.lean` の `program_output`）を足した。

## 主張の変更

変えていない。`rect_namespace.rb` の生成物では、空になった `module Geometry` の開きを消すようになったので、`Geometry` と
`Geometry__sr_Rect` の並びだけが入れ替わった。`Specs/RectNamespace.lean` は書き換えずに通る。

## 意味論の範囲

`Eval.lean` は変更なし。読む側だけで、入れ子のクラスの別名、`class C < self`、どこにもない定数、フックに渡る入れ子のクラス、
`ancestors`・`method` のあるファイルの入れ子などを読む。

## 信頼する基盤

`NamespacePass`（`harness/source_rewrite_namespaces.rb`）に、`harness/source_rewrite_namespace_missing.rb` を足した。信頼する判定のうち、次が増えた。

- 定数がどこからも来ないと言い切れること（`include`・継承・`const_missing`・ライブラリ・組み込みのクラスをたどった後）
- 1度だけ上から動く場所の読み出しが、文面の位置で前後を決められること
- 仮の名前を元の名前に戻すところに、フックの引数・`ancestors`・`method(:f).owner`・受け継いだ関数の `self` を足しても、もれがないこと
- 空の `module M; end` を消しても、次に `M` を開くまでに誰も `M` を見ないこと（名前で調べる `const_get` などがあれば消さない）
- 本体の `rescue K => e` を `$!` の代入に替えても、同じ例外が入ること

確かめているのは `harness/namespace_check.rb`・`harness/changed_programs.rb`。
