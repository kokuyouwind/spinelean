# モジュールの入れ子・include・開き直しの書き換え（2026-12-23）

決定の記録は [docs/decisions/2026-12-23-module-rewrite.md](../../decisions/2026-12-23-module-rewrite.md)。

## 補題と定理

`lean/SpinelSem/Specs/RectNamespace.lean`（`tests/programs/rect_namespace.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `rect_new`・`rect_w`・`rect_h`・`area_call`: モジュール `Geometry` の中のクラス `Rect` の `new`・読み取り・`area`。
- `scale_call`: モジュールの関数 `Geometry.scale(r, k)` は、辺を `k` 倍した `Rect` を返す。
- `scale_area`: `Geometry.scale(r, k)` の `area` は、元の面積の `k * k` 倍（Spinel モードでは途中の値が 64 ビットに収まることが前提）。
- `program_output`: ファイル全体の出力。

定理が述べているのは、書き換えた後のクラス `Geometry__sr_Rect` について。`Geometry::Rect` がこの名前になることは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、決定の記録にあるクラス・モジュールの形のぶんだけ広がった。

## 信頼する基盤

どれも、Ruby ソースから意味論の AST への変換の一部で、ここに誤りがあると、元と違うプログラムについての証明になる。

- `harness/source_rewrite_namespaces.rb`: 入れ子のクラス・モジュールをトップレベルに出す書き換えと、開き直した定義をまとめる書き換え。定数の参照を Ruby の順でたどる処理を含む。
- `harness/source_rewrite_modules.rb`: `include`・`extend`・`module_function`・`attr_*`・`private`・フック・`&b`・クラス自身の `@x` の書き換え。

差分テストの側では、`harness/runners.rb` が意味論の結果の例外クラスの名前 `M__sr_C` を `M::C` に戻してから比べる。

`harness/source_rewrite_check.rb` が、文面が変わる 3,069 本の前後を CRuby で動かして比べた（比べられない 19 本を除いて全部同じ）。
