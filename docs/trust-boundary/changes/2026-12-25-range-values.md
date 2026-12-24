# 端が数でない Range を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-range-values.md](../../decisions/2026-12-25-range-values.md)。

## 補題と定理

`lean/SpinelSem/Specs/VersionRange.lean`（`tests/programs/version_range.rb`）:

- `program_output`: 全体の出力（CRuby モードと Spinel モードで同じ）
- `supported_call`: `(low..high).cover?(version)` を返す `supported?` は、番号が `low` 以上 `high` 以下のときだけ true。`low` が `high` より
  大きくてもよい。整数の大きさにもモードにもよらない
- `cover_call`・`range_call`・`version_cmp`: 端が `<=>` を持つオブジェクトの Range の `cover?` と、作るところと、端の `<=>`

依存する公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。端がオブジェクト・Symbol・Time・同一性のある String・`nil..nil` の Range が、読む前の書き換えで動くようになった。

## 信頼する基盤

`harness/source_rewrite_range_values.rb` と、`harness/library_sources/range_values.rb`（Range の代わりのクラス）が、Ruby ソースから意味論の AST への
変換に加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- 代わりのクラスのメソッドが、CRuby の Range と同じ値・例外・`<=>` や `succ` の呼び出しをすること
- 代わりのクラスのオブジェクトが、元の Range と区別されるところ（`is_a?`・`===`・`inspect`・例外のメッセージ・`*r`）を、すべて書き換えるか、
  意味論の対象外で止めていること
- 端が数だけだとした Range の端が、いつも数であること

検査は `make range-value-check`（`harness/range_value_check.rb`）で、書き換えの前後と意味論をランダムなプログラムで比べる。
