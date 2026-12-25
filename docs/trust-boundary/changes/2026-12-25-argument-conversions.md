# 引数の to_int・to_str・to_hash（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-argument-conversions.md](../../decisions/2026-12-25-argument-conversions.md)。

## 補題と定理

`lean/SpinelSem/Specs/ShelfSlots.lean`（`tests/programs/shelf_slots.rb`）に、次の定理を足した。

- `middle_center`: 添字に渡した `Slot` は、`to_int` の値として働く
- `color_from_sticker`・`size_kept`: `merge` は `to_hash` の値を足し、ほかのキーは変えない
- `refusal_message`: 変換を持たない値を添字にすると、決まったメッセージの TypeError になる
- `program_output`: ファイル全体の出力

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、ふつうのクラスに書いた `to_int`・`to_str`・`to_hash` と、それを呼ぶ組み込みのメソッドに広がった。

## 信頼する基盤

`harness/source_rewrite_convert.rb` の `ConvertPass` が、Ruby ソースから意味論の AST への変換に加わる。

- `ConvertTable` に書いた変換の種類・順・凍結を調べるところが、CRuby と同じこと（`make convert-check` が全部の行を比べる）
- 変換しないとわかっているメソッドの一覧（`ConvertTable::PASS`・`NEUTRAL`）が、引数の変換を呼ばないこと
- 変換のメソッドの名前を変えたことが、ファイルのほかのところから見えないこと。名前で呼ぶ `send(:to_int)` などのあるファイルは書き換えない
