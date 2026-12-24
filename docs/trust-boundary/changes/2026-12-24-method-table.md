# `undef`・`prepend`・`method_missing`・メソッドの一覧・開き直したクラス（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-method-table.md](../../decisions/2026-12-24-method-table.md)。

## 補題と定理

`lean/SpinelSem/Specs/RectPerimeter.lean`（`tests/programs/rect_perimeter.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）。
`perimeter` と `volume` は `def` がなく、`method_missing` が受ける名前:

- `perimeter_call`: `Rect.new(w, h).perimeter` は `(w + h) * 2`。余分な引数は捨て、出力も前からあるオブジェクトも変えない
- `volume_call`: `method_missing` が `super` に渡す `volume` は、CRuby と同じメッセージの NoMethodError になる
- `answers_perimeter`・`answers_volume`: `respond_to?` の答えは、`perimeter` に true、`volume` に false
- `area_call`・`perimeter_area`: `def` で書いた `area` を a、`method_missing` が答える `perimeter` を p とすると、`p² = 16a + 4(w - h)²`
- `program_output`: ファイル全体の出力

前提は、Spinel モードで計算の途中の値が int64 に収まること。補助の補題は `ivar_rect`・`rect_class`。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、`undef`・`undef_method`・`remove_method`、`prepend`、`method_missing`・`respond_to_missing?`、メソッドの一覧と
`method_defined?` など、使った後に開き直すクラスに広がった。

意味論と CRuby が違っていた形を1つ直した。上のクラスがもう include しているモジュールをもう一度 include しても、メソッドを探す順は変わらない。

## 信頼する基盤

`harness/source_rewrite_method_table.rb`・`source_rewrite_missing.rb`・`source_rewrite_missing_flow.rb`・`source_rewrite_lists.rb` と、
`harness/ast_class_body.rb` の開き直したクラスの読み方が、Ruby ソースから意味論の AST への変換に加わる。ここに誤りがあると、元と違うプログラムに
ついての証明になる。

- `method_missing` に来る名前を、ファイルの文面から漏れなく数えること。漏れた名前の呼び出しは意味論の対象外で止まるので、値の誤りにはならない
- `method_missing` を持つものが、Ruby が `to_ary` などを暗黙に尋ねるところに来ないことの判定（`MissingFlow`）。漏れると、CRuby では `method_missing` が
  動くのに、意味論では動かない
- `prepend` を継承に写したとき、`super`・定数・インスタンス変数・クラスの名前が同じであること
- メソッドの一覧の答えを作る写しが、ファイルの定義の順と可視性を正しくたどること

定理の読み方にも注意が要る。`RectPerimeter` の定理は、書き換えた後の `perimeter`・`__sr_answers_perimeter` についての主張で、元の `method_missing` と
同じであることは、書き換え（`MissingPass`）の信頼に含まれる。
