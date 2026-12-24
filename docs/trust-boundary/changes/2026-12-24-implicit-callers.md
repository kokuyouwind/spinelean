# 組み込みのメソッドが中で呼ぶ名前の定義し直しを読む（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-implicit-callers.md](../../decisions/2026-12-24-implicit-callers.md)。

## 補題と定理

`lean/SpinelSem/Specs/NilCell.lean`（`tests/programs/nil_cell.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `on_to_s`・`core_text`: 定義し直した `NilClass#to_s` と組み込みの `to_s` の呼び分けは、nil なら "-"、整数なら十進の表示、文字列ならその文字列。
- `cell_spec`: `"[#{x}]"` を返す `cell(x)` は、x が nil・整数・文字列のとき、その表示をかぎかっこで囲んだ文字列を返し、状態を変えない。
- `row_spec`: `row(x, y)` は2つのマスを並べた文字列を返す。
- `program_output`: ファイル全体の出力。

定理が述べているのは、書き換えた後のトップレベルの関数について。式展開が定義し直した `to_s` を呼ぶことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、組み込みが中で呼ぶ名前の定義し直しのうち、そのファイルの操作が中で呼ばないものと、`to_s`・`to_proc` に広がった。
`to_s` を定義したふつうのクラスも、書き換えなしで構文が読めるときに断らなくなった。

## 信頼する基盤

`harness/source_rewrite_implicit.rb` と `harness/implicit_callers.rb` が、Ruby ソースから意味論の AST への変換に加わる。
ここに誤りがあると、元と違うプログラムについての証明になる。

- `harness/implicit_callers.rb` の表に抜けがないこと。CRuby での総当たりで作ったもので、試していない引数の組み合わせの呼び出しは入らない
- `Rational`・`Time` などの値がファイルに現れないことの判定（文面の語で見る）
- `to_s`・`to_proc` を中で呼ぶ操作のうち、書き出すもの（式展開・`puts`・`print`・`join`・`String()`・`&x`）の書き換え
