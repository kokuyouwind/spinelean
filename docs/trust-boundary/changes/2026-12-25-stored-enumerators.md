# 変数に入れた、ブロックなしの map などの Enumerator（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-stored-enumerators.md](../../decisions/2026-12-25-stored-enumerators.md)。

## 補題と定理

`lean/SpinelSem/Specs/NumberLines.lean`（`tests/programs/number_lines.rb`）に、次の定理を足した。2行の文面はどんな文字列でもよい。

- `second_line_numbered`: `lines.map!` を回した後の2行目は、番号と元の行をつないだ文字列になる
- `before_numbering_kept`: 回すまで、2行目は元のまま
- `program_output`: ファイル全体の出力

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、配列・Hash・Range のブロックなしのメソッドの Enumerator を変数・引数・nil の `&b` で運ぶ形と、
ほかの Enumerator から作った `lazy` に広がった。

## 信頼する基盤

`harness/source_rewrite_stored_enums.rb` を足し、`harness/source_rewrite_lazy.rb` と、`harness/ast.rb` が書き換えた文面を選ぶ条件を変えた。信頼するのは次のこと。

- 代わりのクラス `Stored__sr` のメソッドが、組み込みの Enumerator と同じ順・同じ数の値をブロックに渡すか、対象外で止まること
- 受け手を動かすときに分けるので、組み込みの値でない受け手は元のメソッドを呼ぶこと

`make stored-enum-check` が、CRuby と比べて確かめる。
