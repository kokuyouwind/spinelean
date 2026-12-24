# 組み込みのクラスの initialize を置き換える形を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-core-initialize.md](../../decisions/2026-12-25-core-initialize.md)。

## 補題と定理

`lean/SpinelSem/Specs/ZeroFilledRows.lean`（`tests/programs/zero_filled_rows.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `initialize_call`: 幅 `n` だけを渡した `ZeroFilled#initialize` は、作りかけの配列を、`0` が `n` 個の配列にする。`n` が 2^30 以下であることが前提。
- `blank_row_call`: `prepend` の後の `blank_row(n)` は、`0` が `n` 個並んだ新しい配列を返し、出力しない。前提は同じ。
- `replace_run`: `xs.replace(ys)` の結果。
- `program_output`: ファイル全体の出力。

定理が述べているのは、書き換えた後の関数について。元の Ruby と同じに動くことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、決定の記録の表の形に広がった。

## 信頼する基盤

`harness/source_rewrite_core_init.rb` が、Ruby ソースから意味論の AST への変換に加わった。次のどれかに誤りがあると、元と違うプログラムについての証明になる。

- `new` を呼ぶところを全部見つけていること（見つけられない形があれば読まない）
- どの initialize が効いているかの判定と、隠れた変数を増やす場所
- 組み込みの initialize の代わりの文面と、引数の数・キーワードの渡り方
