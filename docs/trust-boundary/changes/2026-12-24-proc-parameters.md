# ブロックと proc の、必須でない引数の書き換え（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-proc-parameters.md](../../decisions/2026-12-24-proc-parameters.md)。

## 補題と定理

`lean/SpinelSem/Specs/BlockDefaultTotal.lean`（`tests/programs/block_default_total.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `total_run`: `items` の要素がどれも `[値段]` か `[値段, 個数]` なら、`total(items)`（本体は `items.each { |price, count = 1| … }`）は、
  個数のない要素を1個と数えた合計を返し、状態を変えない。要素の数と値は任意で、Spinel モードでは途中の値が Integer の範囲に収まること。
- `totalSpec_take_succ`・`totalSpec_example`: 合計の仕様の補題と例。
- `program_output`: ファイル全体の出力。

定理が述べているのは、必須の引数1つで受け取って長さで場合分けする、書き換えた後のブロックについて。元の `|price, count = 1|` と
同じに動くことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、ブロック・proc・lambda の既定値つきの引数・`*r`・その後ろの引数・入れ子の分解・`&b`、ブロックの中だけの
変数、`it`、`&b` を受け取るメソッドと proc の中の `yield` に広がった。書き換えない条件は決定の記録にある。

## 信頼する基盤

`harness/source_rewrite_procs.rb` が、Ruby ソースから意味論の AST への変換に加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- proc が呼ばれる所を文面から全部見つけること。抜けがあると、その呼び出しだけ値の渡し方が合わなくなる
- 組み込みのメソッドがブロックに渡す値の数の表（`COUNTS`・`HASH_TWO`・`SPREAD`・`PAIRS`）
- 1つの配列を分けて受け取る条件と、既定値・分解の評価の順

ローカル変数の proc を `&` で組み込みのメソッドに渡すファイルは、そのまま読めても、書き換えた後の文面を読む（`harness/ast.rb` の `handed_program`）。

確かめているのは `harness/source_rewrite_check.rb` と `harness/proc_check.rb`（どちらも書き換えの前後を CRuby で動かして比べる）。
