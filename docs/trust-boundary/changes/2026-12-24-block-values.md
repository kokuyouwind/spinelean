# 中身のわからない値を `&` で渡す形を広げる（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-block-values.md](../../decisions/2026-12-24-block-values.md)。

## 補題と定理

`lean/SpinelSem/Specs/PriceTable.lean`（`tests/programs/price_table.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `prices_hash`: `def prices(names, table) = names.map(&table)` は、`table` が Hash のとき、`names` の要素ごとに `table` を引いた値
  （ないキーは既定値）の新しい配列を返す。ヒープの末尾に結果の配列を足すほかは、状態を変えない。前提は、要素が数・文字列・Symbol など
  そのままキーになる値であること（`hashKeyOk`）と、繰り返しの上限（fuel）が配列の長さより大きいこと。
- `looked_length`: 返る配列の長さは、`names` の長さと同じ。
- `program_output`: ファイル全体の出力。

定理が述べているのは、実行時に `table` のクラスを見る形に読んだ後のメソッドについて。元の `&table` と同じに動くことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、中身のわからない値を `&` で組み込みのメソッドや自作のメソッドに渡す形に広がった。読まない条件は決定の記録にある。

## 信頼する基盤

Ruby ソースから意味論の AST への変換に、次が加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- `harness/ast_block_pass.rb`: `&k` の k の実行時のクラスごとの読み方、組み込みのメソッドがブロックに渡す値の数の表とブロックを使わないメソッドの表、
  yield で渡す値の数と `&blk` の使い方を def の文面から決めること
- `harness/source_rewrite_forms.rb`: `h.merge(o, &b)` を、b を呼ぶブロックの形にすること

確かめているのは `harness/block_value_check.rb` と `harness/source_rewrite_check.rb`。
