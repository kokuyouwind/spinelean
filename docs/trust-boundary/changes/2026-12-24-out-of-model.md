# 意味論の対象外で止まる形を減らす（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-out-of-model.md](../../decisions/2026-12-24-out-of-model.md)。

## 補題と定理

- `replace_inner_call`（`lean/SpinelSem/Specs/ReplaceInner.lean`。`tests/programs/replace_inner.rb`）: `xs[1...-1] = ys` は、
  両端の間を `ys` の要素に置き換える。`xs` と `ys` が同じ配列でも成り立つ。ほかの配列・オブジェクトと出力は変わらない。
- `program_output`（同じファイル）: ファイル全体の出力。

公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

中身の変更はなし。定義 `floatRatResult` の名前を `ratResultE` に変えた（中身は同じ）ので、これを指す補題 `floatRationalizeEpsE_int_zero` の文面だけが変わる。

## 意味論の範囲

前は意味論の対象外で止まり、いまは値か例外になる形。一覧と確かめ方は決定の記録にある。

- 組み込みの値に、CRuby も持たないメソッドを呼ぶ形は NoMethodError。`respond_to?` は true・false
- 配列・String の添字に、Range・位置と長さ・Float を渡す形。変換できない引数は TypeError
- `**` の負の指数、数でない値を含む `sum`、Float を含む `count`・`include?`
- ブロックなしの `each_index`・`each_entry`、見つからないときの処理を渡す `find`

## 信頼する基盤

- `lean/SpinelSem/CoreMethodData.lean`: CRuby の組み込みのクラスが持つメソッドの名前の表。`harness/tables_check.rb --update` が固定した CRuby から作り、
  `make check` の `tables-check` が照合する。表に抜けがあると、CRuby では動く呼び出しが NoMethodError になる
- `coreLibraryNames`（`Eval.lean`）: `require` した標準ライブラリが組み込みのクラスに足すメソッドの名前。手で書いた表で、ここにある名前は対象外のまま
- `harness/fresh_strings.rb`: `scan`・`each_char`・`gsub` などがブロックに渡す String を、書き換えできる新しい String に読む
- `harness/ast.rb`: `rescue` のあるプログラムで、`Array.new(n, v)` の長さを先に調べる形に読む
