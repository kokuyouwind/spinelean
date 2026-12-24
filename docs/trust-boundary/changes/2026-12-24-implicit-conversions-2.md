# `coerce`・`<=>` の定義し直し・`to_proc`・モジュールの `inspect` を読む（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-implicit-conversions-2.md](../../decisions/2026-12-24-implicit-conversions-2.md)。

## 補題と定理

`lean/SpinelSem/Specs/FeeTotal.lean`（`tests/programs/fee_total.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `total_yen`: 整数 `y` と `Sen.new(b)` について、`total(y, Sen.new(b))` は `Sen.new(100 * y + b)` を返す。変わるのは、`coerce` が返す組（配列）が
  ヒープに1つ増えることだけ。
- `total_sen`: 両方が `Sen` なら `coerce` を呼ばず、銭の額を足す。状態は変えない。
- `program_output`: ファイル全体の出力。

`total_yen` は、`y * 100` と `y * 100 + b` が（Spinel モードでは）int64 に収まることと、`Sen` が Struct などを継承していないこと
（`hashObjKeyOk`。このファイルのとおり）を前提にする。`total_sen` の前提は、和が収まることだけ。
定理が述べているのは、書き換えた後の関数 `__sr_num_plus` を通る計算について。Ruby の `Integer#+` が `coerce` を呼ぶ動きと同じことは、
下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、`coerce` を定義したクラス、組み込みのクラスとモジュールの `<=>`、自作の `to_proc`、モジュールの `inspect` に広がった。

## 信頼する基盤

`harness/source_rewrite_coerce.rb`・`harness/source_rewrite_to_proc.rb`・`harness/source_rewrite_mixin_inspect.rb` と、
`harness/source_rewrite_implicit.rb`・`harness/source_rewrite_core.rb` の `<=>` の部分が、Ruby ソースから意味論の AST への変換に加わる。
ここに誤りがあると、元と違うプログラムについての証明になる。

- 数の演算子が `coerce` を呼ぶ条件と、演算子ごとの例外の決まり
- 組み込みが中で `coerce` を呼ぶ操作の一覧（`HIDDEN`・`BY_ARGUMENT`）に抜けがないこと
- `String#<=>` と `Array#<=>` が、相手や要素の `<=>` を呼ぶ決まりを書き出したもの
- `&x` が `to_proc` を呼ぶ条件と、エラーの文面
- モジュールの `inspect` を、`include` したクラスのどれに置くか

`harness/source_rewrite_core.rb` は、`super` の行き先が後の文で定義され、先に呼ばれうるときに書き換えなくなった（前は違う定義を呼んでいた）。
