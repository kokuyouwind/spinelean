# `[*x]` と to_a、組み込みと同じ名前の super、条件の中の開き直しを読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-splat-and-super.md](../../decisions/2026-12-25-splat-and-super.md)。

## 補題と定理

`lean/SpinelSem/Specs/SeatStatus.lean`（`tests/programs/seat_status.rb`）:

- `program_output`: 全体の出力（CRuby モードと Spinel モードで同じ）
- `reserve_ok`・`reserve_full`: `reserve(seats, wanted)` は、足りれば `seats - wanted`、足りなければ `FullError` を投げる
- `code_state`・`code_of`: 捕まえた例外の `code` は、2つ上のクラスに書いた本体を動かして 409 を返す
- `status_spec`: すべての整数について、`status(seats, wanted)` は、足りれば `seats - wanted`、足りなければ 409。前提は、Spinel モードで
  引き算が int64 に収まること

依存する公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。決定の記録の表の5つの形が、読む前の書き換えで動くようになった。

## 信頼する基盤

`harness/source_rewrite.rb`・`source_rewrite_dynamic_defs.rb`・`source_rewrite_core.rb`・`source_rewrite_enum_for.rb`・
`source_rewrite_errors.rb`・`source_rewrite_own_names.rb` の、書き換えてよいかの判断を広げた。ここに誤りがあると、元と違うプログラムに
ついての証明になる。

- `*x` を `Array(x)` にしたとき、呼ばれる変換のメソッドと、その値・例外・出力が変わらないこと
- 条件の中で開き直した組み込みのクラスのメソッドが、条件の文が動くまでは、もとのメソッドと同じに動くこと
- 組み込みと同じ名前のメソッドの super を直接の呼び出しにするのは、間にほかの定義がないときだけであること

前からあった誤りを1つ直した（決定の記録の「前からあった、例外の文の違い」）。`harness/ast.rb` は、前に2つ以上の引数がある
`o.f(a, b, *xs)` を、どの def も数を選ばないときだけそのまま読む。

検査は `make splat-super-check`（`harness/splat_super_check.rb`）で、書き換えの前後と意味論をランダムなプログラムで比べる。

前からあった、書き換えの前後で結果が変わる形も3つ直した。`harness/source_rewrite_check.rb` をサンプルなしで流して見つかった。

- `source_rewrite_main_ivars.rb`: `def @x.b=(v)` の `@x` を、外側の self の変数として読む
- `source_rewrite_block_arguments.rb`: `attr_reader :to_proc` などで `to_proc` を足したクラスがあるファイルでは、`&x` を書き換えない
- `source_rewrite_keyword_calls.rb`・`source_rewrite_methods.rb`: 組み込みのメソッドから作った Proc の `parameters(lambda: …)` を書き換えない
