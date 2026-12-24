# `Enumerator.new { |y| … }` の書き換え（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-enumerator-new.md](../../decisions/2026-12-24-enumerator-new.md)。

## 補題と定理

`lean/SpinelSem/Specs/EnumeratorNewEndless.lean`（`tests/programs/enumerator_new_endless.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `count_up_call`: `count_up(a, s, n)` は、終わりのない `Enumerator.new` を作って `first(n)` を呼ぶ。`n ≥ 1` で、並べる値が整数のモードに収まり、
  `n` が繰り返しの上限を超えなければ、新しい配列 `[a, a + s, …, a + (n - 1) * s]` を返す。出力も、もとからあった配列やオブジェクトも変えない。
- `each_untilW`: `Enumerator.new` の本体は、`i` 番目に `a + i * s` を渡し、受け手が止めるまで続ける。
- `program_output`: ファイル全体の出力。

`lean/SpinelSem/GeneratorLemmas.lean`: 書き換えた形に共通の補題。`newObj_enumr_obj`（Enumerator を作る）、`enumr_obj_pack_unfold`・`enumr_obj_untilW`
（オブジェクトの `each` が値を渡す約束 `PackUntilW` を、Enumerator が受け継ぐ）、`whileLoop_until`（終わらない `while` が、中の `yield` の `break` で止まる）。
すでにある `enumr_first_untilW` は、そのまま使った。

定理が述べているのは、書き換えた後のプログラムについて。元の `Enumerator.new` と同じに動くことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、`y` に値を渡すだけの `Enumerator.new { |y| … }` に広がった。

意味論の `next` は、ブロックを初めから回し直して次の値を求める。CRuby は続きから回す。そのため `next`・`peek`・`zip` などを使うファイルでは、
何度回しても同じ値を渡し、ほかに何も起こさないと文面から言い切れる本体だけを読む。書き換えない条件は決定の記録にある。

## 信頼する基盤

`harness/source_rewrite_generators.rb` が、Ruby ソースから意味論の AST への変換に加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- 本体を回し直してよいかの判定（`replayable?`）
- 外の変数を、値で渡してよいかの判定（`settled?`）。ほかの変数は、読み書きする lambda を渡す
- 値がいくつあってもそのままブロックに渡すメソッドの表（`RAW`）。`generator-check` が、固定した CRuby と一致することを確かめる
- 本体の値になる `y`（Enumerator::Yielder）の代わりのオブジェクトの、クラスを見るところがないことの判定（`yielder_seen?`）

`harness/ast.rb` は、書き換えが作る `Enumerator__sr_N.new(…).to_enum(:each)` だけを、Enumerator を作る式として読む。
