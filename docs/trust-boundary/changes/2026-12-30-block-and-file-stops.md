# 引数・ブロック・列挙と、ファイル・スレッドの書き換えをやめる条件を狭める（2026-12-30）

決定の記録は [docs/decisions/2026-12-30-block-and-file-stops.md](../../decisions/2026-12-30-block-and-file-stops.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

どれも、読む前の文面の書き換え（`harness/`）。前後が CRuby で同じに動くことを信頼する。足した段はない。判定のうち、次が増えた。

- `source_rewrite_enum_for.rb`・`source_rewrite_generators.rb`: `return self.dup` と `y << v` は、Enumerator が次に回すときの値を変えないこと
- `source_rewrite_cursors.rb`: 本体の値の配列に入った Yielder は、取り出して表示するか呼ぶかしなければ、代わりのオブジェクトと見分けられないこと
- `source_rewrite_procs.rb`: `send` や `alias` のないファイルで、文面に見えないところから呼ばれるのは、`method(:f)` と書いたメソッドだけであること
- `source_rewrite_super.rb`: 同じ本体で前に書いた def の alias は、中身が `super` も `__method__` も使わなければ、元のメソッドと同じに動くこと
- `source_rewrite_handed_blocks.rb`・`source_rewrite_keyword_box.rb`: `super(…)` の引数とキーワードの値は、渡すブロックの式より先に計算されること
- `source_rewrite_mixin_inspect.rb`・`source_rewrite_mixin_forms.rb`: include したクラスから呼ぶモジュールの inspect と initialize は、名前を変えた写しと同じに動くこと
- `source_rewrite_range_walk.rb`: 値を渡すだけの each は、初めから回し直しても同じ値を渡すこと
- `source_rewrite_value_constants.rb`: クラスをはじめて開いた本体の先頭の、定義だけの文の間は、だれもそのクラスの定数を読まないこと
- `source_rewrite_dispatch.rb`: Hash と Array の `values_at` は、渡されたブロックを使わないこと
- `source_rewrite_fiber_control.rb`: ほかのスレッドの Fiber を動かしたときの例外を調べる順
- `source_rewrite_fibers.rb`: 繰り返しのブロックの引数は、回ごとに別の変数であること
- `source_rewrite_thread_queues.rb`・`source_rewrite_thread_shared.rb`・`source_rewrite_thread_effects.rb`: 入れた数だけ取り出した値の合計・並べ替え・個数、読まれない表への、負でない添字の書き込み、もう入っている変数への `||=` は、切り替わる順によらないこと
- `source_rewrite_files.rb`・`library_sources/files.rb`: Object に足したメソッドは、名前がファイルのクラスのものと違えば、ファイルの動きを変えないこと

main に前からあった違う値を1つ直した。`Fiber.yield` で止まっている Fiber に、ほかのスレッドから `transfer` したときの FiberError の文。

確かめているのは `harness/block_stop_check.rb`・`harness/thread_check.rb`・`harness/changed_programs.rb`・`harness/rewrite_mix_check.rb`。
