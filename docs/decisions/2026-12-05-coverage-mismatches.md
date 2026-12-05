# make coverage で見つけた食い違いの分類と修正（2026-12-05）

PR #117 の `make coverage` で、期待する出力と意味論の出力が違うものが Spinel のテストで 18 件、CRuby の bootstraptest で 11 件あった。
1件ずつ CRuby・Spinel・意味論で流して分類し、意味論の誤りとハーネスの問題を直した。修正のあとは、どちらも「不一致」は 0 件。

## 分類

| 分類 | 件数 | 中身 |
| --- | ---: | --- |
| 意味論の誤り | 16 | クラスのメソッドと initialize の既定引数を捨てていた（10）、引数なしの `Data#with`（1）、`String#-@`（3）、`Range#cover?` に Range を渡す形（1）、Spinel のテスト `zip_many_operands.rb`（zip に 4 つ以上の引数を渡すと ArgumentError。対象外にした）（1） |
| ハーネスの問題 | 10 | ブロックを使う上のメソッドへの `super`（意味論はブロックを渡さない）（4）、組み込みのクラスの `new`（`Ractor.new` を NameError にしていた）（1）、モジュールの本体で代入した定数の名前をトップレベルの参照にも使っていた（`RUBY_ENGINE`）（1）、`--int-overflow=promote` で動かす Spinel のテスト `promote_*.rb`（2）、ループの中の assert_equal に同じ名前をつけていた（`test_insns.rb:473` の 2 件。中身は `-'true'` で、上の `String#-@` で一致になった）（2） |
| 仕様差 | 3 | Spinel が型をつけた入れ物に別の種類の値を入れると TypeError になる、Spinel 固有の期待（`masgn_boxed_ivar_slot_mismatch.rb`・`typed_hash_store_refuses_foreign_kind.rb`・`rbs_array_seed_box_violation.rb`） |
| Spinel のバグ | 0 | ブロックを渡す `super`・`-"str"`・`cover?(range)` などは、固定した Spinel も CRuby と同じ出力だった |

## 意味論の修正（`lean/SpinelSem/Eval.lean`）

- `ClassMember.toMethod` が `MethodDef.defaults` を写していなかった。クラスのメソッドと initialize の既定引数は、段階39 から読めていたのに
  意味論では引数の数の誤りになっていた。いまは写す。既定値の式は呼ばれたメソッドの中で評価する（レシーバのインスタンス変数を読む）。
  initialize の既定値の式で self のメソッドを呼ぶ形は、これまでどおり意味論の対象外
- `Data#with`: 引数なしの `v.with` は受け手そのもの（`%kw` の既定値を nil にして見分ける）
- `evalNeg`: `String#-@` は同じ文字列を返す（意味論の文字列は書き換えのない値なので、凍結と重複の除去は見えない）。固定した Spinel も同じ
- `Range#cover?` に Integer の Range を渡したときは、その範囲がまるごと入るか（`rangeCoverRange`。CRuby の `r_cover_range_p`。
  -1〜3 の両端と `..`・`...` の 3600 通りで CRuby と一致することを確かめた）。`include?`・`member?`・`===` はこれまでどおり要素として比べる
- `MethodDef.arityMsg` の印 `variadicArityTag`: Ruby では引数の数に上限がないメソッド（`zip`）に、意味論が受け取れる数より多く渡したら
  ArgumentError でなく意味論の対象外

凍結した定理の主張は変えていない。`BlockRunLemmas.evalNeg_noOut` に場合を 1 つ足しただけ。

## ハーネスの修正

- `harness/ast.rb`
  - `super`: 上のクラスで見つかるメソッド（その先の `super` も）が、受け取ったブロックを使う（`yield`・`block_given?`・`&blk`）なら読まない。
    Ruby の `super` は呼ばれたメソッドのブロックも渡すが、意味論の `super` の呼び出しはブロックを渡さない。上のメソッドがブロックを
    使わなければ、渡しても渡さなくても見えないので、これまでどおり読む
  - `C.new`: C がこのファイルで定義していない組み込みのクラス・モジュール（`CoreMethods::CLASSES`）なら読まない。意味論はファイルで
    定義していないクラスの new を「定義する前に使った」NameError にする（Spinel モードは対象外）ので、`Ractor.new`・`String.new`・
    `ArgumentError.new(m)` が CRuby と違う答えになっていた
  - トップレベルの定数の参照: モジュールの本体で代入した定数を「このファイルで代入した定数」に数えない（`const_writes(modules: false)`）
- `harness/tables_check.rb`・`harness/core_methods.rb`: 組み込みのクラス・モジュールの名前 `CLASSES` を、固定した CRuby から生成する
- `harness/coverage.rb`
  - Spinel のテストの `promote_*.rb` を数えない（Spinel の Makefile も既定のモードでは動かさない）
  - 期待する出力が Spinel 固有の挙動のテストは「仕様差」に分ける（`# spinel: not-cruby` の印か、印のない 2 件の表 `SPEC_DIFF`）
  - bootstraptest のループの中の assert_equal は、同じ行の 2 件目から `#2` のように名前に番号をつける

回帰は `tests/programs/coverage_fixes.rb`（CRuby・Spinel・意味論で一致）。
