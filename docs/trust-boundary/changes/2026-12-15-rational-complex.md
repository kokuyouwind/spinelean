# Rational と Complex に対応する

docs/decisions/2026-12-15-rational-complex.md

## 補題と定理

新しい定理はない。`binopD` が左辺の Rational・Complex で自分のメソッドを、右辺の Rational・Complex で右辺の `%rop+` などを
呼ぶようになったので、二項演算の補題（RubyMLemmas.lean）に前提を足した。

- `binopM_run`・`binopM_r_int`: 左辺が値オブジェクトでない（`ho`。既定の証明 `intro _ _ h; cases h` で、具体的な値なら書かなくてよい）
- `binopM_int`・`binopM_float`・`binopM_int_noeq`: 右辺が値オブジェクトでない（`ho`。同じ既定の証明）
- `binopM_obj`: 左辺のクラスが Rational・Complex でない（`hc`。既定の証明 `simp`）
- `binopD_ref_ne`・`binopD_cases`（DenoteProof.lean）: 証明だけ直した（場合が1つ増えた）

- `Specs/EnumStopIter.lean` の `pair_diffs` の仕様: 組み込みのメソッドの表が長くなって表引きの simp が時間切れになったので、
  `maxHeartbeats` を 1600000 に上げた（証明は変えていない）
- `lean/lakefile.toml` の SpinelSemSpecs: 生成部分の `decide +kernel` も表を引くので `maxHeartbeats` を 400000 に（main の取り込み後に
  `Specs/ArithSeq.lean` が既定の 200000 を超えた）

どれも Rational・Complex でない値についての補題で、凍結した主張ではない。対象から Rational・Complex を除いた形になっただけ。

## 主張の変更

凍結した定理の主張は変えていない。

## 意味論の範囲

Rational（`Rational(a, b)`・`3r`・`Integer#to_r`・`quo`・算術・比較・丸め・表示）と、Integer・Rational を部分にする Complex
（`Complex(a, b)`・`2i`・`Integer#i`・`to_c`・算術・`==`・表示）。詳しくは決定の記録。Spinel モードでは、Rational を部分にする Complex と、
int64 や double で正確に計算できないかもしれない大きさの値を意味論の対象外にする（Spinel の仕様差）。
テストプログラム `tests/programs/rational_basic.rb`・`rational_div.rb`・`complex_basic.rb`・`complex_rational.rb`。

## 信頼する基盤

`harness/ast.rb`（Prism → 意味論の AST）が `Rational()`・`Complex()`・`3r`・`2i` と、それらを使うプログラムの `op_call`・`x.-@` を
読む分だけ増えた。意味論の評価の規則・Value・HeapObj は変わらない。
