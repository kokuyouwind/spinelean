# rationalize(eps)・Hash#default=・default_proc = nil・Enumerator#inspect

docs/decisions/2026-12-17-rationalize-eps.md

## 補題と定理

- `lean/SpinelSem/RationalizeEpsLemmas.lean`（新規）: `evalSend_rat_rationalize`（`Rational#rationalize(eps)` の本体が呼ぶ内部の
  呼び出しを `ratRationalizeEpsE` に当てた形）、`Q_sub_add_zero`、`ratRationalizeEpsE_int_zero`（eps が 0 なら受け手の Rational）、
  `floatRationalizeEpsE_int_zero`（負でない Float と eps 0 は Float の `to_r` と同じ）、`hashSendMore_default_set`・
  `hashSendMore_default_proc_nil`（ヒープの既定値を書き換える）

- `Eval.lean` の `hashSetDefaultO`（新規）: `hashSendMore` の最後の場合（意味論の対象外）の前に `default=`・`default_proc=` を見る。
  `hashSendMore` に場合を足すと等式の補題（`hashSendMore.eq_1` など）を作るところで時間の上限を越えたので分けた

## 主張の変更

凍結した定理の主張は変えていない。弱める変更が1つある（承認待ち）。

| 補題 | 変更 | 理由 |
|---|---|---|
| `inspectTop_of_scalar`（PLemmas） | 前提 `∀ a, v ≠ .ref "Enumerator" a` を足した（使っている証明はない） | Enumerator の `inspect` はヒープの `@%recv` などを読むので、ヒープによらない `valInspect?` と同じでなくなった。書き換えできる String・Set を足したときと同じ形 |

## 意味論の範囲

- Float・Rational・Integer の `rationalize(eps)`（`floatRationalizeEpsE`・`ratRationalizeEpsE`。`FloatRatOps.lean` の `simplestF`・
  `simplestEnds`）。eps が数でないもの、Spinel モードで int64 に入らない結果、4000 段で終わらない連分数は対象外
- Hash の `default=`（String は対象外）、`default_proc = nil`（nil でない値は対象外）
- Enumerator の `inspect` と `p`（`enumrShow?` の表にあるメソッドの Enumerator だけ。ほかは対象外）

テストプログラム tests/programs/rationalize_eps.rb・rationalize_eps_spinel_bugs.rb・hash_default_set.rb・
hash_default_proc_nil_spinel_bugs.rb・enumerator_inspect.rb・enumerator_inspect_spinel_bugs.rb。

## 信頼する基盤

`harness/ast.rb` が引数1つの `rationalize`（結果を数として扱う NUM_MAKERS にも入れた）と `default=`・`default_proc=` を読むようにした（読み方は他の呼び出しと同じ）。
