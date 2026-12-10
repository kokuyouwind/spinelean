# 0 でない Integer を倍精度にした値は 0 にならない

docs/decisions/2026-12-11-int-to-float-nonzero.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `round_pos_normal` | 正の整数の丸めの結果は、仮数が 2^52 以上 2^53 未満で指数が -52 以上の有限の値（0 にならない） |
| `round_tail_bounds` | 丸めの2回目のずらしは、仮数を 53 ビットちょうどに保ち、指数を減らさない |
| `pack_normal_unpack` | 仮数が 53 ビットちょうどで指数が -52 以上の有限の値は、詰めて有限なら同じ符号の有限の値に戻る |
| `ofInt_finite_sign` | 0 でない整数を倍精度にした値は、`|n| < 2^1024 - 2^970` なら `n` と同じ符号の有限の値 |
| **`posStep_intToFloat`・`negStep_intToFloat`** | `0 < d < 2^1024 - 2^970` なら `PosStep (intToFloat d)`、`d < 0` で `|d| < 2^1024 - 2^970` なら `NegStep (intToFloat d)` |
| **`Specs.InfRangeStep.first_over_call_int`・`first_over_excl_call_int`・`first_under_call_int`** | 幅の前提を `0 < d`（`d < 0`）と大きさの上限で書いた系 |
| `log2_eq_of`・`shiftRight_mantissa` | 補助（`Nat.log2` を上下から決める、右にずらした仮数） |

## 主張の変更

凍結した主張も、既存の補題・仕様の主張も変えていない（新しい補題と系を足しただけ）。

## 意味論の範囲

意味論は変えていない。Spinel の回帰のテスト `tests/programs/spinel_bug_empty_hash_slice_key.rb` を足した（CRuby と意味論が一致。
Spinel は NoMethodError。下書き1件）。

## 信頼する基盤

変更なし。
