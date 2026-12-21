# 意味論の Spinel モードを 3e1072e301 の Spinel に合わせる

## 決めたこと

差分テストの基準の Spinel を 3e1072e301 に上げたとき（docs/decisions/2026-12-21-spinel-pin-bump.md）、意味論の Spinel モードが
新しい Spinel とずれる所をテストで比べない形にしていた。その宿題の3つと、同じときに `# lean-out-of-model: spinel` の印に替えた
7本のうち新しい Spinel の挙動がはっきりしている3つを、新しい Spinel に合わせる。どれも Spinel のソース（lib/・builtins/）を読み、
CRuby・Spinel・意味論で一致することを確かめた。

| 呼び出し | 2026.10.25 の Spinel と以前の意味論 | 3e1072e301 の Spinel と新しい意味論 | 根拠 |
| --- | --- | --- | --- |
| `0 ** NaN`（Integer ** Float） | NaN | 0.0（CRuby と同じ） | `sp_int_pow_float` |
| `Float#denominator` | 分子が int64 の外なら RangeError、分母が 2^63 以上は対象外 | 整数の Float は 1（CRuby と同じ）、分母が 2^63 以上なら RangeError | `sp_float_denominator` |
| `Float#numerator` | 分子が -2^63 でも RangeError、分母が 2^63 以上は対象外 | 分子が int64 に収まれば分子（-2^63 も）、外なら RangeError | `sp_float_numerator` |
| `Integer#gcd` | 先に絶対値をとるので int64 の最小値で RangeError | 符号つきのまま割り、最後に絶対値。結果が 2^63 のときだけ RangeError | builtins/integer.rb |
| 負の Float の `**` で、指数が無限大か int64 に入らない整数 | 対象外 | C の `pow` の値（CRuby と同じ） | `sp_float_pow` が `y != round(y)` で比べる |
| `Float#round(n)` が 0 でない値から -0.0 になる | 対象外（リテラルの桁数で 0.0） | -0.0（CRuby と同じ） | float_more_check で確認 |
| 終わりが Float の無限大の Range の `size`・`count` | 対象外（int64 の端の Integer） | Infinity（CRuby と同じ） | spinel_bug_range_size_infinity.rb |

`Integer#gcd` の本体（`intGcdE`）は Spinel の builtins/integer.rb と同じ式にしてあり、tests/programs/int_gcd_open.rb を読んだ形と
`rfl` で一致させている（`Specs.IntArrays.intGcdM_eq`）。そこで int_gcd_open.rb も新しい本体に書き換え、仕様の証明
（`Specs.IntGcdOpen.gcd_loop`・`gcd_body`）を符号つきの Euclid の互除法で証明し直した。int_gcd.rb は 2026.10.25 の版の写しとして残す。

## 合わせなかったもの

`# lean-out-of-model: spinel` の残りの4本は、新しい Spinel が Bignum に昇格させるか（`int_round_digits_big`・
`int_round_digits_overflow`・`opassign_promoted_index`）、配列にしない計算に変わったか（`range_sum_huge`）で、
静的な型やあふれ方を写す設計が要るので、このままにする。

負の Float の `**` で指数が整数でない（NaN を含む）ときは、Spinel が `Math::DomainError` にするが、静的な型によっては C の `pow` の
NaN になるので、両方のモードで対象外のままにする（CRuby は Complex）。

## テスト

- `harness/float_more_check.rb`・`harness/int_arrays_check.rb` で Spinel と比べないようにしていた呼び出しを戻した
  （`int_arrays_check` のあふれに `MIN.gcd(0)` を足した）
- tests/programs: float_pow_zero_nan.rb・float_rational_int64.rb に外した行を戻して足し、float_pow_spinel_bugs.rb・
  float_round_neg_zero.rb・spinel_bug_range_size_infinity.rb の `lean-out-of-model: spinel` の印を外した
