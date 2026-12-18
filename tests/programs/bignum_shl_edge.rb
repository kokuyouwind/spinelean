# known-diff: spinel-int64-overflow
# `1 << 63` は結果がちょうど 2**63（`1 << 64` は bignum_ops.rb）。Spinel はこれを Bignum にせず（ビットの並びが int64 の最小値と同じ）、実行時に RangeError
# （Spinel の src/analyze_infer.c の infer_int_shl_overflows。docs/decisions/2026-12-18-bignum.md）
p 1 << 63
