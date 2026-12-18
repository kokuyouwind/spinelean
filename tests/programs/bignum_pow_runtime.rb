# known-diff: spinel-int64-overflow
# `**` の両方がリテラルでなければ、Spinel は int64 の値として計算し、あふれれば RangeError（docs/decisions/2026-12-18-bignum.md）。
# リテラルどうしでも結果が int64 に収まる `2 ** 62` は int64 の値なので、それを 4 倍するとあふれる
p 2 ** 62 * 4
