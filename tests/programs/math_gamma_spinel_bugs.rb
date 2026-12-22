# spinel-bug: reports/2026-12-22-math-gamma-fact-table.md
# Math.gamma の 13 以上の整数: CRuby は 23! より小さい階乗を表から返す（math.c の fact_table）。Spinel は C の tgamma をそのまま
# 呼ぶので、引数がコンパイル時に決まらないと最後の桁がずれる（docs/decisions/2026-12-22-math-libm-rest.md）。
[13, 14, 15, 17, 19, 23].each { |n| p Math.gamma(n) }
