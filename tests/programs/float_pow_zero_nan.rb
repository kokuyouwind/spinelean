# Integer ** Float: 0 ** NaN は、CRuby（fix_pow）は C の pow を呼ぶ前に 0.0 を返す。以前の Spinel は pow(0.0, NaN) の NaN を返していたが、
# upstream で直り、いまの Spinel も 0.0 を返す（下書き reports/2026-12-15-int-pow-zero-nan.md は直った）。
# 意味論の Spinel モードはまだ以前の Spinel に合わせて NaN を返すので、`0 ** nan` はここでは比べない（意味論を直すまでの宿題）。
p(0 ** 2.0)
p(0 ** -2.0)
