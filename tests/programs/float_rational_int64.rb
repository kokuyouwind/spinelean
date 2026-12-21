# known-diff: float-rational-int64
# Float#numerator: 分子が int64 に収まらない Float（1.0e20）は、CRuby では多倍長の分子を返すが、
# Spinel は分数を int64 で作るので RangeError。
# 下書き: reports/2026-12-13-float-rational-int64.md
# （denominator は新しい Spinel が 1 を返すようになったが、意味論の Spinel モードはまだ RangeError にしているのでここでは比べない）
x = 1.0e20
begin
  p x.numerator
rescue RangeError
  puts "RangeError"
end
