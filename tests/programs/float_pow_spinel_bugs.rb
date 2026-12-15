# 負の Float の、無限大や int64 に入らない大きな整数の指数（docs/decisions/2026-12-15-float-pow.md）。
# CRuby は C の pow の値（(-1.0) ** inf は 1.0、(-2.0) ** inf は Infinity）。Spinel の sp_float_pow は、指数が整数かどうかを
# (long long) に変換して比べるので、int64 に入らない指数（無限大を含む）を「整数でない」とみなして Math::DomainError にする
# （C では未定義の動作）。意味論の Spinel モードはこれを対象外にする。
# spinel-bug: reports/2026-12-15-float-pow-neg-inf-exponent.md
inf = 1.0 / 0
[[-1.0, inf], [-2.0, inf], [-0.5, inf], [-2.0, -inf], [-2.0, 1.0e300], [-1.0, 1.0e19]].each do |x, y|
  begin
    p(x ** y)
  rescue StandardError
    puts "error"
  end
end
