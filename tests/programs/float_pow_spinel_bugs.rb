# 負の Float の、無限大や int64 に入らない大きな整数の指数（docs/decisions/2026-12-15-float-pow.md）。
# CRuby は C の pow の値（(-1.0) ** inf は 1.0、(-2.0) ** inf は Infinity）。2026.10.25 の Spinel の sp_float_pow は、指数が整数かどうかを
# (long long) に変換して比べていたので、int64 に入らない指数を「整数でない」とみなして Math::DomainError にしていた。
# 3e1072e301 の Spinel は y != round(y) で比べるので CRuby と同じ値になり、意味論の Spinel モードも合わせた（docs/decisions/2026-12-21-semantics-follow-spinel.md）。
inf = 1.0 / 0
[[-1.0, inf], [-2.0, inf], [-0.5, inf], [-2.0, -inf], [-2.0, 1.0e300], [-1.0, 1.0e19]].each do |x, y|
  begin
    p(x ** y)
  rescue StandardError
    puts "error"
  end
end
