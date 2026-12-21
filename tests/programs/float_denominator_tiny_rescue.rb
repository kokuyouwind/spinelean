# 約分した分母が 2^63 以上になる小さな Float の denominator を rescue する（3e1072e301 の Spinel と意味論の Spinel モードは RangeError）。
# known-diff: float-rational-int64
# docs/decisions/2026-12-21-semantics-follow-spinel.md
[5.0e-324, 1.0e-19, 1.0e-5, 2.0**-62, 2.0**-63, 0.1].each do |x|
  begin
    p x.denominator
  rescue RangeError
    puts "RangeError"
  end
end
