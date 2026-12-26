# Float の丸めの桁数を Float で渡すと、0 の方向に切り捨てた桁数で丸める。結果が int64 に収まらなくても、正確な値になる
[1.0e+20, -1.0e+20, 9.3e18, 1.5, -2.5].each do |x|
  p x.ceil(0.5), x.floor(0.5), x.round(0.5), x.truncate(0.5)
  p x.ceil(-0.5), x.floor(-0.0), x.round(-0.5), x.truncate(0.9)
end
[0.0 / 0.0, 1.0 / 0.0].each do |x|
  begin
    p x.floor(0.5)
  rescue FloatDomainError => e
    puts e.message
  end
end
