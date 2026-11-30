# 段階6（Float）: NaN を Integer にすると FloatDomainError（CRuby・Spinel とも）
puts 1.5.to_i
nan = 0.0 / 0.0
puts nan.to_i
