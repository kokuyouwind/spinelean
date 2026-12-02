# 段階35: each_slice の大きさが負でも ArgumentError（CRuby と Spinel で同じ）
[1, 2].each_slice(-1) { |sl| p sl }
