# 段階35: each_slice の大きさが正でなければ ArgumentError（CRuby と Spinel で同じ）
[1, 2].each_slice(1) { |sl| p sl }
[1, 2].each_slice(0) { |sl| p sl }
