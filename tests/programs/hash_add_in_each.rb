# 段階17: each の間に新しいキーを足すと RuntimeError（CRuby も Spinel も同じ。意味論は each の数を Hash に持たせる）
h = {1 => 2, 3 => 4}
h.each { |k, v| h[k + 10] = v if k == 3 }
puts h.size
