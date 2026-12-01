# 段階17: Hash#fetch でキーがないと KeyError（CRuby も Spinel も同じ）
h = {1 => 2}
puts h.fetch(1)
puts h.fetch(5)
