# 同じ Array を、書き換えて2回 Hash のキーにする形は意味論の対象外
# （組をキーで見分けられないので、CRuby と違う値を返さないようにする）
h = { 0 => 0 }
k = [1]
h[k] = 10
k[0] = 2
puts h.size
h[k] = 20
puts h.size
