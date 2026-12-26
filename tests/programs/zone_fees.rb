# 値にしたクラスの定数 `zone::BASE`、本体の多重代入の定数、どこにもない定数（docs/decisions/2026-12-27-class-bodies.md）。
# 送料は、地域のクラスを渡して、そのクラスの定数から計算する。
class Zone
  BASE, PER_KG = 500, 120
end

# 1キロあたりの値段は、上のクラスのもの
class Island < Zone
  BASE = 900
end

class Abroad
  BASE = 2000
end

def base(zone) = zone::BASE
def per_kilo(zone) = zone::PER_KG

p base(Zone) + per_kilo(Zone) * 3
p base(Island) + per_kilo(Island) * 3

begin
  p per_kilo(Abroad)
rescue NameError => e
  puts e.message
end

begin
  p Express::BASE
rescue NameError => e
  puts e.message
end
