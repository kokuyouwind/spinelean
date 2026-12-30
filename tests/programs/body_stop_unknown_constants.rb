# どのクラスも持たない定数を、クラスの値から読む（docs/decisions/2026-12-30-class-body-stops.md）

class K
  NM = 7
end

def read(k) = k::Nope
def nm(k) = k::NM

p nm(K)
[K, String].each do |k|
  read(k)
rescue NameError => e
  puts e.message
end
