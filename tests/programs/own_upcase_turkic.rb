# 自作のクラスの関数 `upcase` に渡した `:turkic` は、そのまま届く
class Shout
  def self.upcase(option) = option
end

p Shout.upcase(:turkic)
