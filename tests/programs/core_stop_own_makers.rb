# 置き換えた Enumerator.new。組み込みが Enumerator を作るときは呼ばれない
class Enumerator
  def self.new
    a = []
    yield a
    a
  end
end
p Enumerator.new { |y| y << 1 }, Enumerator.new { |y| y.<<(k: 1) }, [3].each_with_index.to_a
