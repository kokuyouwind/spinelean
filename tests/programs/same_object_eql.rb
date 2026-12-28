# 同じ Data のオブジェクトの eql? は中身の eql? を呼ばない。自分を含む配列の puts は、自作の to_s があっても 2回目を [...] と書く
Point = Data.define(:x)
class Item
  def eql?(other)
    puts "asked"
    false
  end
end
a = Point.new(Item.new)
p a.eql?(a)
b = Point.new(1)
p b.eql?(b), b.eql?(Point.new(1)), b.eql?(Point.new(1.0))
