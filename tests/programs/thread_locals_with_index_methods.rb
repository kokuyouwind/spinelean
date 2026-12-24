# `[]`・`[]=` を自作したクラスと、Thread のローカル変数を一緒に使う（補助のメソッドの名前が重なっていた）
class Rec
  def []=(name, value)
    puts "set #{name}"
  end
  def [](name) = "got #{name}"
end
t = Thread.new { Thread.current[:a] = 1; 1 }
t.join
t[:answer] = 42
p t[:answer]
p t[:a]
r = Rec.new
r[:x] = 3
puts r[:x]
