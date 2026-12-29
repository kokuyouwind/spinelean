# BasicObject を継承したクラスの、値を1つも作らないもの。計算した名前の send の受け手にはならない
class Unused < BasicObject
  def go = 1
end

class Runner
  def table = [:succ, :size]
  def run(o, i) = o.send(table[i])
end

p Runner.new.run(5, 0), Runner.new.run("ab", 1)
