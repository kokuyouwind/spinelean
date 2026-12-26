# 上のクラスから、下のクラスだけが定義する `run` を呼ぶ（harness/runners.rb にもある、ふつうの名前）
class Base
  def go = [run(1), run(1, 2)]
end

class Left < Base
  def run(a, *rest) = [:left, a, rest]
end

class Right < Base
  def run(a, *rest) = [:right, a, rest]
end

p Left.new.go, Right.new.go
