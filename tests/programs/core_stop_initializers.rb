# 開いた String・Array の initialize に、splat で引数を渡す
class String
  def initialize(*) = nil
end
class Array
  def initialize(*) = nil
end
class One
  def to_a = ["x"]
end
p String.new(*One.new), String.new, Array.new(*[1, 2]), Array.new(3)
