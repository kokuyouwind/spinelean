# 名前を計算して読み書きするインスタンス変数
class Settings
  def initialize(values)
    @fixed = :own
    values.each { |k, v| instance_variable_set("@#{k}", v) }
  end

  def [](k) = instance_variable_get("@#{k}")
  def key?(k) = instance_variable_defined?("@#{k}")
  def title = @title
end

class Narrow < Settings
  def width = @width
end

s = Settings.new({ title: "a", size: 2 })
n = Narrow.new({ width: 3, fixed: nil })
p s.title, s[:size], s[:fixed], s[:width], n.width, n[:fixed], n["title"]
p s.key?(:title), n.key?(:title), n.key?(:fixed), n.key?(:none)

def put(o, i, v) = o.instance_variable_set(:"@slot_#{i}", v)
3.times { |i| put(s, i, i * i) }
p (0..3).map { |i| s.instance_variable_get("@slot_#{i}") }
