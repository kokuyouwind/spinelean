# クラスの値とモジュールの値から new や、ないメソッドを呼ぶ（docs/decisions/2026-12-30-class-body-stops.md）

module Tool
  def self.f = :tool
end

class ToolBox
  def hi = :hi
end

ks = [ToolBox, Tool]
p ks[0].new.hi, ks[1].f
ks.each do |k|
  k.nope
rescue NoMethodError => e
  puts e.message
end
p ToolBox < Object, Array.include?(Enumerable)
