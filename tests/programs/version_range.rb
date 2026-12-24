# 端がオブジェクト・Symbol・中身を書き換える String の Range。
class Version
  include Comparable
  attr_reader :number

  def initialize(number) = @number = number
  def <=>(other) = number <=> other.number
  def succ = Version.new(number + 1)
  def inspect = "v#{number}"
end

def supported?(version, low, high) = (low..high).cover?(version)

low = Version.new(2)
high = Version.new(5)
p supported?(Version.new(3), low, high), supported?(high, low, high), supported?(Version.new(6), low, high)
p (low..high).to_a, (low...high).map(&:number)
p (low..), (low..high).max, Version.new(9).clamp(low..high)

label = +"a"
label << "x"
p (label.."bb").first(3)

p (:low..:new).cover?(:mid), (:low..:new).cover?(:old)
