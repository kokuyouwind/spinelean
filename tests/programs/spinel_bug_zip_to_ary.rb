# spinel-bug: reports/2027-01-01-zip-to-ary-block.md
# to_ary のある値を渡す、ブロックつきの zip（docs/decisions/2027-01-01-argument-rest-stops.md）
class W
  def to_ary = [7, 8]
end
[1, 2].zip(W.new) { |x, y| p [x, y] }
