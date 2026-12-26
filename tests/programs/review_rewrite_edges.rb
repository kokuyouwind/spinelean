# 書き換えが取りこぼしていた形: `$` や `[` で始まる `*x`、引数のない attr_writer、自作の unpack の offset:
$xs = [1, 2, 3]
class C
  attr_accessor :a, :b
  attr_writer
  def m(*a) = a
  def set = (@b = 1; @a = 2)
end
p C.new.m(*$xs.each_slice(2))
p C.new.m(*[1, 2, 3].each_slice(2))
x = C.new
x.set
p x.instance_variables

class Decoder
  def self.unpack(f, offset: 0) = offset
end
d = Decoder
p d.unpack("C", offset: 1)
