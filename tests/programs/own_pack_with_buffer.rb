# 自作の pack があるファイルの、buffer: のある pack
class Box
  def pack(f, buffer: nil) = [f, buffer]
end

[[65], Box.new].each { |x| p x.pack("C", buffer: +"q") }
p [66, 67].pack("C*", buffer: +"q"), Box.new.pack("C")
