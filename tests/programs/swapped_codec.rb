# 値として渡すモジュール。暗号の方式をモジュールで渡し、同じ手順で掛けて戻す
module ShiftCodec
  def self.encode(n, key) = n + key
  def self.decode(n, key) = n - key
end

module MirrorCodec
  def self.encode(n, key) = key - n
  def self.decode(n, key) = key - n
end

def round_trip(codec, n, key)
  codec.decode(codec.encode(n, key), key)
end

[ShiftCodec, MirrorCodec].each do |codec|
  puts "#{codec} #{codec.class} #{codec.encode(5, 3)} #{round_trip(codec, 5, 3)}"
end

chosen = ARGV.empty? ? MirrorCodec : ShiftCodec
puts chosen == MirrorCodec
puts [1, "a", :b, nil].grep(Comparable).size
