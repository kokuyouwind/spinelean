# オブジェクトが Object から継ぐ to_s・inspect・dup・eql? と、名前だけの呼び出し（docs/decisions/2026-12-28-object-methods.md）。
# 番地は動かすたびに変わるので、番地によらない形で使う
class Box
  attr_accessor :item

  def initialize(item) = @item = item
end

class Crate < Box
  def initialize(item)
    super
    @count = 2
  end
end

module Yard
  class Bin
  end
end

box = Box.new([1, "a"])
puts box.to_s.sub(/0x\h+/, "ADDR")
puts Crate.new(:k).inspect.gsub(/0x\h+/, "ADDR")
puts Yard::Bin.new.to_s.start_with?("#<Yard::Bin:0x")
p box.to_s == box.to_s, box.to_s == Box.new(1).to_s
p box.eql?(box), box.eql?(box.dup), box === box, (box <=> box), (box <=> 3)

copy = box.dup
copy.item = nil
p box.item, copy.item
p copy.instance_variables, Crate.new(1).clone.instance_variables

begin
  box.missing
rescue NoMethodError => e
  puts e.message
end

bin = Yard::Bin
p bin.name.equal?(Yard::Bin.name), bin.name.frozen?
