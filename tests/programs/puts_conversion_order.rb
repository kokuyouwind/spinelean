# puts は、値を1つずつ文字列にして書く（docs/decisions/2026-12-28-object-methods.md）。inspect の中の出力は、前の値のあとに出る
class Array
  def inspect
    puts "inspect of #{size}"
    "A#{size}"
  end
end

puts [1, 2], { a: [3] }

module Named; end
same = Named
p same.name.equal?(Named.name)
