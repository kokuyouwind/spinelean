# クラス自身が定義した name・to_s・inspect（docs/decisions/2026-12-27-reflection-calls.md）
puts [3, 1].sort.map(&:to_s).join("-")

class Store
  def self.name = "store"
  def self.to_s = "Store of #{name}"
end

class Child < Store
  def self.inspect = "<child>"
end

class Plain; end

puts Store, Child, Plain
[Store, Child, Plain].each { |k| puts "#{k.name}: #{k}" }
p [Child, { Child => Plain }]
puts [Store, [Child]].join("-")
p [Store, Child, Plain].map(&:name)

class Counter
  @label = "counter"

  def self.to_s
    "#{@label} (#{
      name.size
    })"
  end
end

puts Counter, "a#{
  Counter
}b"
