# 組み込みを開くファイルの instance_eval と、Object の singleton_methods の定義し直し（docs/decisions/2026-12-30-core-reopen-more.md）

class Object
  def singleton_methods = raise(ArgumentError, "no singleton methods on #{self.class}")
end

class Counter
  def initialize = @n = 5
  def twice(x) = x * 2
end

p Counter.new.instance_eval { twice(4) }
p Counter.new.instance_exec(3) { |n| twice(n) + 1 }

begin
  Counter.new.singleton_methods
rescue ArgumentError => e
  puts e.message
end
