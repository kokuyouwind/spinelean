# 動く時・場所・まわりの定義で答えの変わる、クラスの木と組み込みのモジュールの呼び出し（docs/decisions/2026-12-28-core-calls-review.md）
def mixed? = Object.include?(N)

begin
  p mixed?
rescue NameError => e
  puts e.message
end

module M; end
class A; include M; end
class B < A; end
p A.ancestors.first(2)
module N; end
class A; include N; end
p A.ancestors.first(3), B.ancestors.size, mixed?

p B.superclass, A.superclass

puts = 5
Kernel.puts -1
Kernel.puts [1], puts
END { p A.ancestors.first(2), A.include?(N) }
