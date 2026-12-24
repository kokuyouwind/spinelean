# クラスの値から取った Method。継承した関数も呼ぶ（docs/decisions/2026-12-24-instance-exec-fixes.md）
# spinel-refuses: クラスの値から取った Method の呼び出しは NoMethodError
class Named
  def self.tag(x) = x + 1
end

class Child < Named
end

p Named.new.class.method(:tag).call(1), Child.new.class.method(:tag).call(3)
