# クラスの関数の中で作った Proc の self を nil に替える形。環境に self がないものと区別できないので対象外で止まる
# （docs/decisions/2026-12-24-instance-exec-fixes.md）
class Maker
  def self.make = proc { self }
end

k = Maker.make
p nil.instance_exec(&k)
