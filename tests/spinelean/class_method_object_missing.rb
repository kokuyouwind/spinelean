# クラスの関数がないクラスの method(:f) は、引数を評価する前に止まる（docs/decisions/2026-12-24-instance-exec-fixes.md）
class Tagged
  def self.tag(x) = x
end

class Plain
end

begin
  Plain.new.class.method(:tag).call(puts(:arg))
rescue NameError
  puts "no method"
end
