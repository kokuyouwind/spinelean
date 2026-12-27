# 組み込みのクラスの関数・定数・private のメソッド（docs/decisions/2026-12-27-core-reopen-forms.md）
class Array
  def self.new(*a) = [:made, a]
end

class Hash
  LIMIT = 3

  def self.limit = [LIMIT, Hash::LIMIT]
end

class Integer
  def shown = [secret, self]

  private

  def secret = :hidden
end

p Array.new(2), Hash.limit, Hash::LIMIT, [0] * 2
p 5.shown, [1, "a"].map { |x| x.shown rescue :none }
begin
  5.secret
rescue NoMethodError => e
  puts e.message
end
