# クラス自身の inspect があっても、オブジェクトはモジュールの inspect を使う（docs/decisions/2026-12-24-implicit-conversions-2.md）

module M
  def inspect = "m"
end
class K
  include M
  def self.inspect = "class"
end
puts K.new.inspect
