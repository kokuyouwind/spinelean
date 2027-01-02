# モジュールの中の Hash が、new を持つ別のクラスを指す
class Other
  def self.new(&b) = :ok
end
module M
  Hash = Other
  p Hash.new(&->(x) { x })
end
