# 別名（M::Other = Hash）を通して定義した new は、Hash.new を置き換える
module M; end
M::Other = Hash
module M
  class Other
    def self.new(&b) = :ok
  end
end
p Hash.new(&->(x) { x })
