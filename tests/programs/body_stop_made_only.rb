# Struct のクラスを、作るだけの lambda に渡す（docs/decisions/2026-12-30-class-body-stops.md）

S = Struct.new(:v) do
  def initialize(v = 4)
    super
    @seen = 1
  end
end
mk = ->(k, n) { k.new(n) }
s = mk.call(S, 2)
p s.v, s.to_a, S.new.v
