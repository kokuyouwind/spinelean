# spinel-refuses: 組み込みのクラスに足した == の中の super
# Integer の == を定義し直して super で呼ぶ（docs/decisions/2026-12-30-core-and-conversion-stops.md）

class Integer
  def ==(o) = o.is_a?(Symbol) ? true : super
end
p 1 == 1, 1 == 2, 1 == :any
