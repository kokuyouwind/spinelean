# クラスの値から、[] で Struct と Data を作る（docs/decisions/2026-12-25-class-value-calls.md）
Rect = Struct.new(:width, :height)
Tile = Data.define(:width, :height)

def turned_width(shape, width, height)
  made = shape[width, height]
  turned = shape[made.height, made.width]
  turned.width
end

[Rect, Tile].each { |shape| puts turned_width(shape, 3, 4) }
p turned_width(Tile, 5, 8)
