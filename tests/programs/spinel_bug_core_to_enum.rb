# spinel-bug: reports/2026-12-30-to-enum-in-reopened-array.md
# 開き直した Array の中の、受け手のない to_enum（docs/decisions/2026-12-30-file-thread-block-stops.md）
class Array
  def pairs = to_enum(:each_slice, 2)
end
p [1, 2, 3].pairs.to_a
