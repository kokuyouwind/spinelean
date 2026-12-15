# String の配列のブロックつき combination・permutation・repeated_combination・repeated_permutation で CRuby と Spinel が違う形
# （意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-15-array-comb-string-block.md
# CRuby は要素の組の新しい配列をブロックに渡す。Spinel は要素が String の配列のときだけ、ブロックつきの呼び出しが
# 実行時に NoMethodError（undefined method 'repeated_permutation' for an instance of Array）になる
# （Integer・Float・Symbol・配列の要素なら動く。ブロックなしの to_a も動く。docs/decisions/2026-12-15-array-cycle-combination.md）
r = []
["a", "b"].combination(2) { |c| r << c }
["a", "b"].permutation(2) { |c| r << c }
["a", "b"].repeated_combination(2) { |c| r << c }
["a", "b"].repeated_permutation(2) { |c| r << c }
p r
