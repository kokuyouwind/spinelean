# known-diff: spinel-int64-overflow
# lean-out-of-model: spinel
# 段階18: ブロックつきの sum が Spinel モードであふれる場合は意味論の対象外（Spinel はあふれたところで止まり後のブロックを呼ばないが、
# 意味論はブロックを全部呼んでから足す）。CRuby モードはあふれない
puts [1, 2].sum { |x| x * 4611686018427387904 }
