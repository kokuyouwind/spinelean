# known-diff: spinel-int64-overflow
# lean-out-of-model: spinel
# 段階18: Range#sum は CRuby では閉じた式。Spinel は範囲を配列にして足すので、あふれる場合は Spinel モードの意味論の対象外
puts (1..100).sum
puts (9223372036854775806..9223372036854775807).sum
