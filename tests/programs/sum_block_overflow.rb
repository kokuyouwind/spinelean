# known-diff: spinel-int64-overflow
# ブロックつきの sum が Spinel モードであふれると、あふれたところで止まって RangeError。CRuby モードはあふれない
puts [1, 2].sum { |x| x * 4611686018427387904 }
