# 段階49: 書式の指示子より引数が少ないと ArgumentError（それまでの出力は残る）
puts format("%d", 1)
print "before "
puts format("%d-%d", 1)
