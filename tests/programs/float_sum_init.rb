# known-diff: spinel-array-sum-float-init
# lean-out-of-model: spinel
# Array#sum(0.0) は CRuby では補正なし、Spinel では補正つき（reports/2026-12-01-array-sum-float-init.md）
# 段階20: 配列の sum に Float の初期値を渡すと、CRuby の rb_ary_sum は補正せずに + で足す（Enumerable#sum は補正する）
puts [0.1, 0.2, 0.3].sum(0.0)
puts [1e100, 1.0, -1e100].sum(0.0)
puts [1, 2, 3].sum(0.0) { |x| x * 0.1 }
