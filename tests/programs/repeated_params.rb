# 2度書いた引数 `|_a, _a|` の値は、1つ目のもの（docs/decisions/2026-12-28-late-calls.md）
def first(_a, _a) = _a
def ends(_a, *, _a) = _a

p first(1, 2), ends(3, 4, 5)
p [[1, 2], [3, 4]].map { |_k, _k| _k }
p ->(_a, _a) { _a += 9 }.call(1, 2)
p [[1, 2]].map { |_n, _n| [3].map { |z| _n + z } }
p [[1, 2, 3]].map { |_, x, _| x }
