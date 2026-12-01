# spinel-bug: reports/2026-12-01-proc-arg-yield-poly.md
# 段階17: 別のメソッドに渡した proc の引数は Spinel では型が決まらない（sp_RbVal）。それを yield するメソッドに渡すと、
# Spinel の生成した C がコンパイルできない（yield の結果で割った値を Integer として扱うため）。
# 段階16 のランダム差分テスト（シード 42、--procs、30 番）で見つけたものを縮めた。CRuby と Lean の両モードは 6、12 を出す。
def div(x)
  12 / yield(x)
end

def run(f)
  f.call(5)
end

puts div(3) { |y| y - 1 }
puts run(proc { |y| div(y) { |z| 1 } })
