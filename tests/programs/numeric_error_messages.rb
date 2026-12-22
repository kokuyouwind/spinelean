# 数と数でない値の計算・比較のエラーのメッセージ（nil・true・Symbol・Float は inspect、ほかはクラスの名前）。
# 比較の相手が Symbol・true のとき（`1 < :a`）は Spinel のメッセージが違うので入れない（docs/decisions/2026-12-22-class-values.md）
def report
  yield
rescue TypeError, ArgumentError => e
  puts "#{e.class}: #{e.message}"
end

report { 1 < nil }
report { 1.5 < nil }
report { 1 < "a" }
report { 1.5 > "a" }
report { :a < nil }
report { "a" < 1 }
report { "a" < nil }
report { "a" < 1.5 }
report { 1 & nil }
report { 1 & 1.5 }
report { 1 | "a" }
report { 1.5.div(nil) }
report { 1.div(nil) }
report { 1.5.remainder(nil) }
report { 1 ** nil }
report { 1.5 ** nil }
report { 1.divmod(nil) }
report { 1.5.divmod(nil) }
report { 1.5.quo(nil) }
report { 7.ceildiv(nil) }
report { 7.modulo(nil) }
report { 1 + :a }
report { 1.5 * true }
report { 1.0 % nil }
