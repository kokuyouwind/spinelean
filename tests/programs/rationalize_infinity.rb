# 無限大と NaN の rationalize・to_r の例外の文（引数なしの rationalize は、負の無限大でも Infinity）
def t; p yield; rescue => e; puts "#{e.class}: #{e.message}"; end
i = Float::INFINITY
n = Float::NAN
t { i.rationalize }
t { (-i).rationalize }
t { n.rationalize }
t { (-i).rationalize(0.1) }
t { i.rationalize(0.1) }
t { (-i).to_r }
t { i.to_r }
t { n.to_r }
