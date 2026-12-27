# known-diff: hash-select-frozen-midway（ブロックが凍結した Hash の組を消すとき、CRuby は FrozenError、Spinel は始めにしか調べないので消す）
# select!・reject! などのブロックが、受け手を凍結する（docs/decisions/2026-12-27-merge-block-mutation.md）
def try(h)
  p yield(h)
rescue => e
  puts "#{e.class}: #{e.message}"
ensure
  p h
end

try({ a: 1, b: 2 }) { |h| h.select! { h.freeze; false } }
try({ a: 1, b: 2 }) { |h| h.keep_if { |k, _| h.freeze; k == :a } }
try({ a: 1, b: 2 }) { |h| h.each { h.reject! { |k, _| h.freeze; k == :a } } }
try({ a: 1, b: 2 }) { |h| h.delete_if { |k, _| h.freeze if k == :b; true } }
