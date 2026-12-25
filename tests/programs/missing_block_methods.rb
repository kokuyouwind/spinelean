# 組み込みのクラスにないメソッドをブロックつきで呼ぶと NoMethodError（docs/decisions/2026-12-24-rational-operands.md）
def try
  yield
  puts "ok"
rescue NoMethodError => e
  puts e.message
end

n = nil
try { n.each { |x| x } }
try { n.map { |x| x } }
try { n.each_char { |x| x } }
try { { a: 1 }.map! { |x| x } }
try { { a: 1 }.uniq! { |x| x } }
try { 5.map { |x| x } }
try { :a.each_with_index { |x, i| x } }
