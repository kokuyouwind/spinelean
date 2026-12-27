# 引数の合わせ方の違う Proc を配列に入れるファイルでも、find に渡した Proc は引数なしで呼ばれる（docs/decisions/2026-12-28-core-calls-review.md）
p [1, 2, 3].find(-> { :none }) { |x| x > 5 }

def try
  p yield
rescue ArgumentError => e
  puts "#{e.class}: #{e.message}"
end

add = lambda { |x, y, &b| b ? b.call(x + y) : x + y }
try { add.call(1, 2) { |v| -v } }
try { add.call(1) { 0 } }
p [add].map { |f| f.call(3, 4) }
