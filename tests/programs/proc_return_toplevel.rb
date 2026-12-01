# 段階16: トップレベルで作った proc の return は、メソッドの中で呼んでもプログラムを終える（CRuby と Spinel で同じ。終了ステータス 0）
p = proc { |x| return if x > 1; x }

def run(f, x)
  f.call(x)
  puts "run-after #{x}"
end

run(p, 1)
puts "a"
run(p, 2)
puts "never"
