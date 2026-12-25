# 引数の数が合わない、組み込みのメソッドの呼び出し（docs/decisions/2026-12-25-keyword-calls.md）
def attempt
  yield
rescue ArgumentError => e
  puts "#{e.class}: #{e.message}"
end

def base(x, n)
  x.to_s(n)
rescue ArgumentError => e
  e.message
end

def note(v)
  puts "note #{v}"
  v
end

values = [255, "ff", nil, :a, 1.5, [1], { a: 1 }]
values.each { |v| puts base(v, 16) }

attempt { [1, 2].size(1) }
attempt { "ab".upcase.length(note(1), note(2)) }
attempt { { a: 1 }.fetch }
attempt { [1].fetch }
attempt { nil.nil?(1) }
attempt { "a".sub }
attempt { [3].index(1, 2) }
attempt { 7.succ(note(3)) }
attempt { (1..3).to_a.push(4).reverse(1) }
x = 1
attempt { [1].insert(0, x, (x = 5)).empty?(x) }
p x
