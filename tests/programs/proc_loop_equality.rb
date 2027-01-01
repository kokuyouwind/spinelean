# 同じ proc { } を、同じ呼び出しの中のくり返しで2回動かして作った Proc の == と eql?、clamp の端が Hash のときの例外
# known-diff: Spinel は、別に作った Proc をいつも等しくないとする（CRuby は、同じ場所を同じ環境で2回動かして作ったものを等しいとする）
def collect(n)
  made = []
  i = 0
  while i < n
    made << proc { i }
    i += 1
  end
  made
end

def keep(&b) = b

a = collect(2)
b = collect(2)
p a[0] == a[1], a[0].eql?(a[1]), a[0] != a[1]
p a[0] == b[0], [a[0], 1] == [a[1], 1], b.index(b[1])

# 書いた場所が違えば、中身が同じでも等しくない
pairs = []
until pairs.size == 4
  pairs << lambda { 1 }
  pairs << lambda { 1 }
end
p pairs.map { |x| pairs.map { |y| x == y } }

# ブロックの呼び出しごとに環境は新しい
each_call = []
2.times do
  j = 0
  while j < 2
    each_call << keep { 1 }
    j += 1
  end
end
p each_call.map { |x| each_call.map { |y| x == y } }

again = []
begin
  again << proc { 1 }
  raise "once more" if again.size < 2
rescue
  retry
end
p again[0] == again[1]

[[{ b: 3 }, -1], [{}, 1..2], [{ b: 3 }, "x"], [-1, { b: 3 }], [nil, {}]].each do |low, high|
  p 3.clamp(low, high)
rescue ArgumentError => e
  puts e.message
end

# `for` の `in` の右は、`for` の外の呼び出しの中で動く
in_for = []
2.times do
  for made in (xs = []; k = 0; while k < 2; xs << proc { 1 }; k += 1; end; xs)
    in_for << made
  end
end
p in_for.map { |x| in_for.map { |y| x == y } }
k = 0
while k < 2
  for made in [proc { 1 }]
    in_for << made
  end
  k += 1
end
p in_for[4] == in_for[5], in_for[0] == in_for[4]
