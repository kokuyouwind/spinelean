# BalasRuby の外のところが何か所もあるプログラム。check がまとめて、説明と書き換えの案つきで出す（段階33。段階34 で
# split・<<・even? が BalasRuby に入ったので、まだないメソッド shift・each_char に入れ替えた。段階35 で each_char・upto が入ったので
# step・each_with_object に入れ替えた）
LIMIT = 10

def count_words(text)
  counts = {}
  text.split(" ").each do |w|
    counts[w] = counts.fetch(w, 0) + 1
  end
  counts
end

def fib(n)
  a, b = 0, 1
  n.times { a, b = b, a + b }
  a
end

xs = []
xs << fib(10)
puts xs.shift.even?
1.step(9, 3) { |i| puts i }
[1, 2].each_with_object([]) { |x, acc| print x }
