# spinelean の Ruby の外のところが何か所もあるプログラム。check がまとめて、説明と書き換えの案つきで出す（段階33。段階34 で
# split・<<・even? が spinelean の Ruby に入ったので、まだないメソッド shift・each_char に入れ替えた。段階35 で each_char・upto が入ったので
# step・each_with_object に入れ替えた。段階38 で定数と多重代入が入ったので、`A::B` の定数・`*` の多重代入・添字への多重代入に入れ替えた。
# 段階78 で shift が入ったので unshift に入れ替えた。段階79 で unshift が入ったので rotate に入れ替えた。
# 段階80 で rotate が入ったので compact に入れ替えた）
LIMIT = Float::INFINITY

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
  first, *rest = [a, b]
  xs = [a, b]
  xs[0], xs[1] = xs[1], xs[0]
  a
end

xs = []
xs << fib(10)
puts xs.compact.size
1.step(9, 3) { |i| puts i }
[1, 2].each_with_object([]) { |x, acc| rand(x) }
