# BalasRuby の外のところが何か所もあるプログラム。check がまとめて、説明と書き換えの案つきで出す（段階33）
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
puts xs.first.even?
1.upto(3) { |i| print i }
