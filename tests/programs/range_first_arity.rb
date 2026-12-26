# 引数の数が違うときの文: Range の first・last は 1、Array は 0..1
def try
  yield
rescue ArgumentError => e
  puts e.message
end
try { (1..4).method(:first).call(6, 3) }
try { (1..4).method(:last).call(1, 2) }
try { [1].method(:first).call(1, 2) }
try { [1].method(:last).call(1, 2, 3) }
