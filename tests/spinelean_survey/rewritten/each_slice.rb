# each_slice.rb の書き換え（段階35）: 配列の each_slice は spinelean の Ruby に入った。Range の each_slice と each_with_object はまだないので、
# Range は配列に集めてから、each_with_object は外の変数で書く
xs = []
(1..10).each { |i| xs << i }
xs.each_slice(3) { |s| p s }
puts (1..5).map { |x| x * x }.sum
acc = []
[1, 2, 3].each { |x| acc << x * 2 }
puts acc.inspect
