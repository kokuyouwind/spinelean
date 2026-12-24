# スレッドが書く引数を、作った側も書き換える
ts = 3.times.map { |n| t = Thread.new { n += 1; n }; n += 5; t }
p ts.map(&:value)
