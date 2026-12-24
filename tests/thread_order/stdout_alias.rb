o = $stdout
ts = 2.times.map { |i| Thread.new { o.puts i } }
ts.each(&:join)
