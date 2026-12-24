# くり返しの中で配列を入れ直す
i = 0
all = []
while i < 2
  out = [0, 0]
  2.times { |k| all << Thread.new { out[k] = k + 1 } }
  i += 1
end
all.each(&:join)
p out
