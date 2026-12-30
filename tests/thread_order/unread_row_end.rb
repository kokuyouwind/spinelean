# だれも読まない表への、負の添字の書き込み。ほかのスレッドが先に行を伸ばしたかで、IndexError になるかが変わるので、止まる
# （docs/decisions/2026-12-30-block-and-file-stops.md）
table = Array.new(1) { Array.new(1, 0) }
ts = [-4, 3].map do |j|
  Thread.new(j) do |k|
    table[0][k] = 1
    :stored
  rescue IndexError
    :refused
  end
end
p ts.map(&:value)
