# BalasRuby 段階1の目標プログラム: コラッツの手数（引数への再代入を含む while）
def collatz_steps(n)
  steps = 0
  while n != 1
    if n % 2 == 0
      n = n / 2
    else
      n = 3 * n + 1
    end
    steps = steps + 1
  end
  steps
end

puts collatz_steps(1)
puts collatz_steps(6)
puts collatz_steps(27)
