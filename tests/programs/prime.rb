# BalasRuby 段階1の目標プログラム: 素数判定（while とローカル変数の再代入、真偽値を返すメソッド）
def prime?(n)
  if n < 2
    false
  else
    i = 2
    r = true
    while i * i <= n
      if n % i == 0
        r = false
      end
      i = i + 1
    end
    r
  end
end

puts prime?(2)
puts prime?(91)
puts prime?(97)
