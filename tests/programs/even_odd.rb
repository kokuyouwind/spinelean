# BalasRuby 段階1の目標プログラム: 相互再帰の偶奇判定（複数のメソッド）
def even?(n)
  if n == 0
    true
  else
    odd?(n - 1)
  end
end

def odd?(n)
  if n == 0
    false
  else
    even?(n - 1)
  end
end

puts even?(10)
puts odd?(10)
puts odd?(7)
