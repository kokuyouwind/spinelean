# BalasRuby 段階10の目標プログラム: &&・||・!・複合代入・case/when（docs/decisions/2026-12-01-logic-case.md）

# うるう年（&& と || の短絡評価）
def leap?(y)
  (y % 4 == 0 && y % 100 != 0) || y % 400 == 0
end

# 平年（!）
def common_year?(y)
  !leap?(y)
end

# 月の日数（case/when に Integer のパターンを並べる）
def days_in_month(y, m)
  case m
  when 1, 3, 5, 7, 8, 10, 12 then 31
  when 4, 6, 9, 11 then 30
  when 2
    if leap?(y) then 29 else 28 end
  else
    0
  end
end

# その年の1月1日から数えて何日目か（while と +=）
def day_of_year(y, m, d)
  n = d
  i = 1
  while i < m
    n += days_in_month(y, i)
    i += 1
  end
  n
end

# 文字列の中の母音の数（case/when に String のパターン）
def count_vowels(s)
  n = 0
  i = 0
  while i < s.length
    case s[i]
    when "a", "e", "i", "o", "u" then n += 1
    end
    i += 1
  end
  n
end

puts leap?(2024)
puts leap?(1900)
puts leap?(2000)
puts common_year?(2027)
puts days_in_month(2027, 4)
puts days_in_month(2028, 2)
puts days_in_month(2027, 13)
puts day_of_year(2027, 4, 14)
puts day_of_year(2028, 12, 31)
puts count_vowels("balasruby")
puts count_vowels("rhythm")
