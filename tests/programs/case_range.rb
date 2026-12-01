# case の範囲のパターン（段階11）: a..b と a...b、負の端、Integer のパターンとの混在
def grade(sc)
  case sc
  when 90..100 then "A"
  when 80...90 then "B"
  when 70, 71, 72 then "C-"
  when 0...70 then "D"
  when -5..-1 then "neg"
  else "?"
  end
end
[95, 100, 101, 89, 90, 80, 79, 71, 69, 0, -3, -6].each { |x| puts grade(x) }
def zone(t)
  case t % 24
  when 0...6 then 0
  when 6...12 then 1
  when 12...18 then 2
  else 3
  end
end
puts zone(5) + zone(6) * 10 + zone(17) * 100 + zone(23) * 1000 + zone(-1) * 10000
