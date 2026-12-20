# Time#to_r と、秒の端数のある Time#subsec（Rational。docs/decisions/2026-12-20-array-keys.md）
t = Time.at(5, 250, :millisecond).utc
p t.to_r
p t.subsec
u = Time.at(-5, 250, :millisecond).utc
p u.to_r
p u.subsec
p Time.at(3).utc.subsec
p Time.at(0).utc.to_r
