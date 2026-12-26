# to_r は1度だけ呼び、Rational を返したかを確かめる（docs/decisions/2026-12-25-numeric-conversions.md）
class Seven
  def to_r = 7
end

begin
  p Rational(Seven.new)
rescue TypeError => e
  puts e.message
end
begin
  p Rational(Seven.new, 2)
rescue TypeError => e
  puts e.message
end
p Rational(Seven.new, exception: false)

class Third
  def to_r = Rational(1, 3)
end
p Rational(Third.new), Rational(Third.new, 2)
