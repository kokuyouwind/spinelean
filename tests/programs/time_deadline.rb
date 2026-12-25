# Time を継承したクラスと、値として渡す Time（docs/decisions/2026-12-25-time-classes.md）

class Deadline < Time
  # その月の最後の1秒
  def self.end_of(year, month)
    after = month == 12 ? utc(year + 1, 1, 1) : utc(year, month + 1, 1)
    at(after - 1).utc
  end

  def days_left(today) = (to_i - today.to_i).div(86_400)
end

def make(klass, seconds) = klass.at(seconds)

p Deadline.end_of(2024, 2).day
p Deadline.end_of(2024, 12).days_left(Time.utc(2024, 12, 1))
p [Time, Deadline].map { |k| make(k, 0).class }
