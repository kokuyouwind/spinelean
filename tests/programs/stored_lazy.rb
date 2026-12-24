# 変数に入れた Enumerator::Lazy（docs/decisions/2026-12-25-small-forms.md）
def odds(xs)
  seen = []
  odd = xs.lazy.select { |x| seen << x; x.odd? }
  p seen
  p odd.first(2), seen
  double = odd.map { |x| x * 2 }
  p double.to_a, double.first
end

def counting(n)
  small = (1..n).lazy.reject(&:even?).take_while { |x| x < 8 }
  p small.to_a, small.map(&:succ).first(2)
end

odds([1, 2, 3, 4, 5])
counting(20)
