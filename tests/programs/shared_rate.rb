# トップレベルの define_method は、外側の変数を分け合い、どの値からも呼べる（docs/decisions/2026-12-25-plain-forms.md）
rate = 10
define_method(:discounted) { |yen| yen - yen * rate / 100 }
define_method(:raise_rate) { |n| rate += n }

p discounted(1000)
p raise_rate(15)
p discounted(1000)
p "stand".discounted(480)
rate = 0
p [100, 250].map { |yen| discounted(yen) }
