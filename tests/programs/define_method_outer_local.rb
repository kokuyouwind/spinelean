# spinel-bug: reports/2026-12-24-define-method-pair-outer-local.md
# 引数2つの each の中の define_method が、クラスの本体のローカル変数を読む形
class Offset
  low = 2
  [[:one, 1], [:two, 2]].each { |n, v| define_method(n) { v + low } }
end

p Offset.new.one, Offset.new.two
