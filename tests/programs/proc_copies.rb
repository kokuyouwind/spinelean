# Proc の写しは、別のオブジェクトで、もとの Proc と == になる。呼ぶと、同じ変数を読み書きする
total = 0
add = proc { |x| total += (x || 0) }
copy = add.dup
again = copy.clone
same = add
p copy.equal?(add), again.equal?(copy), same.equal?(add)
p copy == add, again.eql?(add), add == proc { |x| x }
copy.call(3)
again.call(4)
add.call
p total
double = lambda { |a| a * 2 }
p double.dup.lambda?, double.clone.call(21), double.dup.equal?(double)
