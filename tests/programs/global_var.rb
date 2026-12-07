# グローバル変数（docs/decisions/2026-12-07-alias-gvar.md）: どのメソッド・ブロック・クラスからも同じ1つの値を読み書きする。
# 代入の前に読むと nil。仕様の証明は lean/SpinelSem/Specs/GlobalVar.lean
def tick
  $count += 1
end

def total(xs)
  $sum = 0
  xs.each { |x| $sum += x }
  $sum
end

class Logger
  def log(msg)
    $log ||= []
    $log.push(msg)
    $log.size
  end
end

p $unset
$count = 0
tick
tick
p tick
p $count
p total([1, 2, 3, 4])
p $sum
l = Logger.new
l.log("a")
p l.log("b")
p $log
$flag = true
$flag &&= $count > 2
p $flag
$count -= 10
p $count
