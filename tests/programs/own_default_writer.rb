# 自分で定義した `default=` は、Hash の既定値の代入と取り違えない（名前を文字列のシンボルや次の行に書いた形）
class Quoted
  attr_accessor :"default"
end

class NextLine
  attr_accessor(
    :default
  )
end

q = Quoted.new
q.default = "a"
p q.default
n = NextLine.new
n.default = "b"
p n.default
