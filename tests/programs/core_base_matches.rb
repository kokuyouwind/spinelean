# Array を継承したクラスが [] を定義し直しても、String の x[/正規表現/] は、呼んだメソッドの $1 を変える（docs/decisions/2026-12-28-keyword-forms.md）
class Stack < Array
  def [](i) = i == :top ? last : super(i)
end
p Stack.new([1, 2])[:top]
def width(line)
  "seed" =~ /s(.)/
  value = line[/=(\d+)/]
  [value, $1]
end
p width("w=10px"), width("none")
def w2(line) = ("seed" =~ /s(.)/; v = line&.slice(/=(\d+)/); [v, $1])
p w2("a=4"), w2(nil), Stack.new([5])[0]
def w3(line, r) = ("seed" =~ /s(.)/; v = line&.[](r); [v, $1])
p w3("a=4", /a/), w3(nil, 1)
