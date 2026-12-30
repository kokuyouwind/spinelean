# クラスの中から、後に書いた def を変数のように呼ぶ。文字列 "*" や同じ名前の記号は、メソッドを作らない
# （docs/decisions/2026-12-30-reopen-and-conversion-stops.md）

class Bill
  def sum = base
end

class Tag
  def initialize = @text = "t"
  def mark = @text += "*"
end

def try
  p yield
rescue NameError => e
  puts "#{e.class}: #{e.message.split(" for ")[0]}"
end

try { Bill.new.sum }
def base = 5
try { Bill.new.sum }
puts Tag.new.mark
p [:base, "base"].index("base")
