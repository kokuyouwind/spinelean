# 組み込みのクラスを継承したクラスのあるファイルの、組み込みの値の例外の文面
class Stack < Array
  def top = last
end

def try
  p yield
rescue TypeError, ArgumentError, NoMethodError => e
  puts "#{e.class}: #{e.message}"
end

try { [1].concat(3) }
try { "a" + [1] }
try { { a: 1 }.merge([1]) }
try { [3, "a"].sort }
try { 1.step(by: 2, to: 7).to_a }
s = Stack.new([1, 2])
p s.top, s.size
