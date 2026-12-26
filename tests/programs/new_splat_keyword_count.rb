# new に `*xs` で多すぎる引数を渡したときの given。キーワードを受け取るクラスでは、キーワードを数えない
def string_with(*xs) = String.new(*xs, capacity: 3)

def hash_with(*xs) = Hash.new(*xs, capacity: 3)

def report
  yield
  puts "ok"
rescue ArgumentError => e
  puts e.message
end

[["a", "b"], ["a", "b", "c"]].each do |xs|
  report { string_with(*xs) }
  report { hash_with(*xs) }
end
report { string_with("a") }
