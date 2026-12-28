# spinel-bug: reports/2026-12-28-hash-new-lambda-arity.md
# 引数を2つ受け取れない lambda は、Hash の既定値を作るブロックにできない
begin
  Hash.new(&lambda { |a, &q| a })
rescue TypeError => e
  puts e.message
end
k = ->(a, b, c) { a }
begin
  Hash.new(&k)
rescue TypeError => e
  puts e.message
end
h = Hash.new(&->(hash, key) { hash[key] = key.to_s })
p h[:x], h
