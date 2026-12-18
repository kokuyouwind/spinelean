# catch・throw（docs/decisions/2026-12-18-catch-throw-method.md）
r = catch(:done) do
  throw :done, 5
end
puts r
p catch(:a) { |t| t }
p catch(:a) { 10 }
p catch(:a) { throw :a }

# 入れ子の繰り返しから抜ける
def find(xs)
  catch(:found) do
    xs.each do |row|
      row.each do |v|
        throw :found, v if v > 2
      end
    end
    nil
  end
end
p find([[1, 2], [3, 4]])
p find([[1], [2]])

# 途中の rescue（Exception も）では捕まらず、ensure は動く
def risky
  yield
rescue Exception => e
  puts "caught #{e.message}"
  :rescued
end
p(catch(:k) do
  risky { throw :k, 42 }
  0
end)
x = catch(:outer) do
  catch(:inner) do
    begin
      throw :outer, 1
    rescue => e
      p e.message
    ensure
      puts "ensure"
    end
  end
  2
end
p x

# 受け止める catch がなければ UncaughtThrowError（ArgumentError の下）で、rescue で捕まる
begin
  throw :nope, 3
rescue ArgumentError => e
  p e.message
end
def risky2
  yield
rescue => e
  puts "caught2 #{e.message}"
  :rescued2
end
p risky2 { throw :none }

# いちばん内側の同じタグの catch へ。違うタグの catch は通り抜ける
p catch(:a) { catch(:a) { throw :a, 1 }; 2 }
p catch(:a) { catch(:b) { throw :a, 1 }; 2 }

# メソッドの中からの throw
def deep(n)
  throw :out, n if n == 0
  deep(n - 1)
end
p catch(:out) { deep(5) }
def g
  throw :zz, 7
end
p catch(:zz) { g; 1 }

# ブロックの中の catch
total = 0
3.times do |i|
  catch(:skip) do
    throw :skip if i.odd?
    total += 10
  end
end
p total

# catch のブロックの next
p catch(:c) { next 6; 7 }

# ensure の中の throw
v = catch(:e) do
  begin
    1
  ensure
    throw :e, :from_ensure
  end
end
p v
begin
  throw :q, 1
rescue UncaughtThrowError => e
  p e.message
end

# 最後は受け止める catch のない throw でプログラムが終わる
throw :last
