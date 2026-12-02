# raise・rescue・ensure（段階39。docs/decisions/2026-12-02-raise-rescue-defaults.md）
def check_positive(n)
  raise ArgumentError, "not positive: #{n}" if n <= 0
  n
end

def safe_div(a, b)
  a / b
rescue ZeroDivisionError => e
  puts "rescued: #{e.message}"
  0
end

def kinds(x)
  begin
    if x == 0
      raise "plain"
    elsif x == 1
      raise TypeError
    elsif x == 2
      raise IndexError.new("idx")
    elsif x == 3
      raise KeyError, "key"
    else
      check_positive(-x)
    end
  rescue TypeError, KeyError => e
    "type or key: #{e.message}"
  rescue IndexError => e
    "index: #{e.message}"
  rescue => e
    "standard: #{e.message}"
  end
end

def with_ensure(x)
  log = []
  begin
    log << "body"
    raise "boom" if x
    log << "after"
  rescue
    log << "rescue"
  ensure
    log << "ensure"
  end
  log.join(",")
end

def ensure_return
  begin
    return 1
  ensure
    puts "ensure runs on return"
  end
end

def reraise
  begin
    raise ArgumentError, "inner"
  rescue => e
    raise e
  end
end

puts check_positive(3)
puts safe_div(10, 2)
puts safe_div(1, 0)
puts kinds(0)
puts kinds(1)
puts kinds(2)
puts kinds(3)
puts kinds(4)
puts with_ensure(true)
puts with_ensure(false)
puts ensure_return

begin
  reraise
rescue ArgumentError => e
  puts "again: #{e.message}"
end

x = (1 / 0 rescue -1)
puts x

# 例外で抜けたメソッドの変数は、呼び出した側の変数を変えない
y = 5
begin
  check_positive(-1)
rescue ArgumentError
  puts y
end

# ブロックの中の rescue と、ブロックから出る例外
total = 0
[1, 0, 2].each do |d|
  total += 10 / d
rescue ZeroDivisionError
  total += 100
end
puts total

begin
  [1, 2, 3].each { |i| raise "stop at #{i}" if i == 2 }
rescue => e
  puts e.message
end

r = begin
  raise IndexError, "outside"
rescue KeyError
  "key"
rescue IndexError => e
  e.message
end
puts r

h = { 1 => 2 }
begin
  h.fetch(3)
rescue KeyError => e
  puts e.message
end

def deep(n)
  raise RangeError, "bottom" if n == 0
  deep(n - 1)
ensure
  puts "leave #{n}"
end

begin
  deep(2)
rescue RangeError => e
  puts e.message
end
