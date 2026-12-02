# 段階41: rescue の else と retry（docs/decisions/2026-12-02-struct-retry.md）
def attempt(n)
  tries = 0
  begin
    tries += 1
    raise ArgumentError, "try #{tries}" if tries < n
    puts "ok after #{tries}"
  rescue ArgumentError => e
    puts "caught #{e.message}"
    retry
  else
    puts "else"
  ensure
    puts "ensure"
  end
  tries
end

puts attempt(1)
puts attempt(3)

def parse(x)
  begin
    10 / x
  rescue ZeroDivisionError
    -1
  else
    100
  end
end

puts parse(2)
puts parse(0)

def give_up(limit)
  count = 0
  begin
    count += 1
    raise "fail #{count}"
  rescue => e
    if count < limit
      retry
    end
    e.message
  end
end

puts give_up(4)

def else_raises
  begin
    1
  rescue
    puts "not here"
  else
    raise "from else"
  end
rescue => e
  "outer: " + e.message
end

puts else_raises

def nested(n)
  outer = 0
  begin
    outer += 1
    begin
      raise "inner" if outer < n
      "done #{outer}"
    rescue => e
      raise "again" if outer < n
      "never"
    end
  rescue
    retry
  end
end

puts nested(3)

x = begin
  [1, 2].sum
rescue
  0
else
  42
end
puts x

i = 0
begin
  i += 1
  raise "loop" if i < 5
rescue
  while i < 3
    i += 1
  end
  retry
end
puts i
