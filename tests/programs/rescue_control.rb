# rescue・ensure と next・break・return・yield（段階39）
def each_twice
  yield 1
  yield 2
  "done"
end

def find_two
  each_twice do |i|
    begin
      return i * 10 if i == 2
    ensure
      puts "ensure #{i}"
    end
  end
end

puts find_two

r = [1, 2, 3, 4].map do |i|
  begin
    next 0 if i.even?
    i
  ensure
    puts "map #{i}"
  end
end
puts r.join(" ")

v = [1, 2, 3].each do |i|
  begin
    break i * 100 if i == 2
  ensure
    puts "each #{i}"
  end
end
puts v

i = 0
while i < 5
  begin
    i += 1
    next if i == 2
    raise "odd #{i}" if i.odd?
    puts "even #{i}"
  rescue => e
    puts e.message
  ensure
    puts "tick #{i}"
  end
end

def thrower
  a = 1
  each_twice do |x|
    a = x
    raise ArgumentError, "from block #{x}"
  end
rescue ArgumentError => e
  "#{e.message} a=#{a}"
end
puts thrower

def messages
  out = []
  begin
    "a" + 1
  rescue TypeError => e
    out << e.message
  end
  begin
    1 + "a"
  rescue TypeError => e
    out << e.message
  end
  begin
    1 < "a"
  rescue ArgumentError => e
    out << e.message
  end
  out
end
puts messages

def nested
  begin
    begin
      raise KeyError, "inner"
    rescue IndexError => e
      raise TypeError, "outer from #{e.message}"
    ensure
      puts "inner ensure"
    end
  rescue TypeError => e
    puts e.message
  ensure
    puts "outer ensure"
  end
end
nested

p(begin
  raise "x"
rescue
  :rescued
end)
