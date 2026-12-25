# 出力や例外のある Enumerator.new を、next・feed で続きから1つずつ進める
def log_lines(lines)
  Enumerator.new do |y|
    puts "open"
    begin
      lines.each do |line|
        puts "read #{line}"
        y << line
      end
    ensure
      puts "close"
    end
    lines.size
  end
end

e = log_lines(["a", "b"])
p e.next
p e.peek
p e.next
begin
  e.next
rescue StopIteration => stop
  p stop.result
end
e.rewind
p e.next

p log_lines(["x", "y"]).first
p(log_lines(["x"]).each { |line| puts line })
p [1, 2].zip(log_lines(["q", "r", "s"]))

# y.yield の値は、ブロックの値
doubled = Enumerator.new do |y|
  got = y.yield(1)
  p [:got, got]
  got = y.yield(2)
  p [:got, got]
  :over
end
p(doubled.each { |x| x * 10 })

# 2つの値を渡す
pairs = Enumerator.new do |y|
  puts "pairs"
  y.yield(1, 2)
  y.yield(3, 4)
end
p pairs.to_a
p pairs.map { |a, b| a + b }
p pairs.next
