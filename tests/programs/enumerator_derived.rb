# Enumerator から作った Enumerator を、続きから1つずつ進める（docs/decisions/2026-12-25-enumerator-derived.md）
def lines
  Enumerator.new do |y|
    puts "open"
    reply = y.yield("a")
    puts "got #{reply.inspect}"
    y << "b" << "c"
    :closed
  end
end

numbered = lines.with_index(1)
p numbered.next
numbered.feed(:ok)
p numbered.next, numbered.peek
numbered.rewind
p numbered.next

pairs = lines.each_slice(2)
p pairs.next, pairs.next
begin
  pairs.next
rescue StopIteration => e
  puts e.message
end

naturals = Enumerator.new { |y| n = 0; loop { y << (n += 1) } }
windows = naturals.each_cons(3)
p windows.next, windows.next, windows.first(2)

turns = lines.cycle
p Array.new(5) { turns.next }
