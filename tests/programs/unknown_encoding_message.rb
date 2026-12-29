# エンコーディングの名前に変換した値が、知らない名前の形。例外の文面は変換する前の値を見せる
# spinel-bug: reports/2026-12-29-unknown-encoding-message.md
class Name
  def initialize(s) = @s = s

  def to_str
    print "to_str "
    @s
  end

  def to_s = "shown"
end

class Count
  def to_int
    print "to_int "
    3
  end
end

def try
  p yield
rescue ArgumentError, TypeError => e
  puts "#{e.class}: #{e.message}"
end

try { String.new("ab", encoding: Name.new("UTF-8"), capacity: Count.new) }
try { String.new("ab", encoding: Name.new("nope"), capacity: Count.new) }
try { String.new("ab", encoding: Name.new(nil)) }
