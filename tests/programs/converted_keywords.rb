# to_str・to_int を持つ値を、キーワード・引数・pack の要素に渡す形
class Name
  def initialize(s) = @s = s

  def to_str
    print "to_str "
    @s
  end
end

class Count
  def initialize(n) = @n = n

  def to_int
    print "to_int "
    @n
  end
end

def try
  p yield
rescue ArgumentError, TypeError => e
  puts "#{e.class}: #{e.message}"
end

try { String.new("ab", capacity: Count.new(10), encoding: Name.new("UTF-8")) }
try { Hash.new(4, capacity: Count.new(8))[:none] }
try { [Count.new(65), 66, Name.new("cd")].pack("CCa3") }
try { [Name.new("x"), Count.new(67)].pack("a2C") }
try { [Count.new("no")].pack("C") }
try { "xxabxx".strip(Name.new("x")) }
try { (+"abab").gsub!(Name.new("a"), Name.new("c")) }
holder = Object.new
holder.instance_variable_set(Name.new("@v"), 5)
try { holder.instance_variable_get(Name.new("@v")) }
