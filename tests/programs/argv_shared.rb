# ARGV・::ARGV・$* はどれも同じ1つの配列（docs/decisions/2026-12-23-argv-empty.md）
def take
  ARGV.shift
end

def total(xs) = xs.size

p take
ARGV.push("a")
ARGV << "b"
p total(ARGV)
p take
p ARGV
ARGV.each { |a| puts a }
p $*, ::ARGV.size, Object::ARGV.first
$*.clear
p ARGV.empty?
