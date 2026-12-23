# 引数の文字列は凍結している（docs/decisions/2026-12-23-argv-frozen.md）
# argv:
# argv: ab ab 'c d'
# argv: あ '' -x
p ARGV.frozen?, ARGV.map { |a| a.frozen? }, $*.all?(&:frozen?)
p ARGV.map { |a| a.encoding }

def try(s)
  s << "z"
  "changed"
rescue FrozenError => e
  e.message
end

ARGV.each do |a|
  puts try(a)
  b = a.dup
  puts try(b)
  p a, b, b.frozen?, (+a).frozen?, a == b
end

begin
  ARGV.each { |a| a.sub!("a", "b") }
rescue FrozenError => e
  puts "#{e.class}: #{e.message}"
end

seen = {}
ARGV.each { |a| seen[a] = a.size }
p seen
x = ARGV.shift
p x.frozen?, x.nil? ? nil : x.upcase
ARGV << "last"
puts ARGV.join(","), ARGV.sort.inspect
