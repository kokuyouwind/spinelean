# ARGV は、引数なしで起動したときの空の配列として読む（docs/decisions/2026-12-23-argv-empty.md）
def limit
  return 10 if ARGV.empty?
  ARGV.size * 100
end

n = ARGV.size
puts n + limit
p ARGV.length, ARGV.first, ARGV[0]
x = "on"
x = nil if ::ARGV.size > 99
p x
