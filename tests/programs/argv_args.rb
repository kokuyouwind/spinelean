# 引数を渡して起動したときの ARGV（docs/decisions/2026-12-23-argv-args.md）
# argv: 3 -x あ
# argv: --help -- '' 'a b' 0x1f 1_000
# argv: -5
# argv:
def total(xs)
  xs.sum { |x| x.to_i }
end

def options(xs)
  flags = []
  rest = []
  until xs.empty?
    x = xs.shift
    if x.start_with?("-")
      flags << x
    else
      rest << x
    end
  end
  [flags, rest]
end

$seen = ARGV.size
puts total(ARGV)
p ARGV, $*.size, ::ARGV.first, Object::ARGV[-1]
puts ARGV.map { |a| a.size }.join(",")
ARGV.each_with_index { |a, i| puts "#{i}: #{a.inspect} #{a.upcase}" }
p ARGV.include?("-x"), ARGV.sort
p options(ARGV)
p ARGV, $seen
