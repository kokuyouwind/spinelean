# 値にした `Symbol#to_proc` の Proc と、列挙の途中でかたまりを受け取る Proc（docs/decisions/2026-12-27-runtime-calls.md）。
class Box
  def initialize(a) = @a = a
  def note(x) = [:note, x, @a]
end

[:size, :note, :first].map(&:to_proc).each do |f|
  p f.arity, f.lambda?
  p f.call([5, 6])
rescue NoMethodError => e
  puts e.message
end

g = [:note, :size][0].to_proc
p g.call(Box.new(9), 1)
begin
  g.call
rescue ArgumentError => e
  puts e.message
end
p [[1, 2], [3]].map(&[:size, :first][1])
p [1, 2, 2].to_set { |x| x * 2 }.size
