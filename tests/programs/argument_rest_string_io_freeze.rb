# StringIO のあるファイルで、別の値を凍結する（docs/decisions/2027-01-01-argument-rest-stops.md）
require "stringio"
LABELS = %w[a b].freeze
io = StringIO.new
LABELS.each { |x| io.write(x) }
s = +"tail"
io << s
p LABELS.frozen?, s.freeze.frozen?
begin
  s << "z"
rescue FrozenError => e
  p e.class
end
io.rewind
p io.read
