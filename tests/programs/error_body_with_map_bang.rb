# 本体のある例外クラスと、ブロックなしの map! をいっしょに使う形（docs/decisions/2026-12-25-class-value-calls.md）

def second_line(head, body)
  lines = [head, body]
  numbering = lines.map!
  numbering.with_index(10) { |line, i| "#{i}: #{line}" }
  lines[1]
end

puts second_line("a", "b")

class Shortage < StandardError
  attr_reader :lack

  def initialize(lack)
    super("short by #{lack}")
    @lack = lack
  end
end

begin
  raise Shortage.new(3)
rescue Shortage => e
  p e.lack, e.message
end
