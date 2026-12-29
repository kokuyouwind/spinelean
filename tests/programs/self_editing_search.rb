# 探している配列を `==` の中で書き換えるオブジェクト。残りは、書き換えた後の配列を1つずつ読んで比べる（docs/decisions/2026-12-29-array-hash-rest.md）
class Probe
  def initialize(row, want, &edit)
    @row = row
    @want = want
    @edit = edit
    @seen = 0
  end

  def ==(other)
    @seen += 1
    @edit.call(@row) if @seen == 2
    other == @want
  end
end

def look(name, want, row = [1, 2, 3, 2, 1], &edit)
  probe = Probe.new(row, want, &edit)
  found =
    case name
    when :include then row.include?(probe)
    when :index then row.index(probe)
    when :rindex then row.rindex(probe)
    when :count then row.count(probe)
    # `delete` の値は、途中で配列が空になると CRuby と Spinel で違うので見ない
    when :delete then row.delete(probe) && nil
    end
  puts "#{name}: #{found.inspect} #{row.inspect}"
end

%i[include index rindex count delete].each do |name|
  look(name, 3) { |row| row.clear }
  look(name, 1) { |row| row.pop }
  look(name, 2) { |row| row.unshift(0) }
  look(name, 9) { |row| row << 9 }
end
