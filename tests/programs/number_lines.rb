# 行の並びを、番号つきに書き換えます。`lines.map!` をブロックなしで呼ぶと、あとで回すもの（Enumerator）が返ります。
# 番号の始まりは回すときに決めます。回すまで、行は元のままです。
def second_line(head, body)
  lines = [head, body]
  numbering = lines.map!
  numbering.with_index(10) { |line, i| "#{i}: #{line}" }
  lines[1]
end

def before_numbering(head, body)
  lines = [head, body]
  numbering = lines.map!
  before = lines[1]
  numbering.with_index(10) { |line, i| "#{i}: #{line}" }
  before
end

puts second_line("def add(a, b)", "  a + b")
puts before_numbering("def add(a, b)", "  a + b")
