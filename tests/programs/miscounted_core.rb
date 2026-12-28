# 引数の数が合わない組み込みの呼び出しと、ないメソッドに渡すキーワード（docs/decisions/2026-12-28-keyword-forms.md）
def note(x)
  puts "arg #{x}"
  x
end

def try
  p yield
rescue ArgumentError, NoMethodError => e
  puts "#{e.class}: #{e.message}"
end

class Pen; end

try { Hash.new(note(1), note(2)) }
try { Array.new(1, 2, note(3)) }
try { String.new("a", note(4)) }
try { Math.sqrt }
try { Math.hypot(note(5)) }
try { Math.log(1, 2, 3) }
try { Pen.new.draw(note(6), color: note(7)) }
try { Pen.draw(*[note(8)], **{ size: note(9) }) }
