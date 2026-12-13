# 組み込みの例外クラスの new と、例外のオブジェクトのメソッド（docs/decisions/2026-12-13-exception-methods.md）
x = RuntimeError.new("boom")
p x
p x.message
p x.to_s
p x.inspect
p x.detailed_message
p x.exception
p x.exception("other")
p x.exception(1)
p x.exception(:sym)
p x.exception(nil)
p x.message
p x.is_a?(StandardError)
p x == "boom"
p x == 1
p x == ArgumentError.new("boom")
p x == RuntimeError.new("bang")
puts x
puts "[#{x}]"

e = RuntimeError.new
p e
p e.message
p e.detailed_message
p ArgumentError.new(nil).message
p KeyError.new("k")
p StopIteration.new(3).message
p RuntimeError.new("").inspect
p RuntimeError.new("").detailed_message
p RuntimeError.new("a\nb").detailed_message
p RuntimeError.new("a\n").detailed_message
p RuntimeError.new("\nb").detailed_message
p [x, ZeroDivisionError.new("z")]
p({ err: x })

# new で作った例外を raise して rescue で受ける
def check(n)
  raise ArgumentError.new("negative: #{n}") if n < 0
  n * 2
end

begin
  check(-1)
rescue ArgumentError => err
  p err
  p err.message
end

def safe(e)
  raise e
rescue => r
  r.inspect
end

p safe(TypeError.new("t"))
p safe(RuntimeError.new)
