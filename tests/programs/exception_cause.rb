# 例外の cause・$!・引数のない raise・raise の cause:（docs/decisions/2026-12-22-exception-cause.md）
class ConfigError < StandardError; end

def parse(s)
  Integer(s)
rescue ArgumentError
  raise ConfigError, "bad number: #{s}"
end

# 例外と、その原因を順にたどったメッセージ
def messages(e)
  out = []
  while e
    out << "#{e.class}: #{e.message}"
    e = e.cause
  end
  out
end

begin
  parse("12x")
rescue => e
  puts messages(e)
end

# $! は rescue の節の中だけで値を持ち、抜けると元に戻る
p $!
begin
  raise "outer"
rescue
  p $!
  begin
    raise KeyError, "inner"
  rescue => e
    p $!, e.cause
  end
  p $!
end
p $!

# 引数のない raise は $! を投げ直す（同じ例外なので cause は変わらない）
def reraise
  yield
rescue
  begin
    raise
  ensure
    puts "ensure #{$!.inspect}"
  end
end
begin
  reraise { raise "again" }
rescue => e
  p e, e.cause
end
begin
  raise
rescue => e
  p e, e.cause
end

# cause: で原因を決める。nil なら消す
begin
  begin
    raise "a"
  rescue => a
    raise TypeError, "b", cause: nil
  end
rescue => b
  p b.cause
end
begin
  raise IOError, "c", cause: KeyError.new("k")
rescue => c
  p c.cause, c.cause.cause, c.cause.backtrace
end
begin
  raise "d", cause: 1
rescue TypeError => d
  p d.message
end

# 例外で始まった ensure の中の raise は、その例外を cause に持つ
begin
  begin
    raise "first"
  ensure
    raise "second"
  end
rescue => e
  puts messages(e)
end

# 節を break・next・return で抜けても $! は戻る
def first_bad(xs)
  xs.each do |x|
    Integer(x)
  rescue ArgumentError
    return x
  end
  nil
end
p first_bad(["1", "z", "2"]), $!
[1, 0].each do |n|
  10 / n
rescue ZeroDivisionError
  next
end
p $!
n = 0
begin
  n += 1
  raise "retry" if n < 3
  p n, $!
rescue
  retry
end
p((Integer("q") rescue $!.message))
p $!

# まだ raise していない例外
x = RuntimeError.new("new")
p x.cause, x.backtrace, x.backtrace_locations
