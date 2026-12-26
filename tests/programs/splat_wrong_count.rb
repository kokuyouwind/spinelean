# 空の *xs を渡した呼び出しで引数の数が合わないときの、例外の文（docs/decisions/2026-12-25-splat-given.md）

def pair(a, b = 1) = [a, b]

class Gate
  def pass(a) = a
end

def attempt
  p yield
rescue ArgumentError => e
  puts e.message
end

none = []
more = [7, 8]
attempt { pair(*[]) }
attempt { pair(1, *[]) }
attempt { pair(1, 2, 3, *[]) }
attempt { pair(1, *[2, 3, 4]) }
attempt { Gate.new.pass(1, 2, *[]) }
attempt { Gate.new.pass(1, *more) }
attempt { Gate.new.pass(*none) }
