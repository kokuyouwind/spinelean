# ユーザーのクラスのオブジェクトの並べ替え（docs/decisions/2026-12-26-object-order.md）。呼ぶ順と、比べられないときの例外も CRuby と同じ
class Task
  attr_reader :due, :name

  def initialize(due, name)
    @due = due
    @name = name
  end

  def <=>(other)
    return nil unless other.is_a?(Task)

    due <=> other.due
  end

  def inspect = "#{name}@#{due}"
end

def try
  yield
rescue => e
  "#{e.class}: #{e.message}"
end

a = Task.new(2, "wash")
b = Task.new(1, "cook")
c = Task.new(2, "read")

# 等しいものは、2つなら元の順のまま
p [a, b].sort
p [a, c].sort
p [a, b, c].min, [b, a].max
p [a, b].sort { |x, y| y <=> x }
p [a, b, c].min_by { |t| t.name }
p [a, c].max(1)

# 配列の中のオブジェクトも `<=>` で比べる
p [[1, a], [1, b]].sort
p [1, a] <=> [1, b]
p [1, a] <=> [1, c]
p [1, a] <=> [1, 5]

# 比べられない相手
p try { [a, 1].sort }
p try { [a, b].sort { nil } }
p try { [a, "x"].max }

# 途中で例外になった sort! は、配列をそのままにする
xs = [a, b]
p try { xs.sort! { raise "stop" } }
p xs
p xs.sort!
p xs
