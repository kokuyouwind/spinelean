# ヒープに置くクラスの initialize から自分のメソッドを呼ぶ（docs/decisions/2026-12-13-rubyos-rubyfs.md）。
# 呼んだメソッドはインスタンス変数を読み書きし、initialize の続きはその値を見る
class Counter
  def initialize(start)
    @count = 0
    reset(start)
    @twice = double
    bump
  end

  def reset(n)
    @count = n
  end

  def double = @count * 2

  def bump
    @count += 1
    self
  end

  def show = "#{@count} #{@twice}"
end

c = Counter.new(5)
puts c.show
puts c.bump.show
