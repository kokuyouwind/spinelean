# 組み込みのモジュールの関数と同じ名前の、キーワードを取るメソッド（docs/decisions/2026-12-28-definition-names.md）
class Recorder
  def initialize = @lines = []

  def log(text, level: 1, **more)
    @lines += [[text, level, more.size]]
    @lines.size
  end

  def lines = @lines
end

r = Recorder.new
p r.log("a"), r.log("b", level: 2, by: :me), Math.log(1)
p r.lines
