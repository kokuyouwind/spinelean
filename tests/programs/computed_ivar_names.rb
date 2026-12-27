# 計算した名前で入れたインスタンス変数の一覧（docs/decisions/2026-12-27-reflection-calls.md）
class Record
  attr_reader :title, :pages

  def fill(name, value) = instance_variable_set("@#{name}", value)
end

r = Record.new
p r.instance_variables
r.fill("title", "Notes")
p r.title, r.instance_variables, r.instance_variable_get(:@pages)
