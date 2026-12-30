# Struct のクラスのインスタンス変数の一覧と、メンバーの undef（docs/decisions/2026-12-30-class-body-stops.md）

class Row < Struct.new(:a, :b)
  def initialize(*)
    super
    @seen = 1
  end

  def mark = (@a = 5; self)
  undef b
end

r = Row.new(1, 2)
p r.instance_variables
p r.mark.instance_variables
p r.a
begin
  r.b
rescue NoMethodError => e
  puts e.message
end
