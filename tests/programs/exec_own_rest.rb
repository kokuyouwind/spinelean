# spinel-bug: reports/2026-12-28-own-instance-exec-rest.md
# 自分で定義した instance_exec には、引数がまとまらずに届く
class Base
  def instance_exec(*a, &b) = [:over, a]
end
def run(&b) = Base.new.instance_exec(1, 2, &b)
p run { |x, *y| x }

class Base
  def fire(*a) = instance_exec(*a, &@k)
end
