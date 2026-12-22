# クラスの値を、クラスの定義より前に動くところで使う形（CRuby は NameError）は読まない
K = Late
class Holder
  L = Late
  N = 5
  def f(x) = x.instance_of?(N)
end
class Late; end
class Inner
  Late = 5
  def f(x) = x.instance_of?(Late)
end
p K, Holder.new.f(1), Inner.new.f(1)
