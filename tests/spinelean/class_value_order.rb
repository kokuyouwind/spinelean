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

# include したモジュールの定数・代入より前に読む本体の定数（CRuby はそれぞれモジュールの定数・外側のクラスを読む）も読まない
module Limits
  Inner = 5
end
class Limited
  include Limits
  def f(x) = x.instance_of?(Inner)
end
class Early
  A = Inner
  Inner = 5
end
p Limited.new.f(1), Early::A
