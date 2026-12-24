# instance_method の引数が2つなら CRuby は ArgumentError。書き換えが置いた呼び出しと取り違えて読まないこと
class C
  def f = 42
end
p [].itself
p C.instance_method(:f, :g).bind_call(C.new)
