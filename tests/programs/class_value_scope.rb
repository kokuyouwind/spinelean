# frozen_string_literal: true

# クラスの値を読むときの名前の決まり（docs/decisions/2026-12-22-class-values.md）: 本体の定数が先、クラスの定義の後、
# 自分で定義した instance_of?

class C
  def me = C
end

K = C

class D
  C = String
  L = K

  def name_of_c = C.name
  def c_eq(x) = C === x
  def l = L
end

class Always
  def instance_of?(_klass) = false
end

p K, K.name, C.new.me, D.new.l
p D.new.name_of_c, D.new.c_eq("a"), D.new.c_eq(C.new)
p Always.new.instance_of?(Always)
