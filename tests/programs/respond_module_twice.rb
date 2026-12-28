# 上のクラスがもう入れているモジュールを、下のクラスでまた include しても、メソッドの並びは変わらない（docs/decisions/2026-12-28-core-reopen-rest.md）
module M
  def bar = 4
  private :bar
end
class A
  include M
  def bar = 19
end
class C < A
  include M
  def foo = 1
end
p C.new.respond_to?(:bar), C.method_defined?(:bar), C.new.bar
