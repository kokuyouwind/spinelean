# Class と Module に足したメソッドを、クラスの値から呼ぶ（docs/decisions/2026-12-27-core-reopen-forms.md）
class Module
  def twice = [name, name]
end
class Class
  def born(a = 1) = "#{name}#{a}"
end
module M; end
class A; end
class B < A
  def twice = :inst
  def go = self.class.born(3)
end
p A.twice, M.twice, Integer.twice, B.born, B.new.go, B.new.twice, String.born(2)
x = [A, M, 3, B.new, nil]
x.each { |k| p((k.twice rescue $!.message)) }
x.each { |k| p((k.born rescue $!.message)) }
p x.map { |k| k.respond_to?(:twice) }
