# spinel-bug: reports/2026-12-24-poly-builtin-arity.md
# 自作のクラスにも同じ名前のメソッドがあると、組み込みのメソッドの呼び出しを引数の数で断る
class Box
  def update(a) = [a]
  def find_all(a) = [a]
end

begin
  p [Box.new, {q: 5}][1].update
rescue NoMethodError => e
  p e.class
end
begin
  p [Box.new, [4]][1].find_all(1, 2)
rescue ArgumentError, NoMethodError => e
  p e.class
end
