# クラスとモジュールに、Kernel の private のメソッドを持つか尋ねる（docs/decisions/2026-12-24-respond-to.md）
# spinel-bug: reports/2026-12-24-class-respond-to-private.md
# Spinel は、クラスとモジュールの値にだけ false を返す
class Shelf; end
module Tools; end
p Shelf.respond_to?(:puts, true), Tools.respond_to?(:puts, true)
p Shelf.respond_to?(:include, true), Shelf.new.respond_to?(:puts, true), Shelf.respond_to?(:puts)
