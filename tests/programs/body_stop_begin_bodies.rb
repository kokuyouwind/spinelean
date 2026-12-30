# クラスの本体の `begin … end` の中の def（docs/decisions/2026-12-30-class-body-stops.md）

module Comparable
  begin
    def one = :one
    def two = [one, self.class]
  end
end

p 1.one, "s".two
