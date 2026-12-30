# `extend self` のモジュールを、クラスが include する（docs/decisions/2026-12-30-class-body-stops.md）

module Text
  extend self

  def up(s) = s.upcase
  def both(s) = [up(s), s.size]
end

class User
  include Text

  def show(s) = up(s)
end

p Text.up("ab"), Text.both("cd")
p User.new.show("x"), User.new.up("y")
