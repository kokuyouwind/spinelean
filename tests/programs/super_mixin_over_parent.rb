# include したモジュールと上のクラスの両方にあるメソッドの super（docs/decisions/2026-12-28-seeded-rewrites.md）
module Loud
  def greet(name = "all") = "LOUD #{name}"
end

class Base
  def greet(name = "base") = "base #{name}"
  def leave(name) = "bye #{name}"
end

class Polite < Base
  include Loud
  def greet(name = "polite") = [:polite, super]
  def leave(name) = [:polite, super]
end

class Quiet < Base
  def greet(name = "quiet") = [:quiet, super]
end

p Polite.new.greet, Polite.new.greet("bob"), Polite.new.leave("bob")
p Quiet.new.greet, Quiet.new.greet("bob")
