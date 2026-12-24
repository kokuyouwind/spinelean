# クラスの値への new と、自分で定義する new（docs/decisions/2026-12-24-own-new.md）。
# クラスの定義が全部、最初の出力より前にあるので、どのクラスの値かを比べて呼び分ける。

class Even
  attr_reader :half
  def initialize(n) = @half = n / 2
  def self.new(n) = n.even? ? super : nil
end

class Plain
  attr_reader :n
  def initialize(n) = @n = n
end

[Even, Plain].each { |k| p k.new(4).class, k.new(7).class }
