# オブジェクトを Hash のキーに・respond_to?・__send__・defined?(@x)・モジュールのインスタンス変数（docs/decisions/2026-12-16-object-introspect.md）
module Counted
  def bump(n)
    @count = 0 unless defined?(@count)
    @count += n
  end

  def count_or_nil
    defined?(@count) ? @count : nil
  end
end

class Box
  include Counted

  def initialize(name)
    @name = name
  end

  def name
    @name
  end

  def greet(a, b)
    "#{@name}:#{a + b}"
  end
end

class Note
  attr_accessor :text

  def initialize(text)
    @text = text
  end

  def tag!
    @tag = nil
  end

  def tagged?
    defined?(@tag) ? true : false
  end
end

# 値オブジェクト（initialize の外で代入しない）の respond_to?・__send__
class Plain
  def initialize(v)
    @v = v
  end

  def v
    @v
  end

  def twice
    @v * 2
  end
end

b = Box.new("b")
p b.count_or_nil
b.bump(2)
b.bump(3)
p b.count_or_nil
p b.respond_to?(:greet)
p b.respond_to?("name")
p b.respond_to?(:bump)
p b.respond_to?(:fly)
p b.respond_to?(:initialize)
p b.__send__(:greet, 1, 2)
p b.send("name")

n1 = Note.new("x")
n2 = Note.new("x")
h = {}
h[n1] = 1
h[n2] = 2
h[n1] = 3
p h.size
p h[n1]
p h[n2]
p h.key?(n1)
p h.fetch(n2, 0)
p h.delete(n1)
p h.size
p h.key?(n1)
p h.fetch(n1, :none)
h[n1] = 4
p h.values
h.each { |k, v| p [k.text, v] }

p n2.tagged?
n2.tag!
p n2.tagged?
p n2.text

q = Plain.new(4)
p q.respond_to?(:twice)
p q.respond_to?(:fly)
p q.__send__(:twice)
p q.send(:v)
