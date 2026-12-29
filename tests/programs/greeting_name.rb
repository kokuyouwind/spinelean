# `"Hello, " + who` は、who が String でなければ `to_str` を尋ねる（docs/decisions/2026-12-29-implicit-names.md）。
# 仕様は lean/SpinelSem/Specs/GreetingName.lean

class Name
  def initialize(text)
    @text = text
  end

  def to_str = @text

  def method_missing(name, *args)
    name == :shout ? @text + "!" : super
  end
end

class Blank
end

def greet(who) = "Hello, " + who

puts greet("Ruby")
puts greet(Name.new("Spinel"))
puts greet(Name.new("Lean").shout)
begin
  greet(Blank.new)
rescue TypeError => e
  puts e.message
end
