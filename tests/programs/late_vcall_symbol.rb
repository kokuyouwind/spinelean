# 同じ名前の Symbol を書いただけでは、メソッドはできない。開き直しの前の呼び出しは NameError
p :later
class Foo
  def run = later
end
begin
  Foo.new.run
rescue NameError => e
  puts e.class
end
class Foo
  def later = 1
end
