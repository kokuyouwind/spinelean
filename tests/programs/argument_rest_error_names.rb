# 例外の name と、equal?・receiver を一緒に読む（docs/decisions/2027-01-01-argument-rest-stops.md）
def name_of
  yield
rescue NameError => e
  [e.class, e.name]
end

p name_of { nil.zork }
p name_of { raise NameError.new("text", :given, receiver: 3) }
p name_of { raise NameError, "undefined method 'fake' for nil" }
p name_of { raise NameError.new("undefined method 'fake' for nil") }
begin
  nil.foo
rescue => e
  p e.receiver, e.name
end
x = [1]
p x.equal?(x)
