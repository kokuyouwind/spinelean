# raise・rescue・ensure・既定引数・is_a? が入った。まだない形を check がまとめて知らせる
class MyError
end

def parse(s, *rest, last)
  s.to_i
end

def check(s)
  raise MyError if s == ""
  s
end

def again(x)
  begin
    x / 0
  rescue ZeroDivisionError
    raise ZeroDivisionError, "again", highlight: false
  end
end

def safe(x)
  begin
    x / 0
  rescue ZeroDivisionError
    0
  else
    x
  end
end

puts 1.is_a?(Struct)
