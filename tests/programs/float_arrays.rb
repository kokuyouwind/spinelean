# Float の配列を返すメソッドと Integer の rect・polar（docs/decisions/2026-12-13-float-arrays.md）
def show_error
  yield
rescue ZeroDivisionError => e
  puts "ZeroDivisionError: #{e.message}"
rescue FloatDomainError => e
  puts "FloatDomainError: #{e.message}"
rescue TypeError => e
  puts "TypeError: #{e.message}"
end

def minutes_seconds(t)
  m, s = t.divmod(60)
  "#{m}:#{s}"
end

p 7.5.divmod(2)
p 7.5.divmod(-2.0)
p((-7.5).divmod(2))
p 1.0.divmod(0.1)
p 5.0.divmod(1.0 / 0)
p((-5.0).divmod(1.0 / 0))
puts minutes_seconds(135.25)
show_error { 1.0.divmod(0) }
show_error { 1.0.divmod(0.0) }
show_error { (0.0 / 0).divmod(1) }
show_error { (1.0 / 0).divmod(2) }
show_error { 1.0.divmod("a") }

p 1.5.coerce(2)
p 1.5.coerce(2.5)
show_error { 1.5.coerce(nil) }
show_error { 1.5.coerce(true) }

p 1.5.rect
p((-0.0).rectangular)
p 1.5.polar
p((-1.5).polar)
p((-0.0).polar)
p((-1.0 / 0).polar)
p 3.rect
p((-3).rectangular)
p 3.polar
p((-3).polar)
p 0.polar
