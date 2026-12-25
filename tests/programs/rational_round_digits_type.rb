# Rational の round などの桁に Integer でない値を渡すと TypeError（half: と一緒でも同じ）
r = Rational(7, 3)
def t = (yield).inspect rescue "#{$!.class} #{$!.message}"
puts t { r.round(nil) }
puts t { r.floor(nil) }
x = nil
puts t { r.ceil(x) }
puts t { r.truncate(x) }
puts t { r.round(x, half: :up) }
puts t { r.round(half: :up) }
puts t { r.round(half: nil) }
puts t { r.round("1", half: :even) }
