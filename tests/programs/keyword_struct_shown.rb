# `keyword_init: true` の Struct の見せ方（docs/decisions/2026-12-28-keyword-forms.md）
Size = Struct.new(:w, :h, keyword_init: true)
Pair = Struct.new(:a, :b)

def try
  p yield
rescue ArgumentError => e
  puts e.message
end

p Size, Pair
p [Size, Pair]
puts Size, "#{Size}"
p Size.keyword_init?, Pair.keyword_init?
s = Size.new(w: 1)
p s, s.class
try { Size.new(1) }
try { Size.new(d: 1, w: 2) }
