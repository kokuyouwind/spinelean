# 意味論の `format` が持たなかった書式と値（docs/decisions/2026-12-25-format-directives.md）

class Reading
  attr_reader :name, :value
  def initialize(name, value)
    @name = name
    @value = value
  end

  def to_s = "#{name}=#{value}"
end

r = Reading.new("temp", 36.65)

# 指数の形と、桁の少ないほうの形
[0.0, 1.5, 12345.678, 1e-10, 1e100, -2.5e-5].each { |x| puts format("%e|%.2E|%g|%.3G|%a", x, x, x, x, x) }
puts format("%10.3e|%-12g|%+g|% e", 1234.5, 0.0001, 1e20, 2.0)

# 無限大と NaN
puts format("%f|%5.1f|%-6e|%+g|%05f", Float::INFINITY, -Float::INFINITY, Float::NAN, Float::INFINITY, -Float::INFINITY)

# 負の数の2の補数と、頭につける印
puts format("%x|%o|%b|%+x|%#x|%#o|%#b|%08x|%.6x", -255, -8, -5, -255, 255, 8, 5, -1, -1)

# 1文字、番号、名前、幅を引数で渡す形
puts format("%c%c|%-3c|", 72, "idle", 33)
puts format("%2$s %1$s", "world", "hello")
puts format("%<n>05d|%{n}|%-8<s>s|", n: 42, s: "ab")
puts format("%*d|%-*d|%.*f", 6, 42, 6, 42, 2, 3.14159)

# 文字列や分数からの変換、オブジェクト
puts format("%d|%d|%x|%f|%.3f", "0x1f", 3.99, "255", "1.5", 1/3r)
puts format("%s|%p|%-12s|%.4s", r, r.name, r, r)
puts "%s and %s" % [r, nil]
puts "%s" % r

# 例外
def try
  yield
rescue ArgumentError, TypeError, KeyError => e
  puts "#{e.class}: #{e.message}"
end
try { format("%d %d", 1) }
try { format("%d", nil) }
try { format("%d", "12x") }
try { format("%<a>d", { b: 1 }) }
try { format("%z", 1) }
