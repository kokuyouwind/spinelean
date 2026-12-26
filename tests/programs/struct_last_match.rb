# Struct を継承したクラスのあるファイルで、文字列の `s[/…/]` のあとに `$1` を読む形（docs/decisions/2026-12-25-class-value-calls.md）
class Row < Struct
  def show = to_a.join(",")
end

Size = Row.new(:name, :width)

def width_of(line)
  "none" =~ /n(.)/
  found = line[/w=(\d+)/]
  [found, $1]
end

def pick(x, key)
  "none" =~ /n(.)/
  [x[key], $1]
end

p width_of("w=10px"), width_of("h=3")
size = Size.new("box", 4)
puts size.show
p pick(size, :width), pick("a1b2", /\d(b)/), pick([7, 8], 1), pick({ k: 1 }, :k)
