# 呼び出しより後で定義するクラスに渡すキーワードと、名前のない `**`（docs/decisions/2026-12-28-keyword-forms.md）
def draw(shape, *at, **style) = shape.draw(*at, **style)
def forward(object, name, *args, **) = object.send(name, *args, **)

def try
  p yield
rescue ArgumentError, NoMethodError => e
  puts "#{e.class}: #{e.message}"
end

class Dot
  def draw(x = 0, color: :red) = [:dot, x, color]
end

try { draw(Dot.new, 1) }
try { draw(Dot.new, color: :blue) }

class Line < Dot
  def draw(x, y = 9, **style) = [:line, y, super(x, **style)]
end

try { draw(Line.new, 1, 2, color: :green) }
try { draw(Line.new, 1, width: 3) }
try { forward(Line.new, :draw, 4) }
try { forward(Dot.new, :draw, color: 1) }
try { forward([3, 1], :first, 1) }
try { forward("abc", :index, "b") }

# キーワードを組み立てる式が、前の引数に書いた変数を変えても、前の値が渡る
def pair(a, k: 0) = [a, k]
w = 3
p pair(w, **(w = { k: 9 }))
p w
