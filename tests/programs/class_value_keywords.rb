# クラスが値として渡ってくる `new` に渡すキーワード引数（docs/decisions/2026-12-24-own-method-keywords.md）
Point = Data.define(:x, :y)
Line = Data.define(:from)
Pair = Struct.new(:a, :b)
def moved(q) = q.class.new(x: q.x + 1, y: q.y)
p moved(Point.new(x: 1, y: 2))
def build(klass, *args, **opts) = klass.new(*args, **opts)
p build(Pair, 1, 2).to_a, build(Line, 3).from
