# spinel-bug: reports/2026-12-24-hash-new-splat-boxes-symbols.md
# `Hash.new(*args, **opts)` を含むプログラムで、ほかのメソッドの `*args` の Integer が Symbol になる
Line = Data.define(:from)
Pair = Struct.new(:a, :b)
def build(klass, *args, **opts) = klass.new(*args, **opts)
def table(*args, **opts) = Hash.new(*args, **opts)
p build(Pair, 1, 2).to_a, build(Line, 3).from
