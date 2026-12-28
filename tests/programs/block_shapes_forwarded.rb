# `...` で渡したブロックと、`**k` が空のときの Proc への渡し方（docs/decisions/2026-12-29-block-shapes.md）
def outer(...) = inner(...)
def inner(*xs, **opts) = yield(*xs, **opts)

# 空でも `**opts` を書いた呼び出しは、1つの配列を分けない
p outer([1, 2]) { |a, *rest| [a, rest] }
p outer([1, 2]) { |a = 0, b = 9| [a, b] }
p outer([1, 2], 5) { |a, *rest| [a, rest] }

def pass(f, *xs, **opts) = f.call(*xs, **opts)
p pass(proc { |a = 0, b = 9| [a, b] }, [1, 2])
p pass(proc { |a = 0, b = 9| [a, b] }, 1, 2)
