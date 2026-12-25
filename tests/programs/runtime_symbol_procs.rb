# 実行時に決まる名前の Symbol#to_proc と、省略できる引数のあるメソッドの Method#to_proc（docs/decisions/2026-12-25-block-passing.md）
up = ("up" + "case").to_sym
f = up.to_proc
p f.call("ab"), f.lambda?, ["x", "y"].map(&up)
center = ("cen" + "ter").to_sym.to_proc
p center.call("ab", 8, "-")
back = "esrever".reverse.to_sym
p ["ab", "xyz"].map(&back)
def try_call(name) = (name.to_sym.to_proc.call(1) rescue $!.message)
p try_call("nope"), try_call("succ")
p((f.call rescue $!.message))

def opt(a, b = 10) = [a, b]
def rest(a, *r) = [a, r]
g = method(:opt).to_proc
h = method(:rest).to_proc
p g.call(1), g.call(1, 2), h.call(1, 2, 3), g.lambda?
p((g.call rescue $!.message))
