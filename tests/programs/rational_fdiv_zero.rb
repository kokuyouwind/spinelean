# Rational#fdiv は 0 の除数を（-0.0 でも）0.0 として割る（nurat_fdiv）。`/`・`quo` は除数の符号を残す
def fl(x) = x
a = Rational(1, 2)
b = Rational(-1, 2)
z = Rational(0, 1)
p [a.fdiv(fl(0.0)), a.fdiv(fl(-0.0)), b.fdiv(fl(0.0)), b.fdiv(fl(-0.0))]
p [z.fdiv(fl(0.0)), z.fdiv(fl(-0.0))]
p [a.fdiv(fl(0)), b.fdiv(fl(0)), a.fdiv(z), b.fdiv(z)]
p [a / fl(0.0), a / fl(-0.0), b / fl(0.0), b / fl(-0.0)]
p [a.quo(fl(-0.0)), b.quo(fl(-0.0))]
p [a.fdiv(fl(2.0)), a.fdiv(fl(-4)), a.fdiv(Rational(-1, 3))]
