# Hash のブロックなしのメソッドの続き（merge・values_at・key・invert・slice・except・store）と nil・true・false の演算。
# docs/decisions/2026-12-12-hash-methods.md

# 既定の設定に、利用者の設定を重ねる
def with_defaults(user)
  { width: 80, height: 24, color: 1 }.merge(user)
end

# 幅と高さの組
def size_of(conf)
  conf.values_at(:width, :height)
end

# 値が v の設定の名前
def name_of(conf, v)
  conf.key(v)
end

conf = with_defaults({ height: 40 })
p conf
p size_of(conf)
p name_of(conf, 1)
p conf.invert
p conf.slice(:color, :width)
p conf.except(:color)
conf.store(:depth, 3)
p conf
p(nil | conf.key?(:depth), true & conf.key?(:none))
