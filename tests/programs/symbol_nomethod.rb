# 段階38: Symbol に + はない（CRuby は NoMethodError。Spinel は同じエラーをコンパイル時に見つけて断る）
# spinel-refuses: static-no-method-error（Spinel はコンパイル時に NoMethodError を見つけて断る）
p :a == :a
p :a + :b
