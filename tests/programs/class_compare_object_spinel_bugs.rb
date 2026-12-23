# spinel-bug: reports/2026-12-23-object-compare-module.md
# Object・BasicObject とモジュールの比較で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# CRuby では、Comparable と Enumerable は Object の祖先でも子孫でもないので、比べると nil。Spinel は Object のほうを上とみて真偽値と 1 を返す
p Object < Comparable, Object <= Comparable, Object > Comparable, Object >= Comparable, Object <=> Comparable
p Object > Enumerable, Object < Kernel, Object > Kernel
p BasicObject < Kernel, BasicObject > Kernel, BasicObject <=> Enumerable
