# spinel-bug: reports/2026-12-06-array-reverse-each-shrink.md
# Array#reverse_each は yield のたびに長さを読み直し、配列が縮んだら新しい終わりから続ける（CRuby の rb_ary_reverse_each）。
# Spinel は最初の添字のまま範囲の外を読む
b = [1, 2, 3, 4]
b.reverse_each { |x| p x; (b.pop; b.pop) if x == 4 }
c = [5, 6, 7]
c.reverse_each { |x| p x; c.pop; c.pop; c.pop }
