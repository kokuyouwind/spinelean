# spinel-bug: reports/2026-12-21-enumerator-rewind-receiver.md
# Enumerator を重ねたものの rewind は、受け手の Enumerator の rewind も呼ぶ（CRuby の enumerator_rewind。
# docs/decisions/2026-12-21-stringio-unget-enumerator.md）。内側も外部イテレータとして使うと、巻き戻ったのが見える
a = [1, 2, 3]
e1 = a.each
p(e1.next)
e2 = e1.map
p(e2.next)
e2.rewind
p(e1.next)
p(e2.next)
