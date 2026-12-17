# ブロックなしの呼び出しが返す Enumerator の inspect で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-17-enumerator-inspect.md
# CRuby は受け手と呼んだメソッドの名前・引数を出す。Spinel は filter_map・flat_map を each と出し、
# each_with_object は組の配列に、Range の map は配列にしてから出す
p [1, 2].filter_map
p [1, 2].flat_map
p [1, 2].each_with_object([])
p (1..3).map
