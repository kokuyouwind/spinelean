# spinel-bug: reports/2026-12-29-return-splat-keywords.md
# `return *list, **options` は、1つの配列に並べた値（docs/decisions/2026-12-29-block-shapes.md）
def answer(*list, **options) = (return *list, **options)
p answer, answer(1), answer(1, a: 2)
def tagged(list) = (return *list, size: list.size)
p tagged([1]), tagged([])
