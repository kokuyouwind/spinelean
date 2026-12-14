# spinel-bug: reports/2026-12-14-set-merge-no-args.md
# Set#merge は引数なしでも呼べて自分を返す（CRuby 4.0.4 の merge(*enums)）。docs/decisions/2026-12-14-set-rest.md
s = Set[1, 2]
p s.merge
p s.merge([3], [4, 5])
