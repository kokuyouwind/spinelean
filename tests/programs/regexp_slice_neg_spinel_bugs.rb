# spinel-bug: reports/2026-12-13-str-subpat-negative-group.md
# s[re, n]・s.slice(re, n) の負の n は、CRuby では MatchData#[] と同じく組の数を足した組（-1 は最後の組）。Spinel は nil
p "ab"[/(a)(b)/, -1]
p "ab".slice(/(a)(b)/, -2)
