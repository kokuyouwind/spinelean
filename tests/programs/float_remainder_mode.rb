# known-diff: float-remainder-fmod
# Float#remainder は、CRuby は Numeric の num_remainder（x % y から y を引き直す）、Spinel は C の fmod。
# y が x よりずっと大きいと、CRuby は丸めで 0.0 などになり、Spinel は x を返す（docs/decisions/2026-12-11-float-queries.md、
# 非公開 Artifact「Spinel バグ報告の下書き」の reports/2026-12-11-float-remainder-fmod.md）
p((-4.5).remainder(4.187334356336061e+25))
p((-4.05279373087214e+23).remainder(4.4366733805453885e+26))
p(7.5.remainder(2.0))
p((-7.5).remainder(2.0))
