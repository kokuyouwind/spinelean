# 下書き: 別々に作った NaN を Hash のキー・uniq・- で同じものとみなす

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階89（2026-12-05）で、意味論の Hash のキーを -0.0 と NaN に広げ、CRuby と Spinel で比べた。
> 意味論は NaN どうしの比べ方を対象外にしている（CRuby ではオブジェクトの同一性で決まる）ので、回帰のテストは `tests/programs/` に置いていない。
> 一覧: `reports/README.md` の束 T27。

---

## NaN values computed separately are treated as the same Hash key

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
h = { 0.0 / 0.0 => 1 }
p h[0.0 / 0.0]
# CRuby:  nil
# Spinel: 1
h[0.0 / 0.0] = 2
p h
# CRuby:  {NaN => 1, NaN => 2}
# Spinel: {NaN => 2}
p [0.0 / 0.0, 0.0 / 0.0].uniq
# CRuby:  [NaN, NaN]
# Spinel: [NaN]
p [0.0 / 0.0] - [0.0 / 0.0]
# CRuby:  [NaN]
# Spinel: []
p [0.0 / 0.0, 0.0 / 0.0].tally
# CRuby:  {NaN => 1, NaN => 1}
# Spinel: {NaN => 2}
```

CRuby compares Hash keys with `eql?` after an identity check (`rb_eql`), and `Float#eql?` is false for NaN, so two NaN
objects are the same key only when they are the same object. Each `0.0 / 0.0` makes a new object in CRuby.
Spinel seems to compare unboxed Float keys by their bits (or treat all NaN as one key).
`-0.0` and `0.0` are the same key in both (`0.0.eql?(-0.0)` is true), and these agree.

This may be an intended difference, because Spinel's Float values have no object identity. If so, a note in the README
would help.
