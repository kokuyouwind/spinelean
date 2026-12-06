# 下書き: `String#to_i` が `0d` の接頭辞を読まない

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 意図した仕様差（README に書かれていない）か、バグかは判断できていない。重要度は低い。
> テスト: `tests/programs/string_to_i_0d.rb`（`# known-diff: spinel-to_i-0d-prefix`、意味論の Spinel モードは対象外）
> 束: T12・優先度: C

---

## `"0d12".to_i` returns 0 (CRuby returns 12)

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
p "0d12".to_i    # CRuby: 12   Spinel: 0
p "-0d12".to_i   # CRuby: -12  Spinel: 0
p " 0D7".to_i    # CRuby: 7    Spinel: 0
```

CRuby's `String#to_i` (base 10) accepts an optional `0d` / `0D` prefix after the sign, like
`Integer("0d12")`. Other forms we tried (whitespace, sign, underscores between digits, `0x`/`0b`/`0o`
which give 0 in base 10) agree with CRuby.
