# 下書き: 空の式展開 `"#{}"` でコンパイラが異常終了する

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけ方: 段階2（不変な String）の挙動確認で、式展開の境界の例を CRuby と Spinel で実行した。
> 回帰用の再現: `tests/programs/spinel_bug_empty_interp.rb`（`# spinel-bug:` 注釈つき）
> 束: T7・優先度: A

---

## Compiler segfaults on an empty interpolation `"#{}"`

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

### Reproduction

```ruby
puts "[#{}]"
```

```
$ ruby empty_interp.rb
[]
$ spinel empty_interp.rb -o empty_interp
Segmentation fault (core dumped)      # exit status 139, no output file
```

`x = "#{}"; puts x.length` crashes the same way. `"[#{nil}]"` compiles and prints `[]`, so the
problem seems specific to an `EmbeddedStatementsNode` whose `statements` is `nil`.

### Expected

Either compile it (CRuby evaluates `#{}` to the empty string) or reject it with an error message.
