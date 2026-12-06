# 下書き: 定義より前の `C.new` が NameError にならない

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> Spinel はプログラム全体をコンパイル時に解析するので、意図した仕様差の可能性が高い（README には書かれていない）。重要度は低い。
> テスト: `tests/programs/object_undefined_class.rb`（`# known-diff: spinel-static-class`、意味論の Spinel モードは対象外）
> 束: T12・優先度: C

---

## `C.new` before `class C` is defined does not raise NameError

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
puts 1
x = Later.new
class Later
end
```

CRuby prints `1` and then raises `NameError (uninitialized constant Later)`.
The Spinel binary prints `1` and exits with status 0.

Since Spinel resolves classes at compile time, this may be intended; if so, it might be worth a line in the
README's list of differences from CRuby.
