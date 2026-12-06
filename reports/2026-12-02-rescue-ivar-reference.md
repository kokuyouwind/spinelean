# 下書き: `rescue => @ivar` がインスタンス変数に例外を代入しない

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけ方: 段階39（raise・rescue の追加。docs/decisions/2026-12-02-raise-rescue-defaults.md）の差分テストを書いているときに見つけた。
> 回帰用の再現: `tests/programs/spinel_bug_rescue_ivar.rb`
> 束: T13・優先度: B

---

## `rescue => @ivar` does not assign the exception to the instance variable

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0].
Compared with CRuby 4.0.4.

### Reproduction

```ruby
class C
  def run
    raise "boom"
  rescue => @err
    @err.message
  end
end
puts C.new.run
```

| | output |
| --- | --- |
| CRuby 4.0.4 | `boom` |
| Spinel | `undefined method 'message' for nil (NoMethodError)` (exit 1) |

The rescue clause is entered, but `@err` stays `nil`. With a local variable
(`rescue => e` and `e.message`) Spinel prints `boom` like CRuby.

### Expected

`rescue => @err` assigns the exception object to `@err`, as it does for a local variable.
