# 下書き: include Enumerable したクラスで、map の break・引数なしの any?・min の例外などが each を最後まで回してしまう

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階44（include Enumerable）の差分テストを書いたときに見つけた。
> テスト: `tests/programs/enumerable_spinel_bugs.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T15（ユーザーのクラスの Enumerable の打ち切り）。

---

## Enumerable methods on a user class run `each` to the end where CRuby stops it

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
class Three
  include Enumerable
  def each
    puts "a"
    yield 1
    puts "b"
    yield 2
    puts "c"
    self
  end
end
t = Three.new
p t.map { |x| break 9 }
p t.any?
# CRuby:  a
#         9
#         a
#         true
# Spinel: a
#         b
#         c
#         9
#         a
#         b
#         c
#         true
```

In CRuby the `break` leaves `map` (and the `each` call inside it) at once, and a blockless `any?` stops at the first
truthy element. Spinel finishes `each` first, so the side effects after the stopping point still happen.
The same happens with `break` in the block of `select` and `inject`, with `all? { ... }` / `none? { ... }`
when the answer is known early, and with errors: `min` on `[1, "a", 2]` and `sum` on `["a", 1, 2]` raise only after
`each` has finished (CRuby raises at the second / first element).

`find`, `first`, `include?` and `each_with_index { break }` stop correctly, and so does `break` in a block given
directly to the user's `each`. The affected calls look like the ones that `builtins/enumerable.rb` leaves to the typed
emitter (for example the blockless `any?` arm is marked "unreached by the rewrite"), which seems to collect the
elements with `each` before applying the operation.
