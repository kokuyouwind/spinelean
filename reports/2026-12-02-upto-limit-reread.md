# 下書き: `Integer#upto` / `downto` の終わりの変数を、ブロックの中で書き換えると回数が変わる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階35 で `upto`・`downto` を意味論に足したときの差分テスト（`tests/programs/block_builtins.rb` を書いているとき）。
> `n.times { n = 1 }` の受け手の読み直し（reports/2026-11-30-times-receiver-reevaluated.md）と同じ形。
> テスト: `tests/programs/spinel_bug_upto_limit.rb`（`# spinel-bug:`）
> 束: T1・優先度: S

---

## `1.upto(n) { n = ... }` re-reads the limit on every iteration

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
n = 3
1.upto(n) do |i|
  n = 1
  puts i
end
# CRuby: 1 2 3    Spinel: 1

m = 1
3.downto(m) do |i|
  m = 3
  puts i
end
# CRuby: 3 2 1    Spinel: 3
```

The argument of `upto` / `downto` is evaluated once in Ruby, so reassigning the variable inside the
block does not change the number of iterations. Spinel appears to read the variable again in the loop
condition. A limit given as an expression with a side effect (`1.upto(p(2)) { }`) is evaluated only once,
so this seems to happen only when the limit is a plain local variable.
