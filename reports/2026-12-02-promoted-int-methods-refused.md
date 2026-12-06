# 下書き: Bignum に昇格しうる Integer に `chr`・`upto`・`downto` を呼ぶとコンパイルを断る

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階35 のランダム差分テスト（`harness/fuzz.rb --builtins --seed 502 --count 300` の 91 番が `chr`、
> `--seed 601` の 250 番・289 番が `downto`・`upto`）。ファザーは COMPILE_BUGS の `promoted-int-methods-refused` に分類する。
> 束: T5・優先度: A

---

## `chr`, `upto`, `downto` on an integer that may be promoted to a Bignum are refused

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
x = 3
w = 2
while w > 0
  w -= 1
  x *= x
end
puts((x % 95 + 32).chr)
# CRuby: prints "q"
# Spinel: unsupported call: node ... (CallNode `chr`) recv=CallNode/ty4 argc=0
#         spinel: 1 refusal, nothing written
```

When a local variable is multiplied inside a `while` loop, Spinel types it as an integer that may be
promoted to a Bignum. Other Integer methods (`+`, `%`, `to_s`, `even?`, ...) still compile for such a
variable, but `chr` is refused at compile time, even when the receiver is reduced into 32..126 with `%`.
The same happens for `upto` and `downto` with a block, both when the receiver may be promoted
(refused at compile time) and when only the limit may be promoted (the generated C passes an
`sp_Bigint *` to `sp_int_loop_next` and gcc rejects it):

```ruby
((x % 3)).upto(3) { |i| puts i }
# Spinel: unsupported call: node ... (CallNode `upto`) recv=CallNode/ty4 argc=1 ...
```
