# 下書き: `Integer#times` の回数が、ブロックの中で受け手の変数を書き換えると変わる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: ランダム差分テスト（`harness/fuzz.rb --seed 7 --count 400` の 129 番、縮小後は `((-1 + (0 % x0)) % 4).times { x0 = 0 }` が
> Spinel だけ ZeroDivisionError）。ブロックの拡張（段階7）とは関係なく、以前からある挙動。
> テスト: `tests/programs/spinel_bug_times_receiver.rb`（`# spinel-bug:`）
> 束: T1・優先度: S

---

## `n.times { n = ... }` re-reads the receiver on every iteration

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
n = 3
n.times do |i|
  n = 1
  puts i
end
# CRuby: 0 1 2    Spinel: 0
```

The receiver of `times` is evaluated once in Ruby, so reassigning the variable inside the block
does not change the number of iterations. Spinel appears to re-evaluate the receiver expression
in the loop condition. When the receiver is an expression, it is also re-evaluated with its side
effects and errors:

```ruby
x = -1
((0 % x) + 2).times do |i|
  x = 0
  puts i
end
# CRuby: 0 1    Spinel: 0, then ZeroDivisionError (divided by 0)
```

(`a.size.times { a = [9] }` agreed with CRuby in our try, so it may depend on the receiver's shape.)
