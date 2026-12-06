# 下書き: `-q.call(x)` が Proc を2回呼ぶ

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階35 のランダム差分テスト（`harness/fuzz.rb --builtins --seed 502 --count 300` の 81 番。
> 縮小後は Hash リテラルのキー `((-(q2.call(m0(0)))) % 5)` で `p` の出力が2回出た）。段階34 のメソッドとは関係なく、以前からある挙動。
> ファザーは KNOWN_BUGS の `neg-proc-call-twice` に分類する。
> 束: T8・優先度: B

---

## Unary minus on a `Proc#call` evaluates the call twice

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
def m(x)
  x
end
y = -m(p(2))     # CRuby: 2    Spinel: 2

q = proc { |r| r }
y = -q.call(p(3))  # CRuby: 3    Spinel: 3 3
```

Negating the value of a proc call runs the call (and the evaluation of its arguments) twice,
so side effects such as output happen twice. A method call under unary minus is evaluated once.
It looks like the negation (or its overflow check) is expanded with the call expression copied.
