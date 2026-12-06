# 下書き: Proc / lambda の本体の中の `block_given?` が、外側のメソッドにブロックがあっても false になる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階8（Proc。docs/decisions/2026-11-30-proc.md）の前に、CRuby 4.0.4 と固定した Spinel で
> Proc の挙動を確かめたときに見つけた。spinelean の Ruby は Proc の本体の `block_given?` を読まない（`harness/ast.rb` が `Unsupported`）ので、
> テストプログラムには入れていない（意味論で実行できないため `# spinel-bug:` の回帰テストにできない）。
> 束: T2・優先度: S

---

## `block_given?` inside a proc or lambda is always false

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
def m
  pr = proc { block_given? }
  pr.call
end
puts m { }   # CRuby: true    Spinel: false
puts m       # CRuby: false   Spinel: false

def n
  l = lambda { block_given? }
  l.call
end
puts n { }   # CRuby: true    Spinel: false

def returns_proc
  proc { block_given? }
end
puts returns_proc { }.call   # CRuby: true    Spinel: false
```

In Ruby, `block_given?` inside a proc refers to the block of the method in which the proc was
written. Spinel returns false in all of these cases. For comparison, a non-proc block agrees with CRuby
(`def m; [1].map { block_given? }[0]; end; m { }` is true on both), and `yield` inside a proc works
(`def m; pr = proc { yield 5 }; pr.call; end; m { |x| x + 1 }` prints 6 on both).
