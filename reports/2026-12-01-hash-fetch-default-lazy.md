# 下書き: Hash#fetch の既定値の式で起きる例外が、キーがあると出ない

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階18（2026-12-01）のランダム差分テストで、シード 11 の 136 番が CRuby と違った
> （段階17 で足した `fetch` の既定値の式が 0 で割る）。手で縮めたのが下。
> テスト: `tests/programs/hash_fetch_default_lazy.rb`（`# spinel-bug:`）。ランダム差分テストは `harness/fuzz.rb` の
> `KNOWN_BUGS`（`h.fetch(k, d)` を `h.key?(k) ? h[k] : d` に書き換えて意味論で評価する）でこのバグに分類する。
> 束: T9・優先度: B

---

## The default argument of `Hash#fetch` does not raise when the key exists

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
h = {1 => 2}
x = 0
puts h.fetch(1, 1 / x)
# CRuby:  divided by 0 (ZeroDivisionError)   (arguments are evaluated before the call)
# Spinel: prints 2
```

The same happens when the default is a method call that raises (`h.fetch(1, z(0))` with `def z(x) = 1 / x`).
When the default has a visible side effect (a method that calls `puts`), Spinel does run it, so it looks like a
default without side effects is evaluated only when the key is missing.

Expected: the exception as in CRuby (the default is an ordinary argument and is evaluated first).
