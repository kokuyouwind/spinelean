# 下書き: 空の Hash リテラル `{}` のキーが String と決まり、Integer として使うとコンパイルを断られる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階18（2026-12-01）のランダム差分テストで、空の `{}` に `map` のブロックを書いたプログラム
> （シード 7 の 82 番・161 番）を Spinel がコンパイルできなかった。`each` でも同じなので段階18 の機能とは関係しない。
> テスト: `tests/programs/empty_hash_literal_key.rb`（`# spinel-bug:`）。ランダム差分テストの段階18 の Hash は組を1つ以上にして避けている。
> 束: T6・優先度: A

---

## An empty hash literal gets String keys, so using its keys as Integers is refused

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
h = {}
h.each { |k, v| puts k / 2 }
puts 1
# CRuby:  1
# Spinel: r.rb:2: undefined method '/' for an instance of String (NoMethodError)
#         spinel: 1 refusal, nothing written
```

Nothing is ever stored in `h`, so the key type is unconstrained; Spinel seems to default it to String and then
rejects the Integer operation at compile time. `h.map { |k, v| k / 2 }.sum` is refused in the same way.

Expected: the program compiles (for example, by not fixing the key type of a hash that never receives a key).
