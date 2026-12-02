# 下書き: Hash#each で新しいキーを足すと、RuntimeError は出るがキーが足されたまま残る

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階46（2026-12-02）で、組み込みの Hash の Enumerable のメソッド（`group_by` など）を意味論に入れるとき、
> 繰り返しの中で新しいキーを足す形を CRuby と Spinel で比べた。`each` そのものでも同じことが起きる。
> テスト: `tests/programs/builtin_enum_hash_add_key.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T10。

---

## Adding a key inside `Hash#each` raises, but the key is kept

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
h = {1 => 2}
begin
  h.each { |k, v| h[5] = 1 }
rescue RuntimeError => e
  puts e.message
end
p h
# CRuby:  can't add a new key into hash during iteration
#         {1 => 2}
# Spinel: can't add a new key into hash during iteration
#         {1 => 2, 5 => 1}
```

The same happens with `each_with_index` (and other Enumerable methods on a Hash that iterate with `each`).
CRuby checks for iteration before inserting (`rb_hash_aset` → `hash_iter_lev` check), so the hash is unchanged.
Spinel seems to insert the key first and raise afterwards.

Expected: the hash is unchanged after the `RuntimeError`, as in CRuby.
