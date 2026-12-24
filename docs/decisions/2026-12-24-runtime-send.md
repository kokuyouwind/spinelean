# 名前が実行時に決まる `send` と、値としての `Symbol#to_proc` を読む（2026-12-24）

## 決めたこと

`o.send(m, x)` の `m` が変数のとき、意味論はユーザーのクラスのオブジェクトの、ブロックのない呼び出しだけを読めた。
読む前の書き換え（[2026-12-23-source-rewrite.md](2026-12-23-source-rewrite.md)）に `SendPass`（`harness/source_rewrite_send.rb`）を足し、
名前の候補ごとの直接の呼び出しに分ける。`Eval.lean` は変えない。

```ruby
def move(counter, way, k) = counter.send(way, k)
```

```ruby
def move(counter, way, k)
  r = counter; m = way
  s = m.is_a?(Symbol) ? m.to_s : m.is_a?(String) ? m : nil
  s == "up" ? r.up(k) : s == "down" ? r.down(k) : r.send(m, k)
end
```

名前の候補は、ファイルに書いてある Symbol と文字列（`"a" + "b"` のように値の決まる式を含む）と、`"on_#{x}"` の形に合うこのファイルのメソッド。
30 個を超えるときは、このファイルで定義したメソッドだけにする。候補にない名前は、元の `send` のまま残す。意味論が読めなければ、そこで対象外になって止まる。

| 形 | 書き換えた形 |
| --- | --- |
| `o.send(m, *a) { … }`・`&b` | 引数とブロックを、選んだ枝の中で1度だけ評価する |
| `o.send(*xs)` | 先頭を名前、残りを引数にする |
| 名前が `+`・`[]`・`x=` など | `r + x`・`r[x]`・`(r.x = v)` |
| 名前がトップレベルの def か `puts` など | その関数の呼び出し。`public_send` のときは候補にしない |
| `k.to_proc.call(x, y)` | `k` が Symbol なら、同じ分け方で `x.名前(y)` |
| `xs.map(&k.to_proc)` | `xs.map(&k)` |
| ほかの所の `k.to_proc` | このファイルの Proc がどれも値1つで呼ばれるときだけ、`->(x) { x.名前 }` |

枝の中の呼び出しが読めないとき（引数の数が違う組み込みのメソッドなど）は、ファイルの全体ではなく、その枝だけを対象外にする
（`harness/ast.rb` の `guarded_arm`）。

意味論の側で、組み込みの値の `send` も名前で呼び分ける案は採らなかった。`Eval.lean` の変更と、読み方の表の二重の管理が要るため。

## 書き換えないとき

- `private`・`protected`・`private_class_method` にした名前の枝は作らない（レシーバのない `send` は除く）。Kernel の private の関数と、その別名も同じ
- `instance_variable_get`・`define_method`・`eval` など、呼ぶ場所やメソッドの一覧を見るもの
- `BasicObject`・`Delegator`・ソケット・`class_eval`・`instance_methods` を使うファイル
- `send`・`public_send`・`to_proc` をこのファイルが定義している
- ブロックのない `o.send(m, *xs)` で、候補がどれもこのファイルのクラスのメソッド。意味論が元のまま、引数の数の限りなく読むため

自作の `<=>` があるファイルで `[x, y].public_send(:min)` と書いた形は、`[*[x, y]].min` にする。CRuby は `[x, y].min` と直接書いたときだけ
`<=>` を逆の順に呼ぶため（[2026-12-24-eval-small-fixes.md](2026-12-24-eval-small-fixes.md)）。

## 確かめ方

- `harness/runtime_send_check.rb`（`make check` の `runtime-send-check`）: 受け手・名前の作り方・引数・ブロックをランダムに組み合わせ、CRuby と意味論で比べる
- `harness/source_rewrite_check.rb`: 書き換えの前後を CRuby で動かして比べる。`private` の名前や Kernel の関数の別名を呼べてしまう誤りは、これで見つけて直した
- `tests/programs/runtime_send.rb`・`tests/programs/move_counter.rb`

前からあった誤りも1つ直した。`K.public_send(:f)` の書き換え（`DispatchPass`）は、`private_class_method :f` にした `f` を呼んでいた。

## 見つけた Spinel との違い

- トップレベルの `def twice(x)` に、`5.send("twice", 2, 5)` のように引数の数を間違えて渡すと、CRuby は ArgumentError、Spinel は NoMethodError にする
