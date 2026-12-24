# 組み込みのクラスの initialize を置き換える形を読む（2026-12-25）

## 背景

開き直した組み込みのクラスの残り（[2026-12-25-range-walk.md](2026-12-25-range-walk.md)）のうち、`prepend` だけが理由で読めない Spinel のテストが 79 本あった。
多くは、`Array`・`Hash`・`String`・`Range` の `initialize` に、既定値やキーワードを足すモジュールを重ねるもの。

```ruby
module ZeroFilled
  def initialize(size = 0, value = 0) = super
end
Array.prepend(ZeroFilled)
Array.new(3) # => [0, 0, 0]
```

意味論の `Array.new` は initialize を呼ばずに配列を作るので、直接には読めない。

## 決めたこと

`Eval.lean` は変えず、読む前に書き換える（`harness/source_rewrite_core_init.rb` の `CoreInitPass`）。

- `new` は、空の値を作って、いちばん外の initialize に渡す。initialize は、作りかけの値を1つ目の引数で受け取る関数にする
- `super` は、その内側の initialize の関数か、組み込みの initialize の代わりの文面（`replace` など）にする
- initialize が何枚重なっているかは実行中に変わるので、`$__sr_init_Array` などの隠れた変数に持ち、呼ぶときに見て選ぶ。
  トップレベルの `new` のように、文面だけから決まるところは直接呼ぶ

| 形 | 読み方 |
| --- | --- |
| `K.prepend(M)`、`class K; prepend M; end` | M の initialize をいちばん外に重ねる |
| `class K; def initialize(…)` | 組み込みの initialize の代わりにする。中の `super` は Object の initialize に届き、引数があれば ArgumentError |
| `String.new("a", capacity: 1)` | キーワードがあれば、CRuby は initialize を呼ばずに String を作る。その通りにする |
| `*args`・`**opts`・`&block` | 数や中身を実行時に見て分ける。空の `**opts` は渡さない |
| 引数の数が合わない呼び出し | 元の数で ArgumentError にする |

次の形は読まない（今までどおり、読めないと知らせる）。

- 組み込みのクラスを値として扱い、`new` がどのクラスのものか文面から決まらないもの（`k = Array; k.new`、`[Array].map(&:new)`、`Array.send(:new)`）
- そのクラスを継承したクラスがあるもの、`new` を自分で定義したもの
- モジュールが値として見えるもの（`Array.ancestors` など）、Time・Fiber の initialize

## 確かめ方

- `harness/core_reopen_check.rb --kind init`（`make check` の `core-reopen-check`）: initialize の引数の形・super の書き方・呼び方をランダムに
  組み合わせて、書き換えの前後の CRuby と意味論で動かし、出力を比べる
- 仕様の証明: `lean/SpinelSem/Specs/ZeroFilledRows.lean`

ランダムな検査が見つけた、CRuby の決まり: 開き直した `Array#initialize` の `super` は組み込みの initialize に戻らない。
`String.new` はキーワードがあると initialize を呼ばない。ブロックがあれば `Array.new(n, v)` の `v` は使わないが、`n` が数でないときの例外は変わる。

## 結果

Spinel のテストで、読み方が変わったのは 29 本。最後まで一致したものが 23 本増え、途中で意味論の対象外になるもの（そこまでは一致）が 3 本。
残りの 3 本は、ほかの理由で読めないまま。不一致と、読めなくなったものはない。

## 残り

`prepend` が理由の残りは、組み込みの普通のメソッド（`size`・`fetch` など）を条件つきや何枚も重ねるもの、`private`・`==`・`[]` を重ねるもの、
Object や Kernel に重ねるもの。重なりを実行中の数で持つ仕組みは、普通のメソッドにも使える。
