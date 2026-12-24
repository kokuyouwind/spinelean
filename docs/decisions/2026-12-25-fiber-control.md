# `Fiber.current`・storage・`transfer`・`Fiber#raise`・`kill` と、メソッドの中の `Fiber.yield` を読む（2026-12-25）

## 決めたこと

[2026-12-24-fiber.md](2026-12-24-fiber.md) の書き換えを広げる。本体を `Fiber.yield` で区切る作りはそのまま使い、`Eval.lean` は変えない。
足した書き方を使うファイルでだけ、代わりのクラス `Fiber` を、状態を細かく持つもの（`harness/source_rewrite_fiber_control.rb`）に替える。

| 書き方 | 読み方 |
| --- | --- |
| `Fiber.current`・`blocking?`・`Fiber.blocking { … }` | いま動いている Fiber を大域変数に覚える。main の Fiber も代わりのクラスの値にする |
| `Fiber[:k]`・`storage`・`Fiber.new(storage: …)` | Fiber ごとの Hash。作るときに、作った Fiber のものを写す。1度も書いていなければ `nil` |
| `f.raise(…)` | 止まっている `Fiber.yield` のところから、渡した例外で始める |
| `f.kill` | 同じ形で、どの `rescue` にも止められない例外で始める。`ensure` は動く |
| 本体に書いた `g.transfer(v)` | `Fiber.yield` と同じにそこで区切り、行き先を返す |
| 本体から `self` で呼ぶメソッドの中の `Fiber.yield` | 呼び出しを、変数の名前を替えたメソッドの本体に置き換える（`harness/source_rewrite_fiber_inline.rb`） |
| ほかの所の `Fiber.yield` | 動いたら対象外で止める。`resume` されていない Fiber（main など）なら `FiberError` |
| スレッドの中の Fiber | スレッドの本体を動かす間、main の Fiber を別のものにする |

### `transfer` の動かし方

1回の `resume`（か main からの `transfer`）を「持ち主」とし、その中で移っていく Fiber を1つのくり返しで順に動かす。移った先が終わると、持ち主の続きを動かす。

CRuby は、`resume` されていない Fiber が終わると、main から `resume` をたどった先に戻る。`transfer` で移った Fiber がさらに `resume` をすると、
そのたどり方は途中で切れていて、戻る先は持ち主と違う。はじめの案はここを持ち主に戻していて、ランダムな差分テストで見つかった。
つながっているかを覚え、切れているときは対象外で止める。

### 呼び出しをメソッドの本体に置き換える条件

- 呼び先の名前が、ファイルの中で1つの `def` だけにあり、シンボルとして出てこない（`alias`・`define_method`・`prepend` などがあれば使わない）
- `self` への呼び出しで、`Fiber.new` を書いたメソッドと同じクラスの、インスタンスのメソッド。トップレベルどうしでもよい
- 引数は必須のものだけ。本体に `return`・`yield`・`super`・lambda がなく、自分に戻ってこない。ブロックは `each`・`map` など、後まで持たないとわかっている呼び出しのものだけ
  （覚えたブロックが、呼び出しごとに新しいはずの変数を分け合ってしまうため）

## 対象外で止めるもの

- 動いている Fiber の `kill`、`kill` の後の `ensure` の中の `Fiber.yield`、ほかの Fiber を待っている Fiber への `raise`
- Fiber が呼ぶメソッドやブロックの中の `transfer`、外側の `resume` を待っている Fiber への `transfer`
- `Fiber#inspect`、`to_str` を持つかもしれない storage のキー、backtrace を渡す `raise`

`Fiber#storage=`、`Fiber.new(&:sym)`、`f&.raise`、本体の後まで変数を書き換えるくり返しのブロックは、これまでどおりファイルの全体を読まない。

## 見つけて直した誤り

- 本体の `rescue` の中の `f.raise`（引数なし）が、受け取った例外の投げ直しに変わっていた。受け手のある `raise` を分けていなかった
- 上の、`transfer` した先がさらに `resume` する形
- 置き換えるメソッドの引数に同じメソッドの呼び出しがある形（`go(go(3))`）と、変数を覚えたブロックを後まで残す形

## 確かめ方

- `harness/fiber_check.rb --control`（`make check` の `fiber-check`）: 3つの Fiber が、互いに `resume`・`transfer`・`raise` をし、外からも `kill` などをされるプログラムを
  ランダムに作り、CRuby と比べる。約 2,000 本で違いはなく、7割ほどは最後まで比べられた。残りは途中で対象外になり、そこまでは一致する。
  storage を写さない、例外を持ち主に渡さないなど、わざと入れた6種類の誤りはどれも見つかる
- `tests/programs/fiber_control.rb`: CRuby・Spinel・意味論が一致する
- `harness/source_rewrite_check.rb`: 書き換えの前後を CRuby で動かして比べる

## Spinel のテスト

Fiber を使う 186 本のうち、新しく 20 本が読めるようになった。16 本が期待どおりで、4 本は途中で対象外になる。読めなくなったものと、違う結果になったものはない。

読めないまま残る約 120 本の多くは、Thread（順によるもの）・`$!`・`cause`・GC など、Fiber のほかの理由がある。
