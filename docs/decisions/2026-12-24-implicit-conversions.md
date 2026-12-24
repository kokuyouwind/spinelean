# 例外クラスの本体・ふつうのクラスの `to_ary`・`==` の定義し直しを読む（2026-12-24）

## 決めたこと

Ruby が中で呼ぶメソッドのうち、[2026-12-24-implicit-callers.md](2026-12-24-implicit-callers.md) で残した3つを、書き換えで読む。
意味論（`Eval.lean`）は変えない。

1. **本体のある例外クラス**: `initialize`・`message`・`to_s`・ふつうのメソッドとインスタンス変数
2. **`to_ary` を定義したクラス**: `[1] + w`・`a, b = w`・`puts w` など、組み込みが配列に変換するところ
3. **組み込みのクラスの `==` の定義し直し**: `a == b`・`a != b` と、数の右辺に書いた値との比較

### 例外クラスを、空の例外クラスと中身のクラスに分ける

意味論の例外の値は、クラス・メッセージ・cause だけを持つ。そこで、例外クラスを2つに分ける。

```ruby
class Shortage < StandardError
  attr_reader :lack

  def initialize(lack)
    super("short by #{lack}")
    @lack = lack
  end
end

raise Shortage.new(3)
# rescue Shortage => e の後で
e.lack
```

書き換えた後は次のようになる（見やすく並べ直した）。

```ruby
class Shortage < StandardError; end
class Shortage__sr_error < Exception__sr_error   # 本体はもとのまま
  # …
end

raise Shortage__sr_error.new(3).__sr_error       # 空の例外を作り、中身のオブジェクトを持たせる
__sr_error_of_lack(e).lack                       # e が Shortage なら、中身を取り出してから呼ぶ
```

中身を置く場所は、意味論の例外の値が cause を置くところ。`cause` を読むファイルでは、そこに、中身と cause の両方を持つオブジェクトを置き、
`raise` のたびに CRuby の決まり（まだ cause がないときだけ `$!` を持つ、自分自身は持たない、循環は無視する）を文面に書き出す。

- 意味論の例外の値にインスタンス変数を足す案は採らなかった。`Eval.lean` と、例外を開く補題を全部作り直すことになる
- 例外をふつうのクラスのオブジェクトにする案は、`rescue` の節の選び方と、組み込みが投げる例外との混ざり方を写せない

### 組み込みが `to_ary` を呼ぶところを、文面に書き出す

`def to_ary` の名前を `__sr_to_ary` に変え、呼ぶところを関数にする。`[1].concat(w)` は `__sr_ary_concat_1([1], w)` になり、関数の中で
「w が配列でなければ `__sr_to_ary` を呼ぶ。配列でも nil でもない値が返れば TypeError」と書く。`flatten`・`join`・`transpose` は要素も変換する。
変換の順、凍結を調べる順、エラーの文面も CRuby に合わせる。

書き出せない操作（引数が2つ以上のブロックに、中身のわからない値を渡す形・`sort`・`flat_map`・`to_h`・`assoc` など）があれば、ファイルを書き換えない。

### `==`

`a == b` を、a のクラスごとの定義と組み込みの `==` の呼び分けにする。`a != b` は `!(a == b)` にする。
組み込みの `==` に進んだときも、次の2つに気をつける。

- `2.5 == x` は、x が数でなければ `x == 2.5` を呼ぶ。定義し直した `==` がここで動く
- 配列・Hash・Struct どうしの `==` は、要素の `==` を呼ぶ。要素に定義し直したクラスの値がありうるので、意味論の対象外で止める

`case`・`include?`・`index` など、`==` や `===` を中で呼ぶ操作のあるファイルは、前と同じく断る。

## 書き換えないとき

- `backtrace`・`full_message`・`instance_variable_get`・`define_method` などで、例外の中身を外から見るか変えるファイル
- `dup`・`clone`・`freeze` を例外かもしれない値に呼ぶ形、例外のクラスを値として渡して `new` する形、`x.exception("m")`
- 例外クラスに `to_str`・`backtrace` など、例外がもともと持つほかの名前を定義する形
- `to_ary` が private か protected の形、`==`・`hash`・`<=>` も定義するクラスの `to_ary`
- `to_str`・`to_int`・`to_hash`・`coerce`。`to_ary` と同じ方法で読めるが、まだ作っていない

## 確かめ方と、見つけて直した誤り

- `harness/implicit_method_check.rb`（`make check` の `implicit-method-check`）が、3つの形のランダムなプログラムを、書き換えの前後の CRuby と意味論で比べる。
  種を変えた 4,800 本で違い 0 本（3,918 本が意味論まで一致し、残りは読めないか、意味論の対象外）
- `harness/source_rewrite_check.rb` を Spinel のテスト全部に流す。作っている途中で、例外の書き換えに 15 本、`to_ary` の書き換えに数本の違いが見つかった。
  定義より前に使うクラス、`KeyError` に渡す `receiver:`、開き直した組み込みの例外クラス、`concat` に自分自身を渡す形などで、全部直した
- テストプログラム: `error_state.rb`・`to_ary_operands.rb`・`reopened_equal.rb`・`withdraw_shortage.rb`
- `withdraw_shortage.rb` には、投げた側の値が捕まえた側に届くことの定理をつけた（`lean/SpinelSem/Specs/WithdrawShortage.lean` の `need_spec`）

Spinel との違いを2組見つけ、報告の下書きを作った（`spinel_bug_to_ary_operands.rb`・`spinel_bug_reopened_nil_equal.rb`）。

## 結果

`harness/coverage.rb spinel`、16,921 本。前後とも、#524 までを含む main の意味論で数えた。

| 分類 | 前 | 後 |
| --- | ---: | ---: |
| 一致 | 5247 | 5294 |
| 不一致 | 0 | 0 |
| 仕様差 | 10 | 10 |
| 意味論の対象外 | 2047 | 2056 |
| 時間切れ（fuel） | 47 | 47 |
| 読めない | 9570 | 9514 |

#528・#529 を取り込んだ後は、読み方が変わる 64 本だけを main（868d9263）と比べた。51 本が新しく一致し、9 本が意味論の対象外、4 本は読めないまま。
一致していたテストで、一致しなくなったものはない。`docs/coverage/spinel.md` は、main の上でまとめて数え直す。
