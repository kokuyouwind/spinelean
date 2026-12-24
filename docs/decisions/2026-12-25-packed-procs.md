# 呼び出し元がわからない proc と、`class_eval`・フックの本体を読む（2026-12-25）

## 背景

読めない Spinel のテストのうち、理由が「引数（`*r`・キーワード・`&b`）」のものと「`eval`・`class_eval` など」のものを数え直した。
引数の残りの多くは、配列や Hash に入れた proc のように、どこから呼ばれるかが文面から決まらないものだった。`class_eval` の残りの多くは、
モジュールのフック（`included` など）の中か、文面に書いた文字列を渡すものだった。中身が実行時に決まる文字列の `eval` は、読まない。

## 決めたこと

`Eval.lean` は変えず、読む前の書き換えで読む。

### 呼び出し元がわからない proc（`source_rewrite_packed_procs.rb` の PackedProcPass）

ProcPass は、proc が通る道を文面からたどれるときに、呼ぶところごとに引数の数を合わせる。たどれないときは、ファイルの中の proc を全部
「値を1つの配列で受け取る」形にそろえ、呼ぶところも全部、配列を1つ渡す形にする。どの proc がどこへ行っても、受け渡しが合う。

```ruby
fs = [->(a, b = 1) { a + b }]     fs = [->(xs) { … xs を a と b に分ける … }]
fs[0].call(3)                     fs[0].call([3])
```

- 呼び出し元ごとに書き換えを変える案は採らなかった。1つの proc が2つの呼び方を受けると、合わせようがない。
- 受け手が proc か、自作の `call` を持つオブジェクトかわからないときは、動かすときに `is_a?(Proc)` で分ける。
- 組み込みのメソッドに直接渡したブロックは、そのままにする。`curry`・`define_method`・`ObjectSpace` のように、文面に見えないところで
  proc を呼ぶか作るものがあるファイルは断る。

### キーワード引数で呼ぶ Method の値（`source_rewrite_method_keywords.rb` の MethodKeywordPass）

`method(:f)` を、同じ引数を渡して `f` を呼ぶ lambda にする。`f` が1つの def に決まり、`owner`・`arity`・`==` など
Method に固有のことを聞かないファイルに限る。

### `class_eval`（`source_rewrite_eval_bodies.rb` の EvalTextPass・EvalBlockPass）

- 文面に書いた文字列は、`class_eval do … end` か、クラスの開き直しに直す。`each` で文面に並べた値をくり返して
  `class_eval "def #{n} …"` とするものは、くり返しの分だけ並べる（`source_rewrite_define_method.rb`）。並べられないものは、そこまで動いたら
  意味論の対象外で止める。
- ブロックは、クラスの本体の文にする。クラスの本体とは、ローカル変数・可視性・定数の探し方が違う。ローカル変数は名前を変え、
  可視性は元に戻す語を足し、定数の行き先が変わりうるときは断る。
- トップレベルの `K.class_eval do … end` は、クラスの開き直しにする。外のローカル変数を使うときは、その変数をグローバル変数にする。
- メソッドや条件の中の `K.class_eval { def … }` は、条件の中の def（DynamicDefPass）と同じに扱う。

### フックの本体（`source_rewrite_hook_bodies.rb` の HookBodyPass）

`included`・`extended`・`prepended`・`inherited`・`append_features`・`extend_object`・`prepend_features` の本体を、フックが動くところの文にする。
動くところが文面から全部わかるときに限る。`harness/ast.rb` がそのまま読めるフックは書き換えない（読み方が変わると、既存の証明の対象が変わるため）。

### `extend Enumerable` したクラス（`source_rewrite_class_enumerable.rb` の ClassEnumerablePass）

クラス自身の `each` を呼ぶクラスを1つ足し、`C.map` を `C__sr_each.new.map` にする。`C` を名前で受け手にするところだけで使うファイルに限る。

## 効果

演算子の定義・組み込みクラスの継承・`respond_to?` などのまとめの後と比べて、Spinel のテストで新しく読めたのは 78 本。CRuby と一致 71、
意味論の対象外 6、Lean の側で読めない 1。前から読めて読み方が変わったのは 8 本。不一致と、読めなくなったものはない。
`docs/coverage/spinel.md` は、ほかの PR とまとめて数え直す。

## 確かめて見つけた誤り

書き換えの前後を Spinel の全テストで比べると、読めないままのテスト 19 本で、書き換えた文面が元と違う動きをした。どれも直した。
テストが読めないままなので結果には出なかったが、ほかのプログラムなら違う読み方になりうるものだった。主なものは次のとおり。

- 文字列のまま残る `class_eval` の中の名前と、名前を替えたローカル変数が合わなくなる
- フックの本体の定数が、`include` したクラスの同じ名前の定数を指す
- クラスでないオブジェクトの `class_eval`（NoMethodError になる）を、本体だけの文にする
- `require` したライブラリのメソッドに渡したブロックを、配列で受け取る形にする

## 残り

- `parameters(lambda:)`、文面から決まらない `exception:`、`Kernel.warn(uplevel:)`、キーワード引数を持つ、呼び出し元がわからない proc の一部
- `included do … end` を自作する書き方（ブロックをモジュールの変数に入れて、後で `class_eval(&b)` に渡す）、条件の中で動くフック、
  `class_eval` のブロックの中の値つきの `next`、文字列の中の `__FILE__`

## ほかの変更と合わせて見つけた誤り

Spinel のテストを2本ずつつなげて CRuby と比べて見つけ、直した（例は `harness/rewrite_mix_check.rb` の `FIXED`）。

- `fs.map(&:call)` の `:call` は、配列で引数を受け取る形になった Proc を、元の形のまま呼んでいた。いまは配列で呼ぶ。`&:arity`・`inject(:>>)` のように
  Proc の形が見えるほかの名前は、読まない
- `o.__send__(m)` の `m` が、トップレベルの `def` と同じ名前（`find`・`count` など）になると、`o` が Array でもトップレベルの `def` を呼んでいた。
  いまは、同じ名前の組み込みのメソッドがある受け手では、そちらを呼ぶ（この変更の前からあった誤り。`harness/source_rewrite_send.rb`）
