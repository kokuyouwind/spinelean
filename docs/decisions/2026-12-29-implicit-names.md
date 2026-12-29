# Ruby が自動で呼ぶ名前のメソッドを持つクラスを、意味論で動かす（2026-12-29）

`to_str`・`to_ary`・`coerce`・`method_missing`・`respond_to?` などを定義したクラスのあるファイルは、組み込みに渡す場所を文面の書き換え
（`ConvertPass`・`ToAryPass`・`CoercePass`・`ToProcPass`・`MissingPass`）で囲めるときだけ読めていた。囲めないファイルは「クラスに使えない
メソッド名」で断っていて、Spinel のテストでは 199 本ある。

## 決めたこと

書き換えで読めないファイルだけ、組み込みが値に尋ねるところを意味論（`Eval.lean` の `implicitO`）で動かす。

1. `harness/ast_implicit.rb` が、読んだ AST の、組み込みが値に何かを尋ねうる呼び出しを、内部の呼び出し `%im(:種類, …)` で包む。
   これらの名前を定義したクラスには、印の `attr_reader :%implicit` を足す
2. 意味論は、印のあるクラスにだけ、これらの名前と演算子の定義を許す（`ClassMember.implicitOk`。
   演算子の定義は、読む側ではまだ使わない）
3. `%im` は、CRuby の `rb_check_funcall` と同じ順で値に尋ね（自作の `respond_to?`、メソッド、`respond_to_missing?`、`method_missing`）、
   変換した値で元の呼び出しをする

尋ねる順・回数・例外の文を CRuby と同じと言えない形は、対象外で止める。

| 種類 | 例 |
| --- | --- |
| `send`・`named` | `"a" + x`・`[1][x]`・`1 + x`・`x.no_such_name` |
| `ary`・`lone`・`block`・`block1` | `a, b = x`・`[x].each { \|a, b\| … }` |
| `puts`・`print` | `puts x` |
| `proc` | `f(&x)` |
| `eq`・`find` | `"a" == x`・`[…].include?(x)` |
| `none`・`one`・`absent`・`hooks`・`size` | 尋ねるとわかった値で止める所と、`super` した `method_missing`・`respond_to?` |

### ふだんの読み方を先に使う

`method_missing`・`respond_to?`・`respond_to_missing?` のあるファイルでも、書き換えた文面に尋ねる場所が残らなければ、前と同じ読み方をする。
定理を出したファイルの AST は変わらない。

### 考えたほかの案

- 書き換えを広げる: 199 本の多くは、値がどのクラスかが文面から決まらない。囲む文面が長くなり、尋ねる順も合わせにくい
- 評価器のすべての組み込みの分岐に、尋ねる処理を足す: 既存の補題のほとんどに「値が自作の変換を持たない」という前提が要る。
  `%im` に分ければ、これまでの呼び出しの意味は変わらない

## 効果

Spinel のテスト約17,000本を動かして、main の 79a10c44（PR #622 まで）と比べた。

- 新しく一致したテスト: 53本（「クラスに使えないメソッド名」で読めなかった199本のうち48本と、ほかの5本）
- 違う値: 0件
- 一致していたのに一致しなくなったテスト: 0件。`cmethod_chain_reachability.rb` は、ほかの処理と一緒に動かすと制限の20秒を超えることが
  ある。79a10c44 でも約18秒かかるテストで、単独で動かすと一致する

見直しの間に、main にも前からあった違う値を6種類直した。同じ値を出すか、対象外で止まる。

- `method_missing` を持つオブジェクトの `freeze`・`dup`・`clone`
- `to_ary` を持つオブジェクトを渡した `"%d" % x`
- 自作の `respond_to?` を持つオブジェクトの `inspect`（CRuby 4.0 は `instance_variables_to_inspect` があるかを尋ねる）
- キーワード引数を取る `method_missing` に行く `x[1]`・`x + 1` など
- `==` を持ち `<=>` を持たないオブジェクトを渡した `Rational#clamp`（CRuby は `lo <=> hi` の中で `==` を呼ぶ）
- Range を継承したクラスの `initialize` の中の `super(first, last)` の値（CRuby は nil）

## 残り

199 本のうち 140 本は対象外で止まり、9 本は読めない。1本は、100,000 回のループで時間切れになる。止まる理由の多くは、この題材の外にある。

| 理由 | 本数 |
| --- | --- |
| 標準ライブラリの `require`（socket など） | 14 |
| 可変長・省略できる引数を持つ `Proc` やメソッドの形 | 約 10 |
| String でない値をパスに渡す | 4 |
| Integer・String・Symbol でない Hash のキー | 3 |
| `freeze` を定義したクラス | 3 |
| `IO.pipe` | 3 |
| 引数を変換するあいだに受け手が変わる | 2 |
| ほか | 1〜2 本ずつ |

クラスの関数（`def self.to_str`）と、自作の `class`・`equal?` は読まない。

## 検査

- `harness/implicit_name_check.rb`（`implicit-name-check`）: 変換のメソッドの返す値・`method_missing`・`respond_to?` の形と、組み込みの呼び出しを
  乱数で組み合わせ、CRuby と意味論を比べる
- `harness/implicit_table_check.rb`（`implicit-table-check`）: 組み込みのメソッドと引数の位置の表を総当たりする
