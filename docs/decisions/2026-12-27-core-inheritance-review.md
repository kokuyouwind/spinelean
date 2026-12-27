# 組み込みのクラスの継承の書き換えの見直し（2026-12-27）

[組み込みのクラスの継承の残りを読む](2026-12-27-core-inheritance.md)書き換えを入れた後で、差分の全体を、書いた側の前提を渡さずに見直した。
CRuby と違う値になる形が 39 種類見つかった（前からあったものを含む）。書き換えだけを直し、`Eval.lean` と定理の主張は変えない。

## 決めたこと

直し方は2つに分けた。同じ値になると言えるものは直し、言えないものはファイルを読まない。

| 形 | 前の誤り | 直した後 |
| --- | --- | --- |
| 例外クラスの `class << self` の中の `def` | インスタンスのメソッドとして扱った | クラスの関数として扱う |
| 例外に渡した値を、後で書き換える（`e = K.new(s); s << "b"; e.message`） | 作ったときの文面のまま | 読まない（下の節） |
| `to_s` が読む値を、`instance_variable_set` や include したモジュールが変える | 作ったときの文面のまま | 呼ばれるたびに計算する |
| 改行のある文面の `inspect` | 空白が1つ多い | CRuby と同じ `#<K:"a\nb">` |
| 凍結した例外を rescue の中で raise する | `cause` が付いた | 付けない |
| 例外クラスの本体の中の `raise new("w")` | `cause` が消えた | 付ける |
| `initialize` がブロックを使うクラスの `def self.new(m) = super`、引数を取る `to_s`、値を使う `freeze`、`&:frozen?` など | ブロックが消える、別の値になる | 読まない |
| `$stdout.puts e` | 自分の `to_s` を呼ばない | 自分の `to_s` を持つ例外なら、対象外で止める |
| `instance_eval` のブロックの中の、トップレベルのメソッドと同じ名前・後で呼ぶ手続き・引数の既定値 | 受け手のメソッドを呼ぶ、後の受け手を見る | 読まない |
| 継承したクラスの値だと言えない受け手の `x.instance_eval { size }` | NameError が NoMethodError になる | その名前を持つクラスの値かを調べ、違えば対象外で止める |
| `x.instance_exec(i += 1) { size }` | 引数の式が動かない | 動かす |
| 改行のある `rescue` の式 | 文字列の中の改行が消える | 改行を消しても同じ式だけを読む |
| 配列でない値の `super(*x)` | NoMethodError になる | `[*x]` にしてから渡す |
| String を継承したクラスの `to_ary`、Array を継承したクラスの `to_a` | `puts`・`[*x]` が呼んだ | 呼ばない |
| `name` や `to_s` を定義したクラスの private の `new` | 文面のクラスの名前が違う | 読まない |

## 例外の文面が変わらないと言う判定

例外の文面は、作ったときに1度だけ計算して写す。CRuby は `message` を読むたびに、渡した値の `to_s` を呼ぶ。はじめは、渡した変数を名前で追い、
後の `<<` を探したが、`t = [s]; t[0] << "b"` や `grow(s)` のように、別の道から書き換える形を拾えなかった。書き換える道を並べても、必ず抜ける。

そこで判定を逆にした（`harness/source_rewrite_error_texts.rb`）。渡す値が、リテラルや式展開のように作ったばかりだと言えないか、例外が値を持つときは、
ファイルの中の「中身を書き換える操作」の相手が、全部、ほかから見えない入れ物だと言えるときだけ読む。入れ物は、リテラルだけを入れ、
受け手か出力にだけ使う変数を指す。

このため、違う値にならないのに読めなくなったものが、Spinel のテストに 12 本ある（`exception_self_new_super.rb` など）。

## 残り

- `K.new.zip`（ないメソッド）で、K が `def self.name` を定義しているとき、NoMethodError の文面のクラスの名前が CRuby と違う。書き換えでなく意味論の側の食い違いなので、
  次に `Eval.lean` を変える PR で直す

## 検査

- `harness/core_inheritance_check.rb` に `--kind shown`（例外の作り方と文面を読む場所）と `--kind evals`（`instance_eval` のブロック）を足し、`classes` と `rescues` にも上の形を足した。
  直す前のコードでは4つとも落ちる
- `tests/programs/` に `exception_shapes.rb`・`exception_class_constant.rb`・`exception_late_text.rb`・`core_subclass_edges.rb`
