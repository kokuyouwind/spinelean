# 組み込みのクラスの継承の書き換えの見直し（2026-12-27）

[組み込みのクラスの継承の残りを読む](2026-12-27-core-inheritance.md)書き換えを入れた後で、差分の全体を、書いた側の前提を渡さずに見直した。
CRuby と違う値になる形が 54 種類見つかった（前からあったものを含む）。書き換えだけを直し、`Eval.lean` と定理の主張は変えない。

## 決めたこと

直し方は2つに分けた。同じ値になると言えるものは直し、言えないものはファイルを読まない。

| 形 | 前の誤り | 直した後 |
| --- | --- | --- |
| 例外クラスの `class << self` の中の `def` | インスタンスのメソッドとして扱った | クラスの関数として扱う |
| 例外に渡した値を、後で書き換える（`e = K.new(s); s << "b"; e.message`） | 作ったときの文面のまま | 対象外で止める（下の節） |
| `to_s` が読む値を、`instance_variable_set` や include したモジュールが変える | 作ったときの文面のまま | 呼ばれるたびに計算する |
| 改行のある文面の `inspect` | 空白が1つ多い | CRuby と同じ `#<K:"a\nb">` |
| 凍結した例外を rescue の中で raise する | `cause` が付いた | 付けない |
| 例外クラスの本体の中の `raise new("w")` | `cause` が消えた | 付ける |
| `initialize` がブロックを使うクラスの `def self.new(m) = super`、引数を取る `to_s`、値を使う `freeze`、`&:frozen?` など | ブロックが消える、別の値になる | 読まない |
| `$stdout.puts e` | 自分の `to_s` を呼ばない | 自分の `to_s` を持つ例外なら、対象外で止める |
| `instance_eval` のブロックの中の、トップレベルのメソッドと同じ名前・self を使うトップレベルのメソッド・後で呼ぶ手続き・引数の既定値 | 受け手のメソッドを呼ぶ、後の受け手を見る | 読まない |
| 継承したクラスの値だと言えない受け手の `x.instance_eval { size }` | NameError が NoMethodError になる | その名前を持つクラスの値かを調べ、違えば対象外で止める |
| `x.instance_exec(i += 1) { size }` | 引数の式が動かない | 動かす |
| 改行のある `rescue` の式 | 文字列の中の改行が消える | 改行を消しても同じ式だけを読む |
| 配列でない値の `super(*x)` | NoMethodError になる | `[*x]` にしてから渡す |
| String を継承したクラスの `to_ary`、Array を継承したクラスの `to_a` | `puts`・`[*x]` が呼んだ | 呼ばない |
| `name` や `to_s` を定義したクラスの private の `new` | 文面のクラスの名前が違う | 読まない |
| private にしたモジュールの関数を呼ぶ | 文面が `class M` になる | `module M` |
| ブロックを渡して作る例外クラスの写し（`e.dup`） | ArgumentError になる | 写す |

## 例外の文面

前は、例外を作ったときに `to_s` を1度だけ計算し、その文字列を例外の文面にしていた。CRuby は `message` を読むたびに、渡した値の `to_s` を呼ぶので、
値を後で書き換えると食い違う。はじめは、渡した値が後で書き換わるファイルを探して断ろうとした。`t = [s]; t[0] << "b"`、`grow(s)`、`s.append_as_bytes("b")` のように
書き換える道はいくつもあり、並べるたびに抜けが見つかった。

そこで、先に計算するのをやめた。

- 渡した値は、変換せずにそのまま組み込みの例外に渡す。意味論はもともと、後で変わりうる String・配列・オブジェクトを例外に渡す形を、対象外で止める。
  書き換えの側で「変わらない」と判断する必要がない
- 自作の `to_s` は、いつも呼ぶところに書き出す。作ったときの計算で済ませる判定（`settled_text`）は消した

違う値にならないのに対象外になったものは、Spinel のテストに3本ある（`flat_map_on_boxed_receiver.rb`・`interp_exception_conversion_lifetime.rb`・
`class_macro_after_call_of_a_method_calling_super.rb`）。

## 残り

- `K.new.zip`（ないメソッド）で、K が `def self.name` を定義しているとき、NoMethodError の文面のクラスの名前が CRuby と違う。書き換えでなく意味論の側の食い違いなので、
  次に `Eval.lean` を変える PR で直す

## 検査

- `harness/core_inheritance_check.rb` に `--kind shown`（例外の作り方と文面を読む場所）と `--kind evals`（`instance_eval` のブロック）を足し、`classes` と `rescues` にも上の形を足した。
  直す前のコードでは4つとも落ちる
- `tests/programs/` に `exception_shapes.rb`・`exception_class_constant.rb`・`exception_late_text.rb`・`exception_copy_after_block.rb`・`core_subclass_edges.rb`・`private_module_function_message.rb`
