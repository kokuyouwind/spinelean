# `instance_exec`・Method の値・中身のわからない Proc を渡す形を読む（2026-12-24）

## 決めたこと

ブロックの self を替える `instance_exec`・`instance_eval` は、意味論が Proc の環境に self を持っているので、呼ぶときに環境の self を
替えれば表せる。`Eval.lean` に足すのはその呼び方と、これまで対象外だった「可変長引数のメソッドにブロックを渡す形」の2つだけにし、
残りは `harness/ast.rb` と、読む前の文面の[書き換え](2026-12-23-source-rewrite.md)で、いまの意味論の形にする。

### `instance_exec`・`instance_eval`

```ruby
tank.instance_exec(k) { |x| @level * x + 1 }
```

Proc の内部のメソッド `%exec(self, 引数…)` を呼ぶ形に読む。意味論は、Proc の環境の self を渡された値に替え（`rebindSelf`）、あとは
`call` と同じように本体を動かす（`procApplyO`）。`break`・`next`・`return` は、Proc の番地で行き先を決めているので、
Proc を作り直さずに呼ぶときだけ環境を替える。

ブロックの中のレシーバのない呼び出し（`twice`・`add(x)`）は、替わった後の self のメソッドになる。どのクラスの値が来るかは文面からは
決まらないので、このファイルでその名前を定義しているクラスと組み込みのクラスを、実行時に `is_a?` で順に調べて呼ぶ。どれでもなければ
意味論の対象外で止まる。インスタンス変数を書くと受け手が変わるので、これを使うプログラムのオブジェクトは全部ヒープに置く。

トップレベルに書いたレシーバのない `instance_exec` は、self が main になる。意味論に main の値はないので、`self` と `@x` を読むと
対象外で止まる印を self にする。

### Method の値

意味論が持つ Method は「必須の引数だけのメソッドを呼ぶ lambda」だけだった。`harness/source_rewrite_methods.rb`（`MethodPass`）が、
メソッドごとに Method を作る関数を置き、受け手のクラスで選んで呼ぶ文面に書き換える。

| 元の形 | 扱い |
| --- | --- |
| `o.method(:f)`・`public_method`・`K.method(:f)`・`method(:puts)` | 受け手のクラスで選んだ f を、同じ引数で呼ぶオブジェクト |
| `m.call`・`m.(…)`・`m[…]`・`&m`・`m.to_proc`・`m.curry` | 呼び出し |
| `m.arity`・`m.parameters`・`m.owner`・`m.receiver`・`m.name` | ファイルの def から決めた値。組み込みのメソッドのものは対象外で止まる |
| `m.super_method`・`m.unbind`・`K.instance_method(:f)`・`bind`・`bind_call` | 上のクラスの f。`harness/ast.rb` が `super` と同じく `K#f` を直接呼ぶ |

`inspect`・`==`・`hash`・`source_location` は、番地や同一性を見せるので対象外で止まる。
値オブジェクトの `==` と Hash のキーは意味論がもともと対象外にするが、オブジェクトをヒープに置くプログラム（`freeze`・`instance_exec` などを使うもの）では
番地で比べて違う値になるので、そのときだけ、対象外で止まる `==`・`hash` を定義に入れる。

### 中身のわからない Proc を組み込みのメソッドに渡す形

意味論の `Array#map` などが受け取るのは、文面に書いたブロックだけ。`xs.map(&f)` は、実行時に `xs` が組み込みのコレクションで `f` が Proc だと
分かれば `xs.map { |x| f.call(x) }` を動かす形に読む（`harness/ast_block_pass.rb`）。渡る値の数は、メソッドと受け手のクラスで決まるものだけにする。

### 可変長引数のメソッドに渡すブロック

`def f(*xs)` に `f(1, 2) { … }`・`f(1, 2, &p)` と渡す形を、意味論に足した。引数をまとめる配列の作り方は、ブロックなしの呼び出し（`invokeDefO`）と同じ。

## 読まないとき

- `instance_eval` に文字列を渡す形、ブロックの中の `def`、ブロックの中の `super`、合成した Proc・`curry` した Proc を渡す `instance_exec`
- `private`・`private_class_method`・`undef`・`define_method`・モジュールの `include`・`Object` を開く定義など、見つかるメソッドを文面から決められないファイルの Method
- Method の値の呼び出しに、キーワード引数を渡す形（`method(:Integer).call("z", exception: false)`）
- 実行時に名前が決まる `o.method(name)`、代入のメソッドの Method（`o.method(:x=)`）
- `Hash#map(&f)` などで f が lambda のとき（渡る値の数が、Hash のメソッドの作りで変わる）

## 確かめ方

- `harness/instance_exec_check.rb`（`make check` の `instance-exec-check`）: 受け手・ブロックの本体・呼び方をランダムに組み合わせ、CRuby・Spinel・意味論で比べる
- `harness/source_rewrite_check.rb`: 書き換えの前後を CRuby で動かして比べる
- `tests/programs/instance_exec_forms.rb`・`method_object_facts.rb`・`block_pass_unknown_proc.rb`・`tank_exec.rb`

## 見つけた Spinel との違い

- 組み込みの値への `instance_exec`・受け取った `&b` を渡す `instance_exec` で、ブロックの中の `break` は、CRuby では `instance_exec` を呼んだ所（`&b` ならブロックを書いた呼び出し）の値になるが、Spinel では LocalJumpError になるか、C のコンパイルに失敗する
- `attr_reader` が作ったメソッドの Method を `[1, 2].map(&m)` に渡すと、CRuby は ArgumentError、Spinel は値を返す

## 数

Spinel のテスト 16,921 本を、main（c6e099e0）とこの変更で1本ずつ比べた。前に一致していたもので、一致しなくなったものはない。

| 分類 | 前 | 後 |
| --- | ---: | ---: |
| 一致 | 4442 | 4618 |
| 不一致 | 0 | 0 |
| 仕様差 | 8 | 10 |
| fuel 切れ | 42 | 42 |
| 意味論の対象外 | 2346 | 2368 |
| 読めない | 10083 | 9883 |

同じ PR で入れた #519（意味論の対象外で止まる形を減らす）と、先に main に入った変更を合わせた後の数は docs/coverage/spinel.md にある（一致 5149、不一致 0）。上の「後」で一致していたもので、一致しなくなったものはない。
