# クラスの表の読み方で、クラスとメソッドの情報に答える（2027-01-02）

クラスの表を使う読み方（[2027-01-01-class-world-reader.md](2027-01-01-class-world-reader.md)）で、
[2027-01-02-world-outside.md](2027-01-02-world-outside.md) の後も途中で対象外に止まっていた Spinel のテスト 2,217 本から、次の題材を選んだ。
最後まで動いて CRuby と同じになるテストが 72 本増えた。違う値は 0。前から一致していたテスト 1,803 本のうち、
4 本（alias_captured_visibility_builtin_chain.rb・class_body_send_constants_at_point.rb・prune_unnamed_listing_symbol.rb・
send_splat_class_method_past_literal_cap.rb）は、下の一覧の順の
見張りで止まるように変わった。

## 答えるようにしたもの

- メソッドの一覧: `methods`・`public_methods`・`private_methods`・`protected_methods` と、`instance_methods` などの引数なしの形
- `Method#parameters`・`UnboundMethod#parameters` と、`define_method` で作ったメソッドの `arity`・`parameters`
- `private_constant`・`public_constant`。`constants`・`K::X`・`defined?(K::X)` にも効く
- 引数なしの `constants` の、上のクラスと include したモジュールの分
- クラスとモジュールの `freeze`・`frozen?` と、凍結した後に変えるときの FrozenError
- シングルトンクラスの表示（`#<Class:K>`）
- 組み込みのメソッドの `instance_method`
- `respond_to_missing?` のあるオブジェクトの `method`

## 名前の一覧の順

CRuby の名前の一覧の順は、中の表の置き方で決まり、書いた順とは限らない。意味論は、要素が2つ以上の一覧を返すところで止める（`wCore`）。
`send` や `Method#call` から呼んでも同じ。

`sort`・`size`・`include?`・`-` の右など、順によらない使い方だけは、読む側（`mark_order`）が見分けて、`send` でなく `sendany` で呼ぶ。
間にブロックを渡すときは、例外も出さず、外に何も残さない式に限る（`PURE` の表と要素の型で調べる）。ブロックが何かを残したり、途中の要素で例外を
出したりすると、順が見えるため。使い方を見分けるのに使うメソッドを、ファイルが組み込みのクラスに定義し直しているかもしれないときは、`send` のまま。

## 止めるもの

- クラスに自作の `inspect`・`to_s`・`name` があるときの FrozenError。文面にその値が入るため
- 組み込みのメソッドの `arity`・`parameters` と、省略できる引数や `*r` を持つブロックから `define_method` で作ったメソッドのもの
- Object のほかの組み込みのクラスを継承したクラスの、全部のメソッドの一覧
- 凍結したクラスに、引数の数や形の合わない呼び方をしたとき。CRuby が凍結より先に調べるものは、メソッドごとに違うため
- クラスのシングルトンクラスのクラス変数の一覧

## 前からの違いを直したもの

- クラスのシングルトンクラスに `instance_method`・`method_defined?` などを呼ぶと、クラスのインスタンスのメソッドも探していた。
  上のクラスのシングルトンクラス、Class、Module、Object の順に探すようにした
- `module_function` をモジュールの外から呼ぶと、private のメソッドなので NoMethodError になる

## 確かめたこと

- `harness/world_check.rb` に、メソッドの一覧と、この記録の題材だけのプログラムを足した。前からの違いの1つ目は、この検査で見つけた
- `tests/class_world/reflection.rb`・`tests/class_world/reflection_edges.rb`
