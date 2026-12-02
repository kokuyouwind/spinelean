# 段階42: Data・module の include・Struct の to_h・members・each（2026-12-02）

docs/roadmap.md の L1 の続き。L1 の残りだった `Data` と module の include、段階41 で残した Struct の `to_h`・`members`・`each` を
意味論と BalasRuby に足した。範囲は決定カードの推奨案（「Data・include・Struct の追加」。module の関数 `def self.f` と `M::K` は次）で進めた。
`Correct.lean` の主張の文面と凍結した主張（`DenoteCorrect`・`RunDenoteCorrect` など）は変えていない。証明も、凍結していない補題
`isAVH_reserved` の既定の引数（`is_a?(Data)` もヒープを見るので「Data でない」を足した。具体的なクラス名なら自動で示す）のほかは直していない。

CRuby 4.0.4 と Spinel（固定したタグ）で、下の形の出力・例外クラス・メッセージが一致することを先に確かめた（`tests/programs/data_module.rb`）。

## Data

### 何をしたか

- `Syntax.lean`: `ClassDef.data : Bool`（`struct` にメンバーの名前を置き、これを true にする）
- `Eval.lean`:
  - ヒープの印 `HeapObj.dataC C xs`（Struct の `strct` と同じく、クラスの定義を実行したときヒープの末尾に置く）。`userParent` は "Data"、
    祖先は C・（include したモジュール）・Data・Object・Kernel・BasicObject。`structMembersH` は Data のクラスにもメンバーを返すので、
    `==`（`eqH`）・表示は Struct と同じ道を通る。表示の頭だけ `#<data C x=1, y=2>`（`structHead`・`isDataH`）
  - `dataMethods C xs`: `initialize`（Struct と同じ本体。既定値はなく、引数の数の誤りは `dataArityMsg` で
    `missing keyword: :y`・`missing keywords: :x, :y`・`wrong number of arguments (given 3, expected 0..2)`）・メンバーの読み出し
    （書き込みはない）・`to_h`・`members`・`to_s`・`inspect`・`with`
  - `with(%kw)`: `harness/ast.rb` は `v.with(x: e, ...)` を Hash を1つ渡す呼び出しに読む。本体は「Hash のキーのうちメンバーの数 = Hash の大きさ」
    なら `C.new(%kw.fetch(:x, @x), ...)`、そうでなければ意味論の対象外（`outOfModelE`）。新しいオブジェクトを作るのは Ruby と同じ
- `harness/ast.rb`: トップレベルの `C = Data.define(:a, ...)`（`do ... end` の中の `def` と `include`）と `class C < Data.define(:a, ...)`。
  `C.new(a: e, ...)` は、キーがメンバーを前から順に並べたもの（後ろが欠けてもよい）なら位置の引数と同じに読む。順が違うキーは読まない
  （値の評価の順を変えずに位置の引数へ直せないため）。`v.with(k: e, ...)` は Symbol のキーで重ならないものだけ読む
- テストプログラム: `data_module.rb`、`data_vec.rb`（定理の対象。`Specs/DataVec.lean`）

### 決めたこと

- **Data のオブジェクトもヒープに置き、メンバーをフィールド `@x` に持つ**（Struct と同じ）。書き込みのメソッドがなく、本体にインスタンス変数を
  書かせないので、作った後に変わらない（Ruby の Data は freeze されている。変える手段がないので freeze は観測できない）
- `with` の引数の数の誤り（位置の引数）や、メンバーでないキー（`unknown keyword: :z`）は、意味論の対象外にした（CRuby と Spinel は ArgumentError で
  一致する。メッセージを作るには Hash のキーの差を表示する必要があり、今回は入れない）
- Data のメンバーに `with` などの Data がすでに持つ名前は使わない。本体で `to_h`・`members`・`with`・`to_s`・`inspect`・`each`・`to_a` を定義し直さない
- `C.members`（クラスのメソッド）・`eql?`・`hash`・`deconstruct` は入れていない

## module の include

### 何をしたか

- `Syntax.lean`: `ClassDef.isModule : Bool`、`ClassDef.includes : List String`（本体に書いた順）
- `Eval.lean`:
  - モジュールの定義は、本体の `def` を `M#m` の名前でメソッド表に入れ、印 `modMarker M`（`M%module`）を置く。インスタンスは作らない
  - `include M` を書いたクラスは、本体のメソッドの後に、モジュールのメソッドを `C#m` の名前で写したものを並べる（`ClassDef.inclMethods`。
    後に include したモジュールが先）。その後ろに Struct・Data が作るメソッドか、継承したクラスのメソッド。これは Ruby の祖先の並び
    `C, (後の)M2, M1, P, ...` と同じ順で、メソッド表の先にあるものが見つかる。モジュールのメソッドは `self` をクラスのオブジェクトにして動くので、
    写せばそのクラスのメソッドとして正しく呼べる（中でレシーバなしに呼ぶ名前は、そのクラスで探す）
  - ヒープの印 `HeapObj.incl C Ms`（include したクラスだけ）。祖先（`ancestorsH`）はクラス自身の直後にモジュールを入れる（`withIncl`）ので、
    `is_a?(M)` と `rescue` が見る祖先が Ruby と同じ
  - `ClassDef.ok`: モジュールの本体は `def` だけで、`initialize`・`&blk`・インスタンス変数への代入・`==`・`!=`・Struct や Data が作るメソッドの名前を
    書かない（`ClassMember.moduleOk`）。include するのは前に定義したモジュールで、重ならない。Struct・Data のクラスに include するモジュールは、
    メンバーの読み書きと同じ名前のメソッドを持たない。組み込みのクラスを開く形と例外クラスには include しない。クラスとモジュールで同じ名前を使わない
- `harness/ast.rb`: トップレベルの `module M ... end` と、クラス・Struct・Data の本体の `include M`。モジュールのメソッドの中で
  レシーバなしに呼ぶ名前は、モジュール自身のメソッドと、それを include したクラス（と祖先）のメンバーの名前を `self.m` に読む。
  `M.new`・`def self.f`・モジュールの中の `include`・モジュールの開き直しは読まない
- `Print.lean`・`SpinelRun.lean`: `module M`・`include M`・`Data.define` の表示と JSON の読み書き

### 決めたこと

- **include はクラスの定義のときにメソッドを写す**。Ruby はメソッドを呼ぶたびに祖先をたどるが、BalasRuby ではモジュールを前に定義し、
  開き直さない（ast.rb と `ClassDef.ok` が断る）ので、定義のときに写しても呼ばれるメソッドは同じになる。継承（段階40）と同じやり方
- **モジュールのメソッドはインスタンス変数に代入しない**。代入すると、そのクラスのオブジェクトをヒープに置く必要があるか（`ClassDef.mutable`）が
  モジュールにも依存する。読むのはよい
- **`to_s`・`inspect` をモジュールで定義しない**。`puts`・式展開は Struct・Data の表示を直接作る（メソッド表を見ない）ので、モジュールで
  定義し直すと Ruby と食い違うため
- `Comparable`・`Enumerable` などの組み込みのモジュールの include はまだ入れていない（docs/roadmap.md の「module の include を越えたら」の題材）
- 定理 `Specs/DataVec.norm1_found`・`norm1_call`: モジュールに書いて include した `norm1` は、Vec2 のメソッド表でモジュールの本体そのものとして
  見つかり、|x| + |y| を返す。`new_call`・`add_call`: Data の `new` はヒープの末尾にフィールド `@x`・`@y` のオブジェクトを置く
  （一般の補題 `record_new_call`。Struct の `new` にも使える）

## Struct の to_h・members・each

- `structMethods` に `to_h`（メンバーの Symbol をキーにした新しい Hash。ブロックつきは意味論の対象外）・`members`（Symbol の配列）・
  `each`（ブロックがあれば、メンバーの値を前から順に `yield` して `self` を返す。ブロックがなければ Enumerator を返すが、意味論の対象外）を足した
  （Data も `to_h`・`members` を共有する）
- `each` はメンバーの数だけ `yield` を並べた本体にした（メンバーの数はクラスの定義で決まる）。`yield` のたびに `@x` を読むので、
  ブロックの中でメンバーを書き換えると、Ruby と同じく後のメンバーで新しい値が見える
- これらの名前は Struct の本体で定義し直さない（`structGenNames`）
