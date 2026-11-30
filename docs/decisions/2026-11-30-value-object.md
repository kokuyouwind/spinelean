# 2026-11-30 値オブジェクト（class・initialize・インスタンス変数・attr_reader・self）を足す（BalasRuby 段階3）

段階3の計画（class、initialize、インスタンス変数、attr_reader、インスタンスメソッド、self、nil になりうるフィールド）は
2026-11-30 に黒曜さんが承認した。制限も計画どおり: インスタンス変数に代入できるのは initialize の中だけ、
同一性の操作（`equal?`、`object_id`、`inspect`）は入れない、オブジェクトはヒープを持たない値として扱う。

## 決めたこと

1. **値**: `Value.obj cls fields`（クラス名と、インスタンス変数の名前と値の組の並び）。ヒープも同一性もない。
   入れ子の帰納型なので `DecidableEq` は導出できず、`Value.beq` / `beqFields` を相互の構造的な再帰で手で書いた（`Value.beq_iff`）
2. **構文**（`Syntax.lean`）: `Expr.self`、`Expr.ivar x`、`Expr.ivarSet x e`、`Expr.new cls args`、
   トップレベルの `TopStmt.classDef`（`ClassDef` は名前と、`attr_reader` か `def` のメンバーの並び）
3. **メソッド表への入れ方**: クラス `C` のインスタンスメソッド `m` は名前 `C#m`、1つ目の引数 `self` のメソッドとしてメソッド表に入れる。
   `attr_reader :x` は「`@x` を読む」本体のメソッド `C#x`。`initialize` は `C#initialize` で、1つ目の引数は作りかけのオブジェクト
   （ローカル変数名 `%ctor`。Ruby の識別子にはならない）、本体は `body; %ctor`。initialize を書かないクラスには引数なしの initialize を足す
4. **呼び出し**: `v.f(args)` は `dispatchO`。`v` がオブジェクトならメソッド表の `C#f` を呼び、ないときは NoMethodError
   （`#` を含む名前などは対象外）。それ以外の値は段階2までの組み込みのメソッド。`C.new(args)` は `C#initialize` を
   空のオブジェクトを先頭にして呼ぶ。`C#initialize` がないとき、CRuby モードは NameError、**Spinel モードは対象外**（下記）。
   引数の個数の誤りのメッセージは self の分を引いた個数で出す（CRuby と同じ）
5. **self とインスタンス変数**: `self` はインスタンスメソッドの中だけ。initialize の中の `self` は対象外
   （作りかけのオブジェクトを外に出さないため。値で持つので、外に出すと後の代入が見えない）。`@x` を読むのは
   initialize の中では作りかけのオブジェクト、ほかのメソッドでは self から。代入されていなければ nil。
   `@x = v` は initialize の中だけで、`harness/ast.rb` もほかの場所の代入は読まない
6. **対象外にしたもの**（推測で埋めない）:
   - オブジェクト同士の `==` / `!=`（Ruby は同一性で比べるが、意味論には同一性がない）。オブジェクトとほかの値の比較は false
   - オブジェクトを `puts` / 式展開すること（`#<Node:0x...>` のようにアドレスが出る）
   - オブジェクトに Object のメソッド（`class`、`to_s` など、クラスに書いていないもの）を呼ぶこと
   - 予約したメソッド名（`coerce`、`to_str`、`method_missing`、`new`、`equal?` など。暗黙の変換や Object の動作を変えるもの）と、
     組み込みのクラス名（`Integer`、`String`、`Object` など）のクラス定義、クラスの再オープン、継承、入れ子のクラス
     （`ClassDef.ok`。定義できなければ実行時のエラー `classDefError`。`ast.rb` もこれらを読まない）
7. **Spinel の静的なクラス解決**: Spinel はプログラム全体をコンパイル時に解析するので、`class C` の定義より前の `C.new` が
   NameError にならない（`tests/programs/object_undefined_class.rb`、`# known-diff: spinel-static-class`）。
   Spinel モードではこの場合を対象外にした。報告候補の下書きは `reports/2026-11-30-class-before-definition.md`（未提出）
8. **`harness/ast.rb`**: レシーバのない呼び出しのうち、クラスのメンバーの名前と同じものは `self.f(...)` に読む
   （BalasRuby では、クラスの中でメンバーと同名のトップレベルのメソッドを呼ぶ書き方はできない）。
   レシーバつきの呼び出しは、組み込みの4つかクラスのメンバーの名前だけ読む
9. **翻訳**（`RubyM.lean`）: `selfVal`、`ivar`、`ivarSet`、`dispatch call v f vs`、`newObj call cls vs` を足し、
   `denote` を4つの構文に広げた。読める Lean のコードでは `Fraction.new(...)` は `newObj call "Fraction" [...]`、
   `other.den` は `dispatch call (← var "other") "den" []` になる。`denoteTop` はクラスの定義をメソッド表に入れる

## 凍結済みの主張への影響

`Correct.lean` の主張の文面は一行も変えていない。`Value`・`Expr`・`TopStmt` に構成子が増えたので、
`DenoteCorrect` / `RunDenoteCorrect` などの全称の主張は、より多くのプログラムについて述べるようになった（強めの方向）。
既存の構成子についての評価器の振る舞いは変わらない（`puts`・式展開は、オブジェクトを含まなければ段階2と定義上同じ。
`putsO_of_noObj` / `interpO_of_noObj`）。

凍結していない補題の主張には、次の前提を足した（オブジェクトが出力に紛れないこと）:

- `puts_run`（`RubyMLemmas.lean`）と `interp_run`（`StringLemmas.lean`）に `vs.any Value.isObj = false`
- `denoteTop_calls` / `callsProgram_correct` / `denoteTop_callsE` / `callsProgramE_correct` に、出力する値がオブジェクトでないこと
  （自動で埋まる引数 `:= by simp`。既存の呼び出し側は変更なし）

段階1・2の例の定理（`Balas.*_rb`）の主張は変えていない。

## 証明した仕様（`ObjectExamples.lean`）

- 連結リスト（`linked_list.rb`）: `list_length(append(a, b))` は長さの和、`reverse` は逆順、`show` は要素を空白区切りで出す。
  ファイル全体の出力も両モードで証明（`linked_list_rb_program`）
- 分数（`fraction.rb`）: `Fraction.new(n, d)` は約分して分母を正にする（`fracNorm_spec`: 既約・分母が正・値が等しい）。
  `add` / `mul` の結果も既約で分母は正、値は和・積に等しい（`fracAdd_spec` / `fracMul_spec`）。
  `puts Fraction.new(n1, d1).add(Fraction.new(n2, d2)).show` の出力（`fraction_add_rb`、Spinel モードは入力の絶対値が 2^31 - 1 以下）。
  `harmonic`（while で足していく）を含むファイル全体の出力の定理は今回は作っていない
