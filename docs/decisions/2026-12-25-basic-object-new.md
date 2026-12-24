# BasicObject.new の値と、例外の name を読む（2026-12-25）

## 決めたこと

`Eval.lean` を変えずに、読む前の2つの書き換えで読めるようにする。例外の receiver・args の書き換え（docs/decisions/2026-12-25-error-fields.md）の続き。

### `BasicObject.new`（`BlankNewPass`）

中身のないクラスを1つ足し、その値を作る。`BasicObject` を継承したクラスは、前からある `BlankSlatePass` が読める形にする。

```ruby
x = BasicObject.new        class Basic__sr_new < BasicObject; end; x = Basic__sr_new.new
puts e.message             puts e.message.gsub("Basic__sr_new", "BasicObject")
```

足したクラスの名前は例外の message に出るので、表示する message では元の名前に戻す。`BasicObject` のメソッドを呼ぶ前に
クラスを調べる順は、`is_a?` を先にする（`BasicObject` の値は `class` を持たない）。

### 例外の `name`（`ErrorNamePass`）

`e.name` は、message から取り出す。`undefined method 'foo' for …` なら `:foo`、`uninitialized constant A::B` なら `:B` になる。

message と name が結びつくのは、Ruby が自分で起こした例外だけなので、次のファイルは書き換えない。

- `NameError`・`NoMethodError` を、rescue や `is_a?` のほかで使うもの（message を自分で書いて起こす、継承する）
- 名前を文字列で渡しうるもの（`send("foo")` や `undef_method "foo"` では、`name` が String になることがある）
- 例外のクラス・モジュール・トップレベルに `name` を定義するもの

形のわからない message は、対象外で止める。

## 途中で見つけて直した、前からの誤り

書き換えの前後を CRuby で比べて見つけた。どれも、読めるファイルが増えたことで表に出た。

- `if` の中で組み込みの `inspect` などを定義し直すと、書き換えたメソッドが自分を呼び続ける（`MethodPass`）
- `module_function` の後の `if` の中に `public` があると、その後の def も module_function のままになる（`ModulePass`）
- `prepend` したモジュールが Enumerable を include していると、クラスに書いた同じ名前のメソッドが先に呼ばれる（`PrependPass`）

後の2つは、書き換えずに読めないファイルとして扱う。

ほかに、入れ子が 100 段を超えるプログラムを読むと、`bin/spinelean` が JSON に書き出すところで落ちていた（`rewrite-mix-check` で見つけた）。
段数の上限を外した。

また、例外の message の決まり文句（`undefined method '…'`）を、メソッドの一覧を見る `method` の呼び出しと取り違えて止まる段があった。
決まり文句は、文面を調べるときに空白とみなす。

## 効果

例外か `BasicObject` の出てくる Spinel のテストのうち、読む文面が変わったもの（1,022 本）で、CRuby と一致するものが 25 本増えた。
一致しなくなったものはなく、違う出力も増えていない。1本（`string_binary_copy_result.rb`）は、途中で対象外になるテストから、読めないテストに変わった。

## 確かめ方

- `harness/error_fields_check.rb` に、`BasicObject.new` の値と `e.name` を足した。種を変えて 600 本を流し、CRuby と意味論で違いはなかった
- `harness/source_rewrite_check.rb` を、文面が変わったものと `prepend`・`module_function` などのあるもの、合わせて 1,723 本に流し、
  書き換えの前後は全部同じだった（188 本は比べられない）
- `tests/programs/basic_object_new.rb` で、CRuby・Spinel・意味論の一致を確かめた

## 残り

- `BasicObject` を値として渡すもの、`BasicObject.new` に特異メソッドを足すもの
- 自分で作った NameError の `name`
