# `&` で渡す値と、proc の return・break の残りを読む（2026-12-25）

## 決めたこと

Spinel のテストには、読めるのに「Method・Proc・ブロックの受け渡し」で意味論の対象外になって止まるものが 109 本あった。`Eval.lean` は変えずに、
読み方（`harness/ast_block_pass.rb`）と書き換えで 44 本にする。

| 元の形 | 扱い | ファイル |
| --- | --- | --- |
| LocalJumpError を受け取りうる `rescue` のあるファイルの、proc の `return`・`break` | 戻る先が残っているかを変数に持ち、なければその場で LocalJumpError を投げる | `source_rewrite_proc_jumps.rb` |
| `5.tap { }`・`x.size { }`・`v.chunk_while { }`（同じ名前の自作のメソッドが `&blk` を受け取る） | 受け手のクラスで、自作のメソッドと組み込みのメソッドを呼び分ける | `ast_block_pass.rb` |
| `2.eql?(2, &b)`・`"a".size(&k)` など、ブロックを使わない組み込みのメソッド | ブロックなしの呼び出し | 同上 |
| `h.min(&b)`・`h.max(n, &b)`・`h.minmax(&b)`・`h.inject(&:sym)` | 組の配列か組に、値を2つ渡す | 同上 |
| `f(&7)`・`[1].map(&Foo.new)` | `TypeError`（`no implicit conversion of … into Proc`） | `source_rewrite_block_arguments.rb` |
| `("up" + "case").to_sym.to_proc` | 文面の文字列をつないでできる名前も、候補に入れる | `source_rewrite_made_names.rb` |
| `sym.to_proc` の `arity`・引数が2つか3つの `call`・どのクラスにもない名前 | -2、`x.sym(y, z)`、NoMethodError | `source_rewrite_send.rb` |
| 省略できる引数のあるメソッドの `method(:f).to_proc` | Method の代わりのオブジェクトの下のクラスで、Proc と同じに答える | `source_rewrite_methods.rb` |
| `h.merge(*hs, **kw, &b)` と、`merge` を自作したクラス | 受け手のクラスで呼び分ける | `source_rewrite_forms.rb` |

## 直した誤り

- `{ a: 1 }.map(&b)` の `b` が引数2つの lambda のとき、CRuby はキーと値を分けて渡す。`BlockPass` が `{ |x| b.call(x) }` に直していたので、
  答えが ArgumentError になっていた。lambda か Method のあるファイルでは直さず、`ast_block_pass.rb` が lambda かどうかを見て呼び分ける
- `{ a: 1 }.find(&method(:g))` と `each_with_index.select(&method(:g))` は、Method には値を分けずに渡す。lambda と見分けられないところでは
  対象外で止める

## proc の return・break

```ruby
def f = proc { return 1 }
```

は、次のように読む。`LocalJumpError` を受け取る `rescue` がないファイルは、これまでどおり意味論が直接読む。

```ruby
def f
  on = true
  begin
    proc { if on then return 1 else (1); raise(LocalJumpError, "unexpected return") end }
  ensure
    on = false
  end
end
```

`on` は呼び出しごとに別の変数なので、再帰しても、戻る先のある呼び出しだけが真になる。書き換えた後に残る `return`・`break` には必ず戻る先が
あるので、どの `rescue` も素通りする（意味論の `passJumpClass`）。

意味論に「戻る先が残っているか」を持たせる案もあったが、`St` か、呼び出しの印を置く `withHomeO` を変えることになり、証明の直しが広い。
値の決まり方は変数1つで表せるので、書き換えにした。

## 読まないとき

- `exit_value`・`reason`・`parameters`・`eval`・`binding` のあるファイルの proc の return（投げる例外は、`exit_value` と `reason` を持たない）
- `method(:f).to_proc` の値を、`Proc`・`Method`・`class`・`respond_to?` で調べるファイル
- 値を渡さない `sym.to_proc.call` と `arity` が両方あるファイル（例外の message と `arity` の両方を合わせられない）
- 引数が4つ以上の `sym.to_proc.call`

## 読む順

そのまま読めても対象外で止まりやすいファイル（`ProcJumpPass.better?` など）は、書き換えて読み直す。プログラム生成器の AST と照合する
`harness/fuzz.rb` は、書いたとおりの AST が要るので、読み直しをしない（`SpinelAst.program` の `reread: false`）。

`to_proc` の値をいくつの引数で呼ぶかわからない形に広げると、Method の値もあるファイルが読めなくなることがある。そのときは、広げずに読む
（`SendStrictPass`）。

## 残り

`define_method`・`define_singleton_method` をメソッドの中で、外の変数を使って呼ぶ形（5本）、`Proc#dup`・`hash`・`source_location`（4本）、
`&blk` を受け取らないメソッドに、受け継いだ・取り込んだ先で渡す形（10本）が多い。ほかは1本ずつ違う形。`Eval.lean` を変えないと読めない形で、
まとまった本数のものはなかった。

## 確かめ方

- `harness/block_passing_check.rb`（`make check` の `block-passing-check`）: proc を作るところ・呼ぶところ・`rescue` の節の組み合わせ、`&` で渡す値と
  呼び先の組み合わせ、実行時に決まる名前、自作と組み込みで同じ名前のメソッドを、CRuby と意味論で比べる
- `tests/programs/proc_jump_rescue.rb`・`block_passing.rb`・`block_not_a_proc.rb`・`runtime_symbol_procs.rb`: CRuby・Spinel・意味論で比べる
- `lean/SpinelSem/Specs/ThenPrice.lean`: 自作の `then` と組み込みの `then` を呼び分けるメソッドの仕様
