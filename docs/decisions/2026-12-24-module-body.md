# モジュールの本体の文・`Object.new`・`Regexp.new` を読む（2026-12-24）

## 決めたこと

[2026-12-24-helper-methods.md](2026-12-24-helper-methods.md) に残した「`Eval.lean` を変えずに読める形」の3つを、読む前の文面の書き換えと
`harness/ast.rb` で読む。意味論（`Eval.lean`）は変えない。

### モジュールの本体の文（`harness/source_rewrite_bodies.rb`）

意味論のモジュールは、定義だけを持つ1つの値で、本体の途中で何かを動かす形がない。本体の文は、モジュールの関数にして、その場で呼ぶ形に書き換える。

```ruby
module M                    # 元
  @table = {}
  def self.add(k) = …
  add(:a)
end

module M                    # 読む形
  def self.__sr_1; @table = {}; end; __sr_1()
  def self.add(k) = …
  def self.__sr_2; add(:a); end; __sr_2()
end
```

モジュールの関数の中の self・インスタンス変数・定数の探し方は、本体と同じ。`harness/ast.rb` は本体の `__sr_1()` を、モジュールの定数の代入と同じく、
モジュールの定義の後に、書いた順に動かす。だから、文から見ると、後ろに書いた定義も済んでいる。それで結果が変わるかもしれないときは書き換えない
（`commutes?`）。

- 文と、文が呼びうるメソッドの本体に、後ろに書いた関数の名前が出てこないこと。モジュールは値にできないので、関数の呼び出しの受け手は self かモジュールの名前だけ
- 後ろに書いたインスタンスメソッドの名前がどこにも出てこないこと。組み込みのメソッドと同じ名前は、組み込みのメソッドが中で呼ぶかもしれないので、断る
- 文がこのファイルのメソッドを何も呼ばないなら、後ろの定義は見えない
- `respond_to?`・`defined?`・`send` などで定義を調べる文の後ろに、定義がないこと

クラスの本体の文は、本体を文の前で区切る別の読み方があり（2026-12-23-class-hooks.md）、それを使う。モジュールを区切る読み方は `Eval.lean` を変えないと書けない。

ほかに、次の形を書き換える。

| 元の形 | 書き換えた形 | 段 |
| --- | --- | --- |
| クラス・モジュールの本体のローカル変数 `n = 3` | グローバル変数 `$__sr_1_n`。トップレベルの本体は1度しか動かず、中の `def` からは見えない | `BodyLocalPass` |
| `private_constant :K` | 消す。K を外から読まず、定数を名前で引かないファイルに限る | `PrivateConstantPass` |
| モジュールの `attr_accessor :x`・`attr_writer :x` | 同じ働きの `def` | `ModuleBodyPass` |

### `Object.new`（`harness/source_rewrite_values.rb` の `ObjectPass`）

`Object.new` は、空のクラス `Object__sr_new` のオブジェクトにする。前からあった書き換えは、クラスの名前を見せるファイルを断っていた。
モジュールの中のクラス（`M__sr_C`）の名前を `M::C` に戻す仕組み（`ShownNames` に分けた）を使い、`x.class`・例外の message などの文字列を `Object` に戻す。
`x.class == Object` のように `Object` を値として使うファイルと、特異クラス・祖先・メソッドの一覧を見るファイルは断る。オブジェクトの番地を出す表示は、
前と同じく意味論の対象外で止まる。

### `Regexp`（`harness/ast_regexp.rb` と `RegexpPass`）

意味論の正規表現は、中身の文字列に内部のメソッド `%regexp` を呼んだもので、文字列は実行時に決まってもよい。`Regexp.new(s, オプション)` と
`/…#{x}…/` をこの形に読む。正しくない正規表現・まだ対応していない書き方・ASCII でない文字は、RegexpError になるものも含めて意味論の対象外で止まる。
`Regexp.escape`・`Regexp.union`（String と Symbol だけ）は Ruby で書いた定義の呼び出しに、`Regexp.last_match(1)` は `$1` に書き換える。

### 見つけて直した誤り: 本体の定数の式が、後ろに書いた関数を間接に呼ぶ形

`body_check.rb` が、前からあった誤りを見つけた。モジュール・クラスの本体の定数 `K = h(7)` は、本体の定義が全部済んでから動かす。`h` がまだ定義していない
関数を直に呼ぶときは断っていたが、`h` の中から呼ぶときは見ていなかった。

```ruby
module M
  def self.h(v) = [name_of(v), 3]
  K = h(7)                        # Ruby では name_of がまだないので NoMethodError。意味論は値を返していた
  def self.name_of(v) = "#{v}"
end
```

式から呼ぶ名前をファイル全体の def でたどり、後ろに書いた関数に着けば読まない（`check_later_functions`、`harness/ast_class_body.rb`）。
Spinel のテストで、これで読めなくなったものはない。

## 結果

`harness/coverage.rb spinel --timeout 30`、16,921 本。2回数えた。「作業前」は 2026-12-24-helper-methods.md の後の main、「この変更だけ」は
それにこの変更を足したもの、「合流後」は同じころに main に入った組み込みのメソッドのキーワード引数（2026-12-24-builtin-keywords.md・2026-12-24-own-method-keywords.md）、
バイト列の String（2026-12-24-byte-literals.md）、値オブジェクトのキー（2026-12-24-value-object-keys.md）も合わせたもの。

| 分類 | 作業前 | この変更だけ | 合流後 |
| --- | ---: | ---: | ---: |
| 一致 | 4313 | 4351 | 4458 |
| 不一致 | 0 | 0 | 0 |
| 仕様差 | 8 | 8 | 8 |
| fuel 切れ | 41 | 44 | 45 |
| 意味論の対象外 | 2202 | 2247 | 2380 |
| 読めない | 10357 | 10271 | 10030 |

この変更で新しく読めた 86 本は、一致 40 本、意味論の対象外 45 本、fuel 切れ 1 本。前に読めたテストが読めなくなったものはない（合流後も、合流前の main と
1本ずつ比べて確かめた）。前に一致した2本が、30 秒の制限時間に間に合わず fuel 切れに移った。どちらも読んだ後の AST は前と同じで、時間がほかの処理の重さで
変わるもの（1本は `gc_root_ptr_array_literal.rb`。1本だけで動かすと一致する）。CRuby の bootstraptest は、この変更の前後で変わらない（一致 534）。

「それだけが読めない理由」で見込んだ 74 本（本体の文 24、`Object.new` 25、`Regexp.new` 25）のうち、残ったものは次のとおり。

| 残った理由（それだけの本数） | 本数 | `Eval.lean` の変更 |
| --- | ---: | --- |
| モジュールの本体の文。後ろの定義が見えるかもしれない文、`private :x`、`super` を書いたフックなど | 11 | `private :x` は要る。ほかは要らないが、1〜2本ずつ形が違う |
| `Object.new`・`BasicObject.new`。`instance_exec`、`BasicObject` のメソッドの少なさを見るものなど | 8 | 要る |
| ASCII でない文字を持つ正規表現 | 11 | 要る |
| クラスの本体のローカル変数（`rescue => e`、`defined?`、本体を何度も動かすもの） | 6 | 要らない |
| `rescue RegexpError` | 4 | 要る（正しくない正規表現を、対象外ではなく例外にする） |
| `Regexp.last_match` に実行時に決まる引数を渡す形、`is_a?(Regexp)`、`linear_time?` | 9 | 要らない（1〜3本ずつ） |

ほかの理由と重なるものを含めると、本体の文が理由の1つであるテストはまだ約 500 本ある。多くは `require` や `&blk` を使う `def` などの理由も持つ。

## 確かめ方

- `harness/source_rewrite_check.rb` を引数なしで流し、文面が変わる 5,875 本の前と後を CRuby で動かした。比べられない 202 本を除いて、違いは5本だった。
  1本は時間切れで、流し直すと同じだった。残りの4本は次の形で、断るように直して流し直した。文字列の `class_eval` から本体のローカル変数を読むもの2本、
  `Q.method(:b)` の例外の message、`attr_writer` の `Method#parameters`
- `harness/body_check.rb`（`make check` の `body-check`）が、文・関数・定数・`attr`・開き直しをランダムな順に並べたモジュールを、CRuby と意味論で比べる。
  書き換えの前後の文面を CRuby で比べても、文を定義の後に動かす誤りは見つからないため、意味論と比べる。シード 1〜4 の 4,800 本のうち、読めて意味論で
  定まる 791 本は全部同じだった。`commutes?` をいつも true にすると違いが見つかることも確かめた
- 前に読めたテストの、読んだ後の AST を前後で比べた。変わったのは7本で、どれも一致のままだった
- `splat_check.rb`・`helper_check.rb`・`proc_check.rb`・`namespace_check.rb`・`core_class_check.rb` を、シード 21・22 で流して違いがなかった
- `tests/programs/` に足した4本（`module_body_statements.rb`・`level_names.rb`・`object_new_names.rb`・`regexp_new.rb`）で、CRuby・Spinel・意味論の一致を
  確かめた

試したプログラムで同じに動くことまでで、書き換えの正しさの証明ではない。
