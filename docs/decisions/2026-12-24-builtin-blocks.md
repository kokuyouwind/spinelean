# ブロックを取る組み込みと、クラスの値に渡すブロックを読む（2026-12-24）

## 決めたこと

Spinel のテストのうち「ブロックを取る組み込み」が理由で読めないもの（163 本）を、`Eval.lean` を変えずに読む前の書き換えで減らす。
意味論と定理の主張は変えない。同じに動くと文面から言い切れないファイルは、そのまま残して断る。

| 元の形 | 書き換えた形 | 段 |
| --- | --- | --- |
| `xs.first { … }` のように、組み込みがブロックを使わない呼び出し | ブロックを外す | `UnusedBlockPass` |
| `x.send(:m, a) { … }` | `x.m(a) { … }`。m が private でありえないときだけ | `SendBlockPass` |
| `xs.slice_before { … }`・`slice_before(1..3)`・`slice_after(&:zero?)`、`Enumerator.produce(1) { … }` | 列を順に作るクラスの `each` と `to_enum(:each)` | `SlicePass` |
| `kind.new(1) { … }`（kind は値） | kind がファイルのどのクラスかで分ける式。どれでもなければ対象外で止まる | `DynamicNewPass` |
| `kind.f { … }`（f はクラスの関数） | 同じく、クラスで分ける式 | `ClassValueCallPass` |
| `K = Class.new(P) { … }`、`k = Class.new(P) { … }` | `class K < P; …; end`、`class Class__sr_1 < P; …; end; k = Class__sr_1` | `ClassNewPass` |
| `h.fetch(k, d) { … }`、`x.then { break v }`、`h.merge(*hs) { … }`、`(1..9).%(2) { … }`、`xs.product(*ys) { … }` | 既にある読み替えの関数に、足りなかった形を足す | `HelperPass` |
| `C.new { break v }` | initialize の呼び出しを、`break` の値で抜けられる形に | `InitPass` |

### ブロックを外してよい名前

`UnusedBlockPass` の表には 122 個の名前がある。CRuby の文書には「このメソッドはブロックを使わない」と書かれていないことが多いので、
`harness/builtin_block_check.rb` が、表の名前を固定した CRuby で実際に呼び、ブロックが1度も動かないことを毎回確かめる。
ファイルが同じ名前のメソッドを定義していれば外さない。

### 名前のないクラス

`Class.new` は、通るたびに別のクラスを作る。1度しか通らない場所にあるものか、作った値をすぐに `.new` の受け手にするものだけを、
名前のあるクラスに直す。`p k`・`k.name`・例外のメッセージなどに名前が出る所は、対象外で止める。
親が例外のクラスなら直さない。捕まえずに終わると Ruby がクラスの名前を表示し、そこは止められないため。

## 書き換えないもの

- 組み込みのクラスと同じ名前を開き直しているファイルで、行き先が変わりうる呼び出し
- 2度通る場所の `Class.new` で、クラスどうしを比べたり `class` を調べたりするもの
- 名前のない例外のクラス
- `to_hash`・`to_int`・`to_str` を定義するクラス（意味論が名前を使えない。前から）

## 効果

1つ前の変更（docs/decisions/2026-12-24-keyword-box.md）を入れた木と比べて、読めなかった Spinel のテスト 93 本が読めるようになった。
前から読めていて読み方が変わったものは 23 本ある。合わせた 116 本のうち、67 本が CRuby と一致し、44 本は途中で対象外になり
（そこまでの出力は同じ）、5 本は意味論が使えない名前を持つので断る。読めなくなったものと、前と一致しなくなったものはない。

## 確かめ方

- `harness/builtin_block_check.rb`（`make check` の `builtin-block-check`、350 本）: 7種類の書き方のプログラムを作り、CRuby と意味論の出力を比べる。
  作る途中で、種を変えて 2,400 本を流して不一致 0
- `harness/source_rewrite_check.rb` で、読み方が変わった 116 本の書き換えの前後を CRuby で比べ、比べられる 113 本が全部同じ。
  名前のない例外のクラスの誤りは、ここで見つけて直した
- `tests/programs/` の `builtin_blocks.rb`・`slice_enumerators.rb`・`class_value_blocks.rb`・`price_tags.rb` で、CRuby・Spinel・意味論の一致を確かめた

## 残り

- 163 本のうち 83 本がまだ読めない。39 本は `Fiber.new`・`Class.new`・`C.class_eval` などの、クラスに対するブロックつきの呼び出し、
  7 本は `update`、4 本は `send` で、ほかは1、2本ずつの別々の形
