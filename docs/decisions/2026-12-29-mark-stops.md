# 書き換えの印で止まる形を減らす（2026-12-29）

書き換えが「ここへ来たら対象外」と置く印（`__sr_out_of_model`）で止まる Spinel のテストを、読む側だけで減らす。`Eval.lean` と定理の主張は変えない。

## 決めたこと

| 形 | 読み方 | ファイル（`harness/`） |
| --- | --- | --- |
| String・Array・Hash・Struct の値への `instance_variable_set` など | 値を同一性で引く表 `$__sr_slots` に持つ。`dup`・`clone`・`Hash#merge`・`Hash#compact` は表も写す | `source_rewrite_value_ivars.rb` |
| `instance_variable_get("@#{k}")` のように計算した名前 | ファイルに書いた名前と数字の `case` に分ける。ほかの名前が来たら止める | `source_rewrite_reflection.rb` |
| クラスを値にした `k.new(a: 1)` の k が Struct か Data | クラスごとの枝で、キーワードを調べてから位置の引数で作る | `source_rewrite_record_keywords.rb` |
| `String.new(s, encoding: e, capacity: c)`、`Hash.new(capacity: c)`、`strip(s)`・`sub!`・`gsub!`・`transform_keys`・`chr`、インスタンス変数の名前に、`to_str`・`to_int`・`to_hash` を持つ値を渡す形 | CRuby が変換する順に、変換してから渡す | `source_rewrite_convert.rb` |
| 変換を持つ値の `pack` | 形の文字ごとに、要素を変換してから渡す | 同じファイル |
| 自作の `pack` があるファイルの、`xs.pack(f, buffer: b)` | 配列かどうかで分ける | `source_rewrite_pack.rb` |
| `o.send(:x=, **h)` | Hash を渡す | `source_rewrite_send.rb` |
| `&b` を受け取るクラスの関数を、中身のわからない受け手からブロックなしで呼ぶ形 | 元の名前の関数を、引数の数を調べて nil を渡すものにする | `source_rewrite_class_blocks.rb` |
| `yield` を `b.nil? ? … : b.call` にした def | ブロックがあるときだけ動く呼び出しは、`yield` に戻す | `source_rewrite_modules.rb` |
| 継承したクラスのあるファイルの、組み込みの値の例外の文面 | 継承したクラスの値をまだ1つも作っていなければ、そのまま見せる | `source_rewrite_core.rb` |
| 名前を計算した `const_get` が返すモジュール | クラスの値と同じに扱えるモジュールだけ読む | `source_rewrite_constant_lookups.rb` |
| 数とクラスのオブジェクトのどちらかの `step(by:, to:)` | 数の枝を足す | `source_rewrite_keyword_box.rb` |

Spinel のテストで、対象外か読めないから一致になったものは 45 本（039be5d1 と比べた数。うち、印で止まっていた題材の 213 本から 44 本。違う値になったもの・一致でなくなったものは 0 本）。

## 値のインスタンス変数を表に持つ

意味論の String・Array・Hash は、インスタンス変数を持たない。`Eval.lean` に足す代わりに、値と名前の表をグローバル変数に置いて `equal?` で引く。
表が合わなくなる形（`Marshal`、`send(:dup)` のように文面に出ない複製、`define_method`、`equal?` の定義し直しなど）のあるファイルは書き換えない。凍結した値への代入は
FrozenError、整数・Symbol・nil は読むと nil になる。

## 直した、前からの違う値

- `Integer(x)` の `to_int` の中で、外のメソッドを終わらせる `return` を持つ Proc を呼ぶと、CRuby は飛び越しを捨てて `to_i` へ進むが、意味論は
  外のメソッドを終わらせていた。そのような Proc のあるファイルの `Integer(x)` を、対象外で止める（`ast_implicit.rb`）
- `["zz"].pack("M", buffer: b)` は b の全体を US-ASCII にするので、b に制御文字があると `inspect` が `"\x00"` になる。意味論は `"\u0000"` と
  見せていた。UTF-8 と見え方の違う中身なら、対象外で止める（`library_sources/pack.rb`）
- String を継承したクラスの値を、`to_h`・`Hash[…]`・`transform_keys`・`invert` でキーにすると、CRuby はその値をそのままキーにするが、意味論では
  ふつうの String の写しになっていた。同じ中身の値があれば、対象外で止める（`source_rewrite_core.rb`）
- `to_str` を持つ値を2つ以上渡した `count`・`delete`・`squeeze` は、1つ目が `"c-a"` のような誤った範囲なら、2つ目を変換する前に例外になる。
  1つ変換するごとに調べるようにした（`source_rewrite_convert.rb`）
- `"ab".sum(x)` の x が `to_int` を持つと、変換せずに TypeError にしていた。対象外で止める（`source_rewrite_convert.rb`）
- `String.new(capacity: "a", encoding: "a")` の例外が、エンコーディングの名前の誤りより先に capacity の誤りになっていた（`source_rewrite_keyword_calls.rb`）

足したランダムな差分テスト `harness/mark_stop_check.rb`、全部流した `harness/convert_check.rb`、`harness/changed_programs.rb` で見つけた。

## 残り

- `[3, 1, 2].freeze[-9] = 5` は、CRuby では IndexError が先、意味論では FrozenError（前からの違う値。`Eval.lean` を変える別の変更で直す）
- `define_method` で作る本体、まだ代入していない定数、private なメソッドの `Object#method`、`*x` の個数の上限を越える形（3〜6本ずつ）
- `String.try_convert`、`String#step`、`bytesplice` の2つの引数の変換（意味論が要るか、1本だけ）
- Enumerator の印（33 本）は、別の変更で扱う
