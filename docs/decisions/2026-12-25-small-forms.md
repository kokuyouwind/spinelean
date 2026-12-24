# まだ読めない小さな書き方をまとめて読む（2026-12-25）

## 決めたこと

Spinel のテストのうち、小さな書き方が1つか2つあるだけで読めなかったものを、書き換えでまとめて読む。`Eval.lean` は変えない。

| 書き方 | 読み方 | ファイル（`harness/`） |
| --- | --- | --- |
| 変数に入れる、またはメソッドに渡す `xs.lazy` | 段の並びを Proc で持つ代わりのクラス | `source_rewrite_lazy.rb`・`library_sources/lazy.rb` |
| `a.object_id` | 同じオブジェクトかを `equal?` で比べる印 | `source_rewrite_object_ids.rb` |
| `o.instance_variables` | クラスごとに、変数の名前を並べるメソッド | `source_rewrite_ivar_lists.rb` |
| `redo` | 本体を、1回で抜ける `while true` で囲む | `source_rewrite_redo.rb` |
| `x&.f`（ほかの書き換えが見るもの） | `((t = x).nil? ? nil : t.f)` | `source_rewrite_small_calls.rb` |
| ブロックなしの `loop` | `Enumerator.new` | 同じ |
| `NotImplementedError`・`ScriptError`・`LoadError`・`SecurityError`・`RegexpError` | 例外クラスの定義 | 同じ |
| `bytesplice`・`undump`・`Range.new`・`Hash(x)`・`xs.chain(ys).to_a`・ブロックなしの `each_grapheme_cluster`・`Comparable === x`・`&:itself` | 関数か、同じに動く式 | 同じ・`library_sources/small_calls.rb` |
| `1.5r`、`Regexp.last_match(式)` | そのまま | `ast.rb`・`source_rewrite_values.rb` |

### object_id は比べるためだけに読む

番号の値は、意味論が決めない（実行ごとに変わり、CRuby と Spinel でも違う）。そこで `object_id` は番号の代わりに印を返し、
`==`・`!=`・Hash のキー・`uniq`・`include?` だけが、同じオブジェクトかを答える。印を足し算に使う、文字列にする、出力するなどは、
意味論の対象外で止める。番号は Integer なので、`equal?`・`eql?` でも `==` と同じ答えにする。nil・true・false と、62 ビットに収まる Integer は、CRuby の番号が決まっているので数を返す。

### instance_variables の並び

CRuby は、値を入れた順に並べる。意味論のオブジェクトは入れた順を持たないので、`initialize` を文面の順にたどり、
どの道を通っても順が同じになる所までを使う。ブロックや繰り返しの中で入れる変数と、2つの枝で順が違いうる変数は、順がわからないものとする。
順のわからない変数に2つ以上値が入っていれば、意味論の対象外で止める。`size` や `sort` のように並びを見ない使い方では止めない。

## 直した誤り: String#clamp

書き換えの前から、String の `clamp` は同じ中身の新しい文字列を返していた。CRuby は受け手か端のオブジェクトそのものを返すので、
`r = s.clamp(lo, hi); r << "!"` の後の `lo` や、`r.equal?(lo)` が CRuby と違っていた。

`clamp` を、比べて選ぶ関数に書き換えて直した。同じオブジェクトかが見えるファイル（`equal?` や、文字列を書き換えるメソッドがあるもの）では、
そのままで読めるファイルにも使う（`SourceRewrite.fill`）。

## 比べた案

| 案 | 採らなかった理由 |
| --- | --- |
| 意味論の値に Lazy を足す | `Eval.lean` と既存の証明が変わる。段を Proc で持てば、今の意味論で動く |
| `object_id` に、作った順の番号を付ける | 印刷したり比べたりすると、CRuby と違う値がそのまま出る |
| 意味論のオブジェクトに、変数を入れた順を持たせる | 同じ。`instance_variables` の並びのためだけに、すべてのオブジェクトの証明が変わる |
| `clamp` を `Eval.lean` で直す | 書き換えで足りる。端の文字列の同一性が要るのは、上のファイルだけ |

## 読まないもの

- 大きさを聞く Lazy（`size`）、`zip`・`chunk`、`Lazy` のクラスを見せるもの
- 一度に2つ以上の値を渡す Enumerator から作った Lazy に、引数が1つのブロックを渡す形。受け取る値がメソッドごとに違う。
  `with_index`・`each_with_index` の段の後も同じ
- 変数に入れた Lazy の、引数を取る `count`・`min`・`max`・`any?`・`all?`・`tally` など
- `take(0)` の後の `each_with_index`・`each_with_object`・`find_index`。CRuby 4.0.4 では `take(0)` が効かず、元の値がそのまま出てくる。
  変数に入れないもの（`[1, 2].lazy.take(n).each_with_index.to_a`）も、`take` の引数が正の整数リテラルでなければ、代わりのクラスで動かして `n` を調べる
- 変数のリテラルの文字列に単項の `+` を付ける形が `object_id` と一緒にあるもの
- 暗黙の `rescue` を持つ `do … end` の中の `redo`
- `NoMemoryError`。起こす側（大きすぎる幅の `center` など）が意味論にない

## 結果

- Spinel のテストで、新しく読めたものは 193 本。最後まで CRuby と一致したものが 105 本、途中で意味論の対象外になるもの（そこまでは一致）が 85 本
- 残りの3本は、期待する出力が CRuby と違うもの（`regexp_capture_ceiling`・`instance_eval_stored_block_ambiguous`。意味論は CRuby と同じ）と、60 秒では終わらないもの（`enum_with_index_source_root`）
- 読めなくなったものは 0。前から読めていて文面が変わった 72 本も、結果は変わらないか、対象外だった3本が最後まで動くようになった
- 書き換えの前後を CRuby で比べた。新しい書き換えの語が出てくる Spinel のテスト 2,337 本で、比べられるものは全部同じになった。まだ読めないものまで流して、違いを8つ見つけて直した
  - Lazy: `each_with_index` の Enumerator から作ったもの、`each_slice` などの後のブロックつきの `each` が返す値
  - `object_id`: 単項の `+`、レシーバのない `object_id`
  - `instance_variables`: `Marshal.load` で作ったオブジェクトの順、同じ名前の `attr_reader`
  - `x&.f`: `self&.f` で private のメソッドを呼ぶ形、`BasicObject` の子
- `harness/small_forms_check.rb` を種を変えて 800 本流し、CRuby との違いは 0

`bytesplice` に渡す範囲の終わりが `2**63 - 1` のときは、CRuby の中で桁があふれる。先頭が 0 なら長さ 0、1 以上なら終わりまでになる。
これも CRuby と同じ答えにした。
