# 段階77: 意味論に Array#index・Array#delete・Array#uniq（ブロックつき）・Array#- を足す（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階75・76 の「次の候補」から、
`==` や `eql?` で要素を比べる Array の組み込みメソッドを足した。凍結した主張は変えていない。

## 意味論の変更（`Eval.lean`）

CRuby 4.0.4 の array.c の実装に合わせた。

- **`index(obj)`・`index { ... }`**（`rb_ary_index`）: CRuby では `find_index` と同じ関数なので、意味論も Enumerable#find_index と
  同じ本体（`enumFindIndexE` に名前をつけて共有）を `Array#index`（`aryIndexM`）として置いた。値を渡す形は `x == obj`（`rb_equal`）、
  ブロックの形はブロックの値で決め、値とブロックの両方を渡す形は `find_index` と同じく意味論の対象外
- **`delete(obj)`**（`rb_ary_delete`）: 要素を前から順に `e == obj` で比べ、等しいものを取り除いて詰め、最後に等しかった要素を返す
  （`deleteEqE`。比べ方は `count(x)`・`include?` と同じで、Float を含む比べ方は NaN の同一性のため意味論の対象外）。
  1つもなければ配列を変えずに nil。ブロックつき（`aryDeleteBlkM`）は、見つからないときだけ `obj` をブロックに渡してその値を返す
  （`include?` で確かめてから `delete` を呼ぶ形。`==` は意味論では状態を変えないので、2回比べても結果は同じ）
- **`uniq`**（`rb_ary_uniq`）: 長さが1以下なら（ブロックを呼ばずに）写しを返す。ほかは段階46 の Enumerable#uniq と同じ本体
  （`enumUniqE`。ブロックの値か要素を Hash のキーにして、はじめて出たものを集める）。これまでブロックなしだけだった Array の `uniq` に
  ブロックつきの形が入った。キーは Hash と同じく Integer・String・Symbol だけ（nil・true・false・配列などのキーは意味論の対象外。
  ただし要素が1つ以下なら Hash を作らないので、`[nil].uniq` は扱える）
- **`a - b`**（`rb_ary_diff`、`binopO`）: 右辺が空なら左辺の写し。そうでなければ、要素がどれも `eqlPlain`（Integer・String・Symbol・
  nil・true・false。`eql?` と `hash` が値で決まり、同一性を見ても値で比べても同じになるもの）のとき、右辺に等しい要素がない左辺の
  要素を順に並べた新しい配列（`arrDiffO`）。Float（`1 - 1.0` のように `eql?` は型も見る。NaN は同一性）・配列・Struct などを含む形は
  意味論の対象外にした

`harness/ast.rb`（信頼する基盤）は、`index` とブロックつきの `delete` を Enumerable のメソッドと同じ呼び出しとして読むように、
名前の一覧（`BUILTIN_ENUM_SENDS`）に足しただけ。`harness/balas_hints.rb` から `index` の書き換えの案を消した。

`binopO` に場合を足したので、`BlockRunLemmas.lean` の `Good.binopO` に `Good.arrDiffO` の場合を足した（主張は同じ）。
ほかの既存の証明はそのまま通った。

### Spinel との差

`tests/programs/array_index_delete.rb`（Integer・String・Symbol・入れ子の配列の `index`・`delete`、ブロックつきの `delete`・`uniq`、
nil・true・Symbol を含む `-` など）で CRuby・Spinel・意味論が一致した。`tests/programs/` 全体も一致する。

Spinel は、要素が1つの配列の `uniq { ... }` でブロックを呼ぶ（CRuby は呼ばない）。ブロックに副作用があるときだけ見える違いで、
CRuby の実装の都合ともいえるので、優先度 C の質問の形で下書きした（`reports/2026-12-03-uniq-block-single.md`、束 T22、
回帰 `tests/programs/spinel_bug_uniq_block_single.rb`）。

## 一般の仕様（`ArrayIndexLemmas.lean`）

- `arr_index_val_call`・`arr_index_int_call`・`arr_index_call`: `index(obj)`・`index { ... }`。`find_index` の証明（段階58・59）と同じ形で、
  `q x` が真になる最初の添字（なければ nil）を返し、状態を変えない
- `arr_delete_int_run`: Integer の配列の `delete(n)`。`n` があれば `ns.filter (· ≠ n)` をその番地に書いて `n` を返し、なければ状態を変えずに nil
- `arr_diff_run`・`arr_diff_ints`: `a - b`。要素がどれも `eqlPlain` なら `xs.filter (fun x => !ys.contains x)` の新しい配列
- `arr_uniq_call`: `uniq`（ブロックなし）。要素がどれも Hash のキーにできるなら、はじめて出た要素だけを残した列 `uniqL xs` の新しい配列を返し、
  ヒープは末尾が伸びるだけ。`uniqL` には同じ要素が2度出ず（`uniqL_nodup`）、要素は元と同じ（`mem_uniqL`）。繰り返しの不変条件は、
  作業用の Hash の組がそれまでの `uniqL` の要素と true の組で、結果の配列がそれまでの `uniqL` であること

## 例（`Specs/ArrayIndexDelete.lean`）

- `pos_call`・`first_above_call`: Integer の配列で `xs.index(v)` は `ns.findIdx? (· = v)`、`xs.index { |x| x > t }` は `ns.findIdx? (· > t)`
- `remove_call`: `xs.delete(v)` は上の `arr_delete_int_run` の形
- `dedup_call`: `xs.uniq` は `uniqL ns` の新しい配列（同じ要素が2度出ず、要素は元と同じ）
- `without_call`: `a - b` は `ns.filter (· ∉ ms)` の新しい配列
- ファイル全体の出力（`program_output`）は両モードで証明

## 見送ったもの（次の候補）

- 段階76 の候補だった「`take_while` で、例外の前にブロックが falsy を返して止まる場合」（`break` と例外の両方で止まりうる繰り返しの
  補題が要る）は、この段階では見送った
- ブロックつきの `delete`・`uniq` の一般の仕様（ファイル全体の出力の定理と差分テストでは確かめている）
- nil・true・false を Hash のキーにすること（`uniq`・`tally`・`group_by` のキーが広がる）と、Float を含む `-`・`delete`・`uniq`（`eql?` の型の違いと NaN の同一性）
