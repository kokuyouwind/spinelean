# 組み込みのメソッドに `&:sym` で渡す Symbol（2026-12-08）

## 背景

Spinel のテストで意味論の対象外になる理由のいちばん多いものが「passing a Proc with & to Array#map」（32件）で、
その多くは `xs.map(&:cents)` のように Symbol を `&` で渡す形だった。`harness/ast.rb` はこれを `send_proc`（Proc を `&` で渡す呼び出し）に読み、
意味論の `procDispatchO` が組み込みのクラスへの `&` を対象外にしていた。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 決めたこと

- **読み替え（信頼する基盤）**: `harness/ast.rb` が、レシーバつきの呼び出し `x.m(args, &:sym)` を、ブロックつきの呼び出し
  `x.m(args) { |__sym_x| __sym_x.sym }` に読む。`inject`・`reduce` は `x.m(args) { |__sym_x, __sym_y| __sym_x.sym(__sym_y) }`。
  ブロックの本体はその Ruby のソースを Prism で読んだものを、ふつうのブロックと同じ道で読む（`__sym_x.sym` の読み方は `x.sym` と同じ）
- **読む条件**: `m` が、ブロックに値を1つ渡す組み込みのメソッド（`SYM_BLOCK_ONE`: `map`・`select`・`sum`・`sort_by`・`times` など）か
  `inject`・`reduce` で、ファイルの中で同じ名前のメソッド（クラスのメソッド・`&blk` を受け取るメソッド・トップレベルのメソッド）を定義していないこと。
  レシーバのない形、定数のレシーバ、`&.` は読まない。`sym` が `x.sym`・`x.sym(y)` の形に書けない名前（`:"a b"`・`:x=` など）も読まない
- **なぜ読み替えでよいか**: `Symbol#to_proc` は、渡された値の1つ目をレシーバ、残りを引数にして `sym` を呼ぶ（lambda）。
  読み替えのブロックと違うのは、メソッドがブロックに渡す値の数が、読み替えのブロックの引数の数と違うときだけ。
  意味論の組み込みのメソッドは、引数1つのブロックに値を2つ以上渡す形を対象外にする（`blockO`）。Enumerable の本体（`enumFallback`）が
  値を2つ渡すメソッド（`each_with_index`・`each_with_object`・`inject` など）は `SYM_BLOCK_ONE` に入れていない。ユーザーの `yield` は
  値の数を意味論が確かめないので、同じ名前のメソッドを定義したファイルでは読まない
- **Enumerator の確かめ**: 意味論の Enumerator は、ブロックに値を2つ渡すもの（`each_with_index`・`with_index`・`each_with_object`）の
  値を配列1つにまとめて Enumerable の本体に渡す（`%each_pack`）。読み替えのブロック `{ |x| x.sym }` はその配列を x に受けるが、
  CRuby の `&:sym` は2つの値を sym のレシーバと引数に分ける（`[5].each_with_index.map(&:inspect)` は ArgumentError）。差分テストで
  見つけたので、読み替えはレシーバを変数 `%sym<i>` に入れ、Enumerator なら内部のメソッド `%sym_ok`（`enumrSymOkE`）を呼ぶ。
  `%sym_ok` は、自分か元をたどった受け手がこの種類の Enumerator なら意味論の対象外にし、ほかは自分を返す（`&.` の読み替えの `%sn<i>` と同じ形）
- **差分テスト**: `harness/sym_block_check.rb`（`make check` の `sym-block-check`）。レシーバ（Array・Range・Hash・Enumerator・
  Enumerable を include したクラス・Struct・ユーザーのクラス・Integer・String）とメソッドと Symbol の組を1件ずつ、CRuby（本物の `&:sym`）と
  意味論（読み替え）で動かし、意味論が答えを出した組はどれも CRuby と一致することを確かめる。一致した組はまとめて Spinel と
  意味論（Spinel モード）でも動かす。`{ a: 1 }.select(&:sym)`（Hash#select は値を2つ渡す）や `each_with_index.map(&:sym)` のように
  値の数がずれる組が、意味論の対象外になることもここで確かめている

## 見つけたこと

- 意味論の誤り（この変更の前から）: `[5].each_with_index.map { |x| x }` は CRuby 4.0.4 では `[5]`（`map`・`count`・`any?` などは
  まとめた値をブロックの引数に分ける `rb_yield_force_blockarg`）だが、意味論は `[[5, 0]]`。`select` などは CRuby もまとめた配列を渡す。
  メソッドごとに違うので別の変更で直す（`&:sym` の読み替えは上の `%sym_ok` でこの形を通らない）
- Spinel のバグ2件（非公開の下書きに足した）: `[4, 5].map.map { ... }` が NoMethodError（blockless-map-chain）、Enumerator の
  `uniq(&:sym)` が要素を配列に包む（enumerator-uniq-symbol-wraps）。差分テストではこの2つの形を Spinel と比べない

## 入れなかったもの

- Proc を入れた変数を組み込みのメソッドに渡す `xs.map(&pr)`（lambda の引数の数の検査と、ブロックとして呼ぶときの `break`・`return` の
  扱いが要る。対象外のまま）
- `&:sym` をユーザーの `yield` するメソッドや `&blk` を受け取るメソッドに渡す形（`&blk` の値は lambda の Proc になる。対象外のまま）
- `each_with_index`・`each_with_object`・`min`・`max`・`sort` などブロックに値を2つ渡すメソッドへの `&:sym`
- Hash の `map(&:last)` など: 意味論の Hash の組み込みのメソッドはブロックに値を2つ渡すので、引数1つのブロック（読み替えも同じ）は
  意味論の対象外のまま（ブロックの引数の数で渡し方を変える CRuby の形は入れていない）
