# 書き換えできる String（2026-12-07）

`make coverage` で Spinel のテストが意味論の対象外になる理由の1位が「method String#<< is not defined」（102件）だった。
ほとんどは `s = +""`・`String.new` で作った文字列に `<<` で足していく書き方で、Spinel のテストに多い（Spinel では文字列の
リテラルが凍結しているので、書き換える文字列はこの形で作る）。意味論の文字列 `Value.str` は書き換えのない値なので、
書き換えできる String を入れる。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## CRuby 4.0.4 と Spinel の挙動（2026-12-07 に確かめた）

- `s << x` は s を書き換えて s を返す。同じ String を指す変数・配列の要素・引数にも書き換えが見える（CRuby と Spinel で同じ）
- `s << n`（Integer）はその番号の文字を足す（Spinel の issue #882 で CRuby に合わせた）。0〜127 なら ASCII の1文字
- `concat(a, b)` は引数を順に足す。`concat(s, s)` は書き換える前の中身を2回足す
- 文字列のリテラル: CRuby 4.0 では chilled（書き換えられ、`-W:deprecated` で警告だけ出る）。Spinel では凍結していて、`<<` は
  FrozenError（`can't modify frozen String: "lit"`）。Spinel はコンパイル時にも警告を出す。Spinel の docs/limitations.md
  の「String literals are frozen by default」に書いてある意図的な仕様差なので、バグの下書きにはしない
- `+x`: x が凍結（chilled を含む）していれば複製、そうでなければ x 自身を返す。`"a" + "b"` の結果に `+` をつけても同じオブジェクト
- `String.new`・`String.new(s)`・`s.dup` はいつも新しい String
- 式展開 `"a#{b}"` の結果は凍結していない新しい String（どちらでも書き換えられる）

## 設計: ヒープに置いて、中身を読む側で参照を値にする

書き換えが同じ String を指すほかの場所に見えるので、配列と同じくヒープに置く。

- `HeapObj.strBuf s` を足し、書き換えできる String を `.ref "String" a` で指す。`Value` の形は変えない
- 作るもの（`strAllocO`。配列を作る `split`・`chars` と同じ場所）: `String.new`・`String.new(s)`（`harness/ast.rb` が内部のメソッド `%str_new` に読む）、`s.dup`、リテラルに直接書いた
  `+"..."`・`+"a#{b}"`（`%str_new` に読む。リテラルは凍結しているので複製、式展開の結果はほかから指されていないので複製と区別できない）
- 書き換えるもの（`strOwnO`）: `<<`（String と 0〜127 の Integer）、`concat`（同じ）、`prepend`（String）、`replace`（String）、`clear`。
  どれも自分を返す。ほかの引数（128 以上の Integer・nil など）は意味論の対象外。
  書き換えのない値 `.str` への `<<` などは、`evalSend` の残りの場合として意味論の対象外
- ほかのメソッド（`strRefSendO`）: 自分と引数をいまの中身の `.str` にして、これまでの String の組み込みのメソッドを呼ぶ。`+s` は自分を返す。
  String を開いて足したメソッドは、参照のまま `self` にして呼ぶ
- しまう操作（代入・配列や Hash の値・引数・インスタンス変数・戻り値）は参照のまま。比べる・表示する操作は中身を読む:
  `binopO`（左辺が書き換えできる String で右辺が文字列か String の `s + t`・`s == "a"` など）、`eqH`（配列の `==`・`include?` など）、`puts`・`p`・`print`・式展開（`inspectV?`・`putsLinesV?`・
  `objToS?`）、`Array#join`、書き換えできる String への組み込みのメソッドの呼び出しの引数（`s.concat(t)`・`s.include?(t)`）。
  書き換えのない値 `.str` への呼び出しの引数は読まない（`"abc".include?(s)` は `evalSend` の多くの場合が対象外にする。
  `.str` への呼び出しの場合分けを増やすと、`rfl` で開いていた証明が重くなるため）

### 書き換えのない値 `.str` は書き換えさせない

`.str` は、リテラル（Spinel では凍結、CRuby では chilled）と計算の結果（`"a" + "b"`・`5.to_s`・式展開。書き換えられる）の両方を表す。
意味論は `.str` の同一性を持たないので、`.str` への `<<` などは意味論の対象外にする（リテラルなら CRuby と Spinel で挙動が違い、
計算の結果ならほかの変数から同じ String が見えているかもしれない）。同じ理由で、変数などへの `+x` は x が `.str` ならこれまでどおり
`.str` を返す（`x = "a" + "b"; y = +x; y << "c"` は Ruby では x も変わるので、複製を作ると誤る。`.str` の `y << "c"` が対象外になる）。

### ヒープを読まない計算は参照を断る

参照を中身と取り違えないよう、ヒープを読まない計算に書き換えできる String が来たら意味論の対象外にする（`strRefPure`）:
`evalBinOp` の `==`・`!=` で片方が文字列の値・もう片方が書き換えできる String の組（`strValRef`。`countEqE`・`delEqE` などから来る）、
左辺が書き換えできる String の演算（右辺が数などの `s * 3`）、`"a" + s`（`strBinOp`）、`evalNeg`（`-s`）、`raise s`、
`case s when "a"`（`caseEq` が `evalBinOp` の `==` に渡すので `strValRef` で断る）。Hash のキー（`hashKeyOk`）・`Array#-`（`eqlPlain`）・`Array#sort`・`min`・`max`（`strsOf?`）は
もとから `.ref` を断る。読み方を足すときは、まず中身を読むところに `strDeref` を入れる。

### これまでの証明への影響を小さくする

`binop` の補題の多くは、片方の辺を任意の値のまま「`evalBinOp` と同じ」と述べ、`simp only` の中で使われている。
`simp only` は自動の前提（`:= by simp`）を示せないので、前提を足すと使っている証明がすべて壊れる。そこで `binopO` が中身を読むのは
「左辺が書き換えできる String で、右辺が文字列か String」のときだけにした。左辺が値（`binop_str`・`binop_run` など）や
右辺が数・nil・true/false（`binop_r_int` など）の補題は主張を変えずに成り立つ。そのかわり `"a" + s`・`"a" == s`・`s * 3` は
意味論の対象外（`s == "a"`・`s + "a"` と書く）。

## 入れなかったもの

- 式展開・`+`・`*`・`to_s` などの結果を書き換えできる String にすること（`.str` のまま。`i = "a#{b}"; i << "!"` は対象外）。
  結果をヒープに置くと、これまでの仕様の証明の多くで状態が変わる
- `insert`・`upcase!` などのほかの破壊的メソッド、`frozen?`・`freeze`・`equal?`・`object_id`、ASCII でない文字
- 左辺が値で右辺が書き換えできる String の二項演算（`"a" + s`・`"a" == s`）と、`s * 3`・`s % x`
- 書き換えできる String をブロックつきのメソッドのレシーバにすること（`s.each_char { }` など。これまでどおり対象外）

## 凍結した定理

主張は変えていない。`HeapObj` に場合を足したが、凍結した定理は `HeapObj` の場合分けに依らない。
