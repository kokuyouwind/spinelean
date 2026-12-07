# 安全参照 `&.` と `for` ループ（2026-12-07）

2026-12-06 の対応範囲の調査（Spinel の README の項目ごとに小さなプログラムを流したもの）で、Spinel が動かせて spinelean が読めなかった
制御構文のうち、安全参照 `r&.m(args)` と `for x in c ... end` を読めるようにする。範囲はユーザーの「実装範囲はおすすめで進めてよい」
（2026-12-02）に従って決めた。どちらも `harness/ast.rb` の読み替えで済み、意味論（`Eval.lean`）と凍結した主張は変えていない。

## CRuby 4.0.4 と Spinel の挙動

- `r&.m(args) { blk }`: r を1回だけ評価し、nil なら引数もブロックも評価せずに nil。nil でなければ `r.m(args) { blk }` と同じ。
  調べるのは nil だけで、`false&.to_s` は `"false"`。`a&.b&.c` は左から順に同じ規則
- `for x in c; body; end`: `c.each` を呼び、渡された値を x に代入して body を実行する。for は新しいスコープを作らないので、
  x と body で初めて代入した変数はループの後も見え、一度も回らなければ nil。値は `c.each` の値（ふつうは c）。
  `next`・`break v` はブロックと同じ。`for a, b in c` はブロック `|a, b|` と同じく、配列の要素を分解して代入する
- Spinel はどちらも CRuby と同じ出力になる（`tests/programs/safe_nav.rb`・`tests/programs/for_loop.rb`）。ただし空の配列リテラルを
  回す for の値を使うと（`x = for z in [] do end`）C のコンパイルが失敗する（Spinel のバグ。下書きは非公開の Artifact の
  `reports/for-empty-array-literal-value.md`）。テストプログラムでは変数に入れた空の配列を回す

## 読み替え（`harness/ast.rb`、信頼する基盤）

- `r&.m(args)` は `(%snK = r).is_a?(NilClass) ? nil : %snK.m(args)`。K は `&.` ごとに別の番号（ファイルの中で数える）。
  呼び出しの読み方は `&.` のない形と同じ関数（`call`）を使い、レシーバの式の読みだけを変数 `%snK` に置き換える。
  読んだ形のレシーバがその変数でないもの（定数がレシーバの `C&.new`、`chunk` などレシーバの形を見て読む呼び出し）は読まない
  （r を2回評価するおそれがあるため）。複合代入 `r&.x += 1` も今までどおり読まない
  - `is_a?(NilClass)` は意味論の `isA`（再定義できない組み込みの判定）なので、nil だけが真になる。Ruby の `&.` も
    `nil?` を呼ばずに値が nil かを直接調べる
  - `%snK` は Ruby の識別子にならない名前で、ユーザーの変数とぶつからない。ブロックの中で代入しても外に残るが、読むのは直後だけ
- `for x in c; body; end` は `c.each { |%for| x = %for; body }`。ブロックの中だけの変数は `%for` だけにする
  （意味論の `blockO` は、ブロックの中だけの変数を本体の後で戻し、それ以外の変数の代入は外に残す。for の「新しいスコープを作らない」と同じ）。
  x が Proc にとらえられる変数なら `cassign` にする。`for a, b in c` は `|%for0, %for1|` で受けて a・b に代入する
  - 一度も回らなかったときの x は、意味論の「代入されていない変数を読むと nil」（`Env.lookup`）で CRuby と同じ
  - ループの変数がローカル変数でないもの（`for @x in c`・`for a.b in c`）と、`for *a in c`・入れ子の分解は読まない
  - 本体の値は、組み込みの each なら使わない（ユーザーが each を定義していれば yield の値として使う。ブロックと同じ）

## 証明

- `Specs/ForLoop.lean`: `range_sum_for(a, b)`（`for i in a..b; s += i; end; s`）は `upto` 版・`each` 版と同じ `rangeSum a b` を返す
- `Specs/SafeNav.lean`: `len_or_nil(s)`（`s&.length`）は nil なら nil、String なら長さ

## 次の候補

`r&.x += 1`（複合代入の `&.`）、`for` の変数にインスタンス変数・属性を書く形。どちらも Spinel のテストと bootstraptest にはほとんど出ない。
