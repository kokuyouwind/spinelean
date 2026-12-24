# 数の `===` が、相手の `==` を呼ぶ（2026-12-24）

## 決めたこと

`2 === obj` は、obj が数でなければ `obj == 2` を呼ぶ。意味論の Integer・Float の `===` はメソッドを呼ばず、ユーザーのクラスのオブジェクトを
いつも偽にしていた。これを `==` と同じ式にする。

```lean
def numCaseEqMethods : Methods :=
  ["Integer", "Float"].map (fun c => enumMethod c "===" [cmpA] [] (.opCall .eq .self (.var cmpA)))
```

`===` を通る次の形が、この1か所で直る。`v` は、`==` を定義したクラスか Comparable を include したクラスのオブジェクト。

- 変数を受け手にした `n === v`
- `in ^n`、`when n`
- パターンを引数にとる `[v].any?(2)`・`all?`・`none?`・`one?`・`grep`・`grep_v`

[case-when-equality](2026-12-24-case-when-equality.md) の「残したもの」のうち、`include?`・`count`・`delete`・`assoc` は
[value-object-keys](2026-12-24-value-object-keys.md) の `arrSearchO` で先に直っていた。

## 比べた案

1. 数の `===` を、本体を意味論の式で書くメソッドの表（`builtinEnumTable`）に移す（採用）。`==` からメソッドを呼ぶ道は、`opCall` にもうある。
   `gcd`・`divmod` と同じ置き方で、評価器の定義は増えない。呼び出し1回ぶん fuel を多く使う
2. 組み込みの値への呼び出し `primSendO` に、`===` の場合分けを足す。この関数を開く証明が 30 近くのファイルにあり、どれも場合が1つ増える
3. 読む側で `n === v` を `n == v` に読み替える。n が数かどうかは文面からわからない。`grep` の中の `===` には届かない

`Integer#===`・`Float#===` を開いて定義し直すプログラムは、これまでどおり断る（`tableOnlyNames`）。

## 一緒に直したもの

- 数の `==` は、相手の `==` が返した値を true か false に直す（`num_equal`）。前は `1 == obj` が `0` や `nil` をそのまま返していた。
  二項演算 `binopD` の中で直したので、`===` も同じになる
- `inf == Complex(0, 0)` は、左右を入れ替えて比べる。前は `Complex(inf, 0)` を作ろうとして対象外になっていた
- `case @x` を `if` に書き換えるとき、パターンの `==`・`===` や式が何かを書き換えるかもしれなければ、`@x` を先に1度だけ読む。
  前は数のリテラルがあるときだけそうしていて、`when n` や `when change` が `@x` を書き換えると、後のパターンが新しい値と比べていた

## 読む側から消したもの

意味論が正しくなったので、偽になるのを避けるための読み方をやめた。

- `==` を定義したプログラムで、`any?(n)`・`n === v`・`in ^n` を断っていた検査
- 数のリテラルの `2 === v` と `in 2` を `==` に読み替えていたところ
- `CasePass` が、数のパターンと一緒に書いてよいパターンを限っていたところ。`when 3, n` のように変数を混ぜた `case` も読む

`case` の `when 2` は、いまも `if` に書き換える。`Expr.caseWhen` はメソッドを呼ばない。

あわせて、String の `"a" === v`・`"a".eql?(v)` は、ユーザーのクラスのオブジェクトなら偽とした（前は対象外）。CRuby が見る `to_str` は、
ユーザーのクラスに定義させていない。

前の記録の [case-when-equality](2026-12-24-case-when-equality.md) のうち、`==` への読み替えと「書き換えないとき」の1つ目と2つ目は、
これで使わなくなった。`2 === obj` の Spinel との違いは、`case_comparable_spinel_bugs.rb` から下の別のファイルに分けた。

## 残したもの

どれも、値を間違えずに対象外で止まる。

- オブジェクトを受け手にした `v === 2`（`Object#===`）と、それを使う `[2].any?(v)`・`when v`
- 数の範囲とオブジェクトの `(1..4) === v`
- 配列の中の比較 `[2] == [v]`

## 見つけた Spinel との違い

- `2.0 === v` がいつも偽、`2 === v` は NotImplementedError。`[v].grep(2)` は NoMethodError（`number_case_equality_spinel_bugs.rb`）
- `any?(2)` などが、答えの決まったあとも残りの要素の `==` を呼ぶ（`pattern_predicate_spinel_bugs.rb`）
- 同じ `==` を Integer だけで呼んでいるプログラムで、`when 2.0` が `==` を呼ばずに偽になる（`case_float_pattern_spinel_bugs.rb`）

## 確かめ方

- `tests/programs/number_case_equality.rb` で、CRuby・Spinel・意味論の出力が一致する。`number_equality_bool.rb`（真偽値でない値を
  返す `==`・無限大と NaN）と `case_subject_once.rb`（比べる値を1度だけ読む）も同じ
- `harness/value_key_check.rb` の4つに1つを、数とも等しくなるオブジェクトを数のパターンで調べるメソッドにした。48 個のシードの 1,920 個で、
  CRuby と意味論が一致した。Spinel は上の違いがあるので比べない
