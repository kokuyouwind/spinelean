# 定義していないクラスの new と、大きい添字への代入（2026-12-24）

## 直した誤り

### 定義していないクラスの `L.new(args)`

意味論は、引数を評価した後でクラスを探し、`uninitialized constant (L#initialize)` という文の NameError にしていた。
CRuby と Spinel は、引数を評価する前に NameError にし、文は `uninitialized constant L`（クラス `A` の中なら `A::L`）になる。

`harness/ast.rb` が、`L.new(args)` を次の形にする。

| 書いたクラス | 読んだ形 |
| --- | --- |
| 必ず定義した後に動く | これまでどおり `new` |
| 定義より前に動くかもしれない | 定数 `L` を読んでから `new`。`L` は、クラスを定義した後に作る（[2026-12-24-binary-keys-symbols](2026-12-24-binary-keys-symbols.md) と同じ） |
| どこにも定義がない | 定数 `L` を読むだけ（必ず NameError） |

次の2つは、元の文がわからないか、Spinel と CRuby で違うので、この形にしない。定義の前に動けば、意味論の対象外で止まる。

- `Outer::Later.new` のように、書き換えで名前を作ったもの。ない定数が `Outer` なのか `Outer::Later` なのかがわからない
- `P = Struct.new(...)` の `P`。Spinel では、トップレベルの代入より前でも `P.new` が動く

### 大きい添字への代入

`a[2**62] = 2` は、間を nil で埋めた配列を作ろうとして、意味論のプロセスが落ちていた。

| 添字 | CRuby | Spinel | 意味論 |
| --- | --- | --- | --- |
| いまの長さから 2^24 より先（`2**40`・`2**62` など） | NoMemoryError か IndexError | メモリ不足で終わる | 対象外 |
| int64 に収まらない（`2**64`・`-(2**64)`） | RangeError | RangeError | RangeError |

上限の 2^24 は、`a[i, n] = x` や `fill` と同じ。

## 直していない誤り

`"x".ljust(2**62)`（`rjust`・`center` も）は、動かすと意味論のプロセスが落ちる。CRuby と Spinel は NoMemoryError で終わる。
直すには、`evalSend_str_ljust_utf8` と `evalSend_str_rjust_utf8` に「幅が大きすぎない」という前提を足す必要がある。
主張を弱めることになるので、`[1, 2, 3][2**70]` と同じく記録だけにした（`docs/trust-boundary.md` の「わかっている意味論の誤り」）。

## 確かめ方

- `tests/programs/new_before_class.rb`・`array_set_big_index.rb`: CRuby・Spinel・意味論で同じ出力になる
- `tests/spinelean/array_set_huge_index.rb`: 対象外の理由と行を知らせる
- Spinel のテストと `tests/programs` のうち、`new` の読み方が変わった 11 本は、前と同じく全部一致する
