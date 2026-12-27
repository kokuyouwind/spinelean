# 呼び先と渡すブロックが、動かすときに決まる呼び出し

docs/decisions/2026-12-27-runtime-calls.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`read_doubled`・`read_raised`** | `def read(meter, name) = meter.public_send(name)` は、`name` が `"doubled"` でも `:doubled` でも `@n * 2` を、`"raised"` か `:raised` なら `@n + 1` を返す。結果が整数の範囲に入ればどちらのモードでも成り立つ（Specs/MeterReading.lean） |
| `invokeYieldProcO_congr`・`_eventually`、`invokeProcArgO_congr`・`_eventually`、`procCallO_congr`・`_eventually` | Proc を渡す呼び出しは、fuel を増やすと同じ値に落ち着く（DenoteProof.lean） |

## 主張の変更

主要定理の主張は変えていない。意味論が広がったのに合わせて、次の補題に前提を足した。どの前提も、前の意味論が対象外か例外にしていた形を除くもの。

- **`dispatchO_bool`・`dispatchO_nil`・`dispatch_bool`・`dispatch_nil`・`dispatch_range`・`dispatch_frange`**、`Value.builtinSend`（`dispatch_of_noObj` の前提が使う）
  - 足した前提: `runtimeName f = false`（`f` が `send`・`__send__`・`public_send`・`to_proc`・`%splat` でない）。`decide` が埋める
  - 理由: この名前の呼び出しは、値を見て別のメソッドを呼ぶ。前の結論（`evalSend` の値と同じ）は成り立たない
- **`table_proc_call`・`table_proc_call_brk`・`_ret`・`_exc`・`table_lambda_call`・`table_exec_call`**
  - 足した前提: `procRest? ps = none`（引数が `*r` だけの Proc でない）。`no_proc_rest` が埋める
  - 理由: `*r` だけの Proc は、引数を配列にまとめて受け取る。前の意味論には、この Proc がなかった
- **`blockDispatchO_proc_call`**
  - 足した前提: `procHandsBlock st.heap 8 (.ref "Proc" p) = false`（受け取ったブロックを中で渡していく Proc でない）
  - 理由: `:m.to_proc.call(x) { … }` のブロックは `x.m { … }` に渡る。前の結論はブロックを捨てる
- **`objIntrospect_class`・`class_function_call`**
  - 前提の、クラスの関数の名前がぶつからない一覧に `public_send` を足した
  - 理由: クラスの値への `public_send` を、`send` と同じに調べるようになった

## 意味論の範囲

- 組み込みの値への `send`・`__send__`・`public_send`: 名前が動かすときに決まってよい
- `&p`: `yield` でブロックを呼ぶメソッドと、組み込みのメソッドに、Proc・lambda・Symbol の値を渡せる
- `Symbol#to_proc` の値と、`*r` だけの Proc
- 自分で定義した `instance_exec`・`instance_eval` と、そこからの `super`
- NoMethodError の文の、`def self.name` を持つクラスの名前
- 直した誤り: Enumerable のクラスの `each` が値を1つずつ渡さないときの lambda、`Struct#zip` と `slice_after` の lambda、組み込みと同じ名前の自作のメソッドへの `&:size`、ブロックつきの `Set#to_set`

## 信頼する基盤

- 組み込みのメソッドがブロックに渡す値の数の表（`yieldOneNames`・`yieldTwoNames`・`yieldOneStrNames`・`enumManyNames`）と、ブロックを使わないメソッドの表（`blockUnusedNames`）。CRuby 4.0.4 の動きを写した
- `harness/source_rewrite_core_sends.rb`・`harness/source_rewrite_own_exec.rb`（新しい書き換え）
- `harness/ast.rb`: 引数が `*r` だけの Proc を、名前の前に `*` をつけて表す
