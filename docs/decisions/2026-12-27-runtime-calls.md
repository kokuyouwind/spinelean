# 呼び先と渡すブロックが、動かすときに決まる呼び出し（2026-12-27）

## 困りごと

Spinel のテストのうち 206 本が、読めるのに、次のどちらかで対象外になって止まっていた。

- Method・Proc・ブロックの受け渡し（110 本）: `def f(o, &b) = o.map(&b)` のように、中身のわからない Proc を、受け手もわからないメソッドに渡す形
- 呼び先の決まらない `send`・`method`・`respond_to?`・`instance_exec`（96 本）: `o.public_send(name, *args)` の受け手も名前も、値を見るまで決まらない形

読む側の書き換え（docs/decisions/2026-12-24-runtime-send.md）は、名前の候補を文面から集めて `case` に開く。候補が多いか、文面にないと止まる。

## 決めたこと

- **組み込みの値への `send`**: 意味論が、値を見て呼び先を決める（`sendPlan?`・`sendProcPlan?`）。CRuby のそのクラスが public に持つ名前なら
  `v.m(…)` と同じに動かし、どこにもない名前なら NoMethodError、名前が Symbol でも String でもなければ TypeError にする。private の名前と、
  直接呼んだときと違う形に読む呼び出し（`sendSkip`）は対象外のまま
- **オブジェクトへの `send`**: `instance_variable_get`・`==`・`nil?`・`initialize`・`class` など、定義していなければ Object のメソッドになる名前を足す
  （`ivarSend?`・`objSendForm?`・`reinitCall?`）
- **`yield` でブロックを呼ぶメソッドに `&p` を渡す**: `g(引数) { |x| p.call(x) }` を本体にしたメソッドを作って呼ぶ（`invokeYieldProcO`）。
  ブロックを書いた呼び出しの意味論をそのまま使うので、`break` や例外の規則を写し直さなくてよい。lambda は渡る値の数で例外になるので、
  `g` のどの `yield` も同じ数の値を渡すとき（`Expr.yieldsN`）だけにする
- **組み込みのメソッドに `&p` を渡す**: 渡る値の数がいつも同じメソッドの表（`yieldCount?`）にあるものだけ、lambda も受け取る。ブロックを使わない
  メソッド（`blockUnusedNames`）は、ブロックなしの呼び出しと同じ
- **`:m.to_proc` の値**: 引数が `*r` だけの lambda としてヒープに置く（`symProcObj`）。CRuby は同じ Symbol の Proc を使い回すので、表に1つだけ置く
- **`*r` だけの Proc**: 引数の名前を `*r` と表し、呼ぶときに新しい配列にまとめる（`procCallO`）。ほかの Proc の呼び出しは前と同じ関数のまま
- **ブロックを中で渡していく Proc**（`procHandsBlock`）に、さらにブロックを渡す `f.call(x) { … }` は対象外で止める。渡らなかったブロックを捨てると違う値になるため
- **例外の文の中のクラスの名前**: クラスか上のクラスに `def self.name` があり、文字列のリテラルを返すなら、その文字列にする（`shownClass?`）。ほかの本体なら対象外
- **読む側**:
  - 名前を書いた `xs.send(:first)` は、組み込みのメソッドの名前だけなら直接の呼び出しに読む（`source_rewrite_core_sends.rb`）。send は private の
    メソッドも呼べるので、組み込みのクラスかこのファイルが private にしうる名前（`Random#state`・`private_class_method :new` など）は、そのまま残す
  - 自分で定義した `instance_exec`・`instance_eval` は、別の名前にして、受け手のクラスで分ける（`source_rewrite_own_exec.rb`）。
    `private` のあるファイル、送る名前が文面からわからないファイル、`__method__` などで名前を読むファイル、定義がそろう前に
    呼び出しが動くファイルでは、書き換えない
- **private のメソッド**: 意味論は、どのメソッドが private かを持たない。`private` のあるファイルのクラスに印（`%private`）を足し、`public_send` と
  Symbol の Proc で呼ぶと対象外で止める。`public_send(:initialize)` は NoMethodError にする

## 直した誤り

見直しで、ランダムに作った約 13 万本を CRuby と比べ、main に前からあった誤りも直した。

- Enumerable を include したクラスの `each` が、値を渡さないか2つ渡すとき、`o.map(&lambda)` などが違う数の値で lambda を呼んでいた。対象外で止める
- `Struct#zip` と `Array#slice_after` に lambda を渡す形が、違う値になっていた。対象外で止める
- `m(&:size)` の `size` を自分のクラスにも定義しているファイルで、組み込みの `size` を呼んでいた
- ブロックつきの `Set#to_set` が、ブロックを捨てていた
- `def self.name` を持つクラスの NoMethodError の文が、元の名前になっていた
- `Enumerator.new` のあるファイルで、ブロックを取る自作の `size` に `v.size { … }` と渡したブロックを捨てていた。このファイルは読まない（`source_rewrite_cursors.rb`）

## 考えた別の案

- 名前の候補を、読む側でもっと集める: 名前を値の表や引数から取る形は、文面をたどっても候補が決まらない。候補が全部のメソッドになると、`case` が大きくなりすぎる
- 組み込みのメソッドがブロックを呼ぶところに、Proc の呼び出しを直接書く: 組み込みごとにブロックの評価の規則があり、証明の書き直しも要る。
  ブロックを書いた呼び出しに置きかえれば、組み込みの側は変えなくてよい

## 対象外のまま

- private のメソッドの Method、クラスの関数の中の `define_method`、`send` に渡す `**k`、トップレベルの関数をオブジェクトの `send` で呼ぶ形
- 受け取る数の決まらない `*r` の Proc を、値の数の決まらないメソッドに渡す形
- Proc の `freeze`・`hash`、`allocate` を `send` で呼ぶ形、番地が出る例外の文
- 自分で定義した `instance_exec` を、受け手を書かずに呼ぶ形

## 効果

CRuby モードの意味論が CRuby と最後まで一致する Spinel のテストの数を、main と比べた。

- Spinel のテスト: 82 本増えた（対象外→一致 78 本、読めない→一致 4 本）。このうち題材の 206 本では 80 本。違う値になったもの、一致しなくなったものは 0 本
- bootstraptest: 前の数え直し（main ad004547）から対象外→一致が 3 本。後退は 0 本

## 確かめ方

- `make runtime-send-check`（`--seed N`）: 名前・受け手・引数・ブロックが実行時に決まる呼び出し。5本に1本は、渡したブロックがその先でさらに渡る形
- `make instance-exec-check`・`make block-value-check`
- tests/programs の runtime_calls・symbol_proc_values・own_instance_exec_super・own_instance_exec_by_name・own_class_name_errors・send_top_level_or_core・meter_reading
