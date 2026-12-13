# RubyOS のファイルシステム（lib/rubyfs.rb）を spinelean で読んで証明する試し（2026-12-13）

ユーザーの問い「RubyOS のコードで、OS として重要な性質をなにか証明できると面白そう。現実的に可能か、文法が足りないのか、
証明できる性質があまりないのか」に答えるための試し。spinelean の段階とは別の、実験のスレッドで行った。

## 対象

- RubyOS: https://github.com/largo/rubyos（Spinel 系のコンパイラで動かす Ruby 製の OS）。MIT License、Copyright (c) 2026 Largo。
  コミット 640df5928a06db1b1e6f0768fde84f2660f9be20 を使った。ライセンスの全文は THIRD_PARTY_NOTICES.md
- `lib/rubyfs.rb`（`class RubyFS`、ディスクのブロックの表・ディレクトリ・ファイルの保存）。ほかのファイルとのつながりが少なく、
  ディスクを差し替えれば単体で動く

## 書き換えたところ

`tests/programs/rubyos_rubyfs.rb`・`rubyos_rubyfs_disk.rb` の `class RubyFS` は元のファイルのまま。ただし次だけ変えた。

- `String#setbyte` の2か所を `s[i] = b.chr` に（spinelean の Ruby にまだない。ASCII の文字では同じ結果）。行末に `# spinelean:` と
  元の文を残した
- ディスク（`lib/ata.rb` の `AtaDisk`）の代わりに、定数 `SECTOR_BYTES` だけの `AtaDisk` と、セクタを Hash に置く `MemoryDisk`
  （`test/rubyfs_test.rb` の MemoryDisk と同じメソッド）を足した

読めるようにするために足した文法（クラスの本体の定数・クラスの関数・引数のない `private`・`Array.new`）は
docs/decisions/2026-12-13-class-consts-functions.md。

### initialize の中の self のメソッドの呼び出し（`Eval.lean`）

`RubyFS#initialize` は `plan_layout` などの自分のメソッドを呼ぶ。これまでの意味論は initialize の中の `self` を
意味論の対象外にしていた（作りかけのオブジェクトをまだ値として持っていなかったころの名残り）。ヒープに置くクラスでは、
initialize の環境の `ctorKey` がもうオブジェクトの番地 `.ref c a` を持っているので、`evalSelf` はそれを返すようにした。
Data のように値で持つクラス（`ctorKey` が `.ref` でない）は、これまでどおり対象外。`tests/programs/init_self_call.rb` で
CRuby・Spinel・意味論が一致することを確かめた。

## 証明したこと（lean/SpinelSem/Specs/RubyosRubyfs.lean）

- `RubyFS.blocks_for(bytes)` は `bytes ≤ 4096 n < bytes + 4096`（ブロックの数は足りて、1ブロックより余らない）
- `RubyFS.checksum(text)` は 32 ビットの FNV-1a で、`0 ≤ sum < 2^32`（ディスクの 32 ビットの欄にそのまま書ける）。ASCII の文字列について
- 空きブロックの数え直し `free_unclaimed_blocks`: データ領域のうちどのファイルも持っていないブロックをすべて表で FREE にし、
  `@free_blocks` をその数にする。ほかのインスタンス変数・ファイルが持つブロックの表の欄・定数は変えない。さらに、ファイルが持つ
  ブロックの欄が FREE でないなら（`chains_valid?` が通ったファイルでは、欄は次のブロックか終わりの印）、`@free_blocks` は
  表で FREE のデータ領域のブロックの数に等しい（空きの数と表が食い違わない）
- 部品として `mark_table(block, value)` の仕様

ヒープの上の配列とインスタンス変数を書き換える while を、不変条件（`whileM_inv_eq`）で証明できた。前提は、インスタンス変数が
指す配列の長さ・番地が互いに違うこと・定数の値（`FREE = 0` など）で、どれも `initialize`・`load_table` の後に成り立つ形。

## 読めなかったもの（OS 全体を調べた結果）

`os.rb` から `require_relative` をたどって全部つなげた 26,283 行を `bin/spinelean check` にかけると、足した文法のあとも約 1,200 か所が
spinelean の Ruby の外だった。多い順に:

- ハードウェアを触る組み込み（`HW.*` の native 呼び出し 166 か所、`Gfx`・`Fluxpinel`・`Fiber` など）。意味論に持ち込むなら、
  呼び出しを外から与える関数（オラクル）として扱う設計が要る
- 他のモジュールの定数 `A::B`（開き直したモジュール・読めなかったモジュールの中のもの、`Float::` など）
- 配列・Hash のリテラルでないものの `freeze`（114）、ASCII でない文字列（94）
- モジュールの本体の定義でない文（70）、モジュールのインスタンス変数（72）
- キーワード引数（64）、`format` の書式の曖昧なもの（42）、定数を並べた `when`（41）、`nil?`（20）、正規表現（9）、
  `*` つきの多重代入（7）、自分のクラス・モジュールの開き直し、`Interrupt` などの例外クラス

## ほかの部品の見通し

- `lib/net/base64url.rb`: `force_encoding` だけ足せば読める。ASCII の範囲なら `decode(encode(x)) = x` の往復は証明できそう
- `lib/net/bytes.rb`（ネットワークのバイト列）: 正規表現と配列の `freeze` が要る
- 電卓の構文解析（`CalculatorParser`）: 読めるが Float の計算なので、仕様は Float の意味論（丸め）で書くことになる
- エディタのバッファ（`text_buffer`）: キーワード引数（7）・正規表現（4）・`*` つきの多重代入・`freeze` が要る

ファイルシステムは「数・長さ・表の整合性」の性質が多く、今の意味論でいちばん証明しやすい部品だった。次の候補は
`allocate`・`release` が `@free_blocks` と表の FREE の数を一緒に動かすこと（mount のあとの不変条件が保存されること）。
