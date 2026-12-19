# spinelean

[English](README.md) | 日本語

[Spinel](https://github.com/matz/spinel) が扱う静的サブセットの Ruby コードに対して、Lean 4 で形式証明を書けるようにする非公式ツール。

> **注意:** spinelean は個人による非公式ツールであり、Spinel プロジェクトとは関係がない。名前は **Spinel** と **Lean** に由来する（読み: スピネリーン、`/spɪnəˈliːn/`）。

> **実験段階:** spinelean は開発中のツールである。対応する Ruby の範囲、Lean の定義、定理の名前、CLI はよく変わり、互換性のない変更も予告なく入る。安全性が重要な用途にはまだ使わないこと。

対応する文法・クラス・メソッドの一覧、文法のリファレンス、意味論を数式でまとめたページは [GitHub Pages](https://kokuyouwind.github.io/spinelean/ja/) で見られる。

- **注釈なしの通常の Ruby:** CRuby でも Spinel でもそのまま動く Ruby コードを書く（専用の構文や証明コメントは不要）
- **読める Lean コードへの変換:** `bin/spinelean add` が Ruby ファイルを Lean 意味論の AST と読める形の Lean コード（`RubyM`）へ変換し、プログラム全体の出力に関する定理を自動で証明する
- **Lean 4 での仕様証明:** 変換後の `RubyM` コードに対して、任意の入力で成り立つ性質（CRuby の多倍長整数と Spinel の 64 ビット整数の違いを含む）を書き足して証明できる
- **差分テストによる裏づけ:** 実行可能な Lean 意味論が Ruby の挙動を再現していることは、CRuby・Spinel・意味論の差分テストで継続的に確かめる
- **軽量な Lean ビルド:** Lean パッケージは Mathlib に依存しない

## 例: Ruby コードから Lean の証明まで

まず、通常の Ruby ファイルを用意する（[`tests/programs/fib.rb`](tests/programs/fib.rb)）。

```ruby
def fib(n)
  if n < 2
    n
  else
    fib(n - 1) + fib(n - 2)
  end
end

puts fib(20)
```

CRuby・Spinel・意味論で結果を比較し、証明の対象に登録する。

```sh
bin/spinelean run tests/programs/fib.rb        # CRuby・Spinel・意味論で実行して比べる
bin/spinelean add tests/programs/fib.rb Fib    # Lean の AST・RubyM を生成し、全体の出力の定理を証明する
```

`spinelean` は `fib` を読める形の Lean コード（`RubyM`）として [`lean/SpinelSem/FromRuby/Fib.lean`](lean/SpinelSem/FromRuby/Fib.lean) に生成し、評価器と一致することの定理（`Fib.Code.fib_eq`）もあわせて出力する。

```lean
def «fib» (call : Callee) : RubyM Value := do
  if (← binop .lt (← var "n") (← lit 2)).truthy then
    var "n"
  else
    binop .add
      (← call "fib" [← binop .sub (← var "n") (← lit 1)])
      (← call "fib" [← binop .sub (← var "n") (← lit 2)])
```

このコードをもとに、メソッドの仕様（任意の入力で成り立つ性質）を [`lean/SpinelSem/Specs/Fib.lean`](lean/SpinelSem/Specs/Fib.lean) へ書き足して証明できる。

```lean
-- CRuby モード（多倍長 Integer）では、どんな n でもフィボナッチ数 fibSpec n を出力する
theorem fib_rb_cruby (n : Nat) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .cruby fuel [.defn Fib.fib, .expr (.puts [.call "fib" [.int n]])] =
        DSL.expected (fibSpec n : Int)

-- Spinel モード（64 ビット符号付き Integer）では、n ≤ 92 なら同じ結果になり…
theorem fib_rb_spinel (n : Nat) (h : n ≤ 92) : ...

-- …93 ≤ n ≤ int64Max では何も出力せず RangeError で止まる
theorem fib_rb_spinel_overflow (n : Nat) (h1 : 93 ≤ n) (h2 : (n : Int) ≤ int64Max) : ...
```

## クイックスタート

### 自分の Ruby コードで使う（gem）

`spinelean` の gem を入れると、自分のリポジトリにある Ruby コードについて証明を書ける。Ruby のファイルには手を入れず、証明はその横に置く。この形で作った完全なプロジェクトが [spinelean-examples](https://github.com/kokuyouwind/spinelean-examples) にある。

必要なもの:

- **CRuby 4.0.x**（gem は Ruby 4.0 以上が必要。CRuby に同梱の Prism を使う）
- **[Spinel](https://github.com/matz/spinel)** の実行ファイル
- **[`elan`](https://github.com/leanprover/elan) で入れた Lean 4**（版は `spinelean init` が `lean-toolchain` に書く）
- **`timeout` コマンド**（GNU coreutils 版。`check` と `add` が呼ぶ。Linux は通常入っている。macOS は `brew install coreutils` で入れ、その `gnubin` ディレクトリを PATH に加える）

```ruby
# lib/clamp.rb
def clamp(x, lo, hi)
  if x < lo
    lo
  elsif x > hi
    hi
  else
    x
  end
end

puts clamp(5, 0, 10)
puts clamp(-3, 0, 10)
puts clamp(42, 0, 10)
```

```sh
gem install spinelean                      # Gemfile に `gem "spinelean"` を書いて `bundle install` でもよい
export CRUBY=/path/to/ruby SPINEL=/path/to/spinel

mkdir my-proofs && cd my-proofs && git init
spinelean init                             # lakefile.toml・lean-toolchain・spinelean.txt・.gitignore を作る
mkdir lib && $EDITOR lib/clamp.rb            # ふつうの Ruby を書く（上の Clamp の例のようなもの）

spinelean check lib/clamp.rb                 # 対応するサブセットに入っているか
spinelean add lib/clamp.rb Clamp               # Proofs/Gen/Clamp.lean と Proofs/Specs/Clamp.lean を作り、プログラム全体の出力を証明する
$EDITOR Proofs/Specs/Clamp.lean              # 見出しの下に自分の定理を書く
spinelean verify                           # 生成物の一致・lake build・公理の検査・CRuby/Spinel/意味論の差分実行
```

Bundler を使うときは、各コマンドの前に `bundle exec` を付ける。コマンドは `spinelean.txt` があるディレクトリ で実行する。

知っておくこと:

- **最初の Lean のビルドは、ビルド済みの意味論を落とす。** `spinelean add`（と `verify`）は `lake` を呼び、spinelean の Lean の部分を取得する。リリースした版を Linux x86_64 か macOS arm64 で使うときは、Lake がタグの GitHub Release からビルド済みの意味論（約 400 MB）を落とすので、最初のビルドは数分で済む。ほかの環境や、落とせなかったときは意味論全体をコンパイルするので数十分かかる。ビルド済みのものを信頼せず、手元の Lean のカーネルで意味論を確かめたいときは、`.lake/packages/spinelean/lean/.lake` を消してから `lake build --no-cache` を流す（`--no-cache` だけでは、落としてあるものをそのまま使う）。
- **gem と Lean の部分は同じリリースで使う。** `spinelean init` は、`lakefile.toml` の Lean の部分を gem の版のタグ（`v<版>`）のコミットに固定する。2つが違うとコマンドが止まるので、上げるときは両方いっしょに上げる（`Gemfile` の版と `rev` を変え、`lake update spinelean` を流す）。
- **重いプログラム。** `add` はプログラム全体の出力を Lean のカーネルで評価して証明する。呼び出しやループの回数が多いプログラム（たとえば `fib(20)`）ではメモリが足りなくなることがあり、そのときは変更を元に戻して `--by-spec` を案内する。`SPINELEAN_LEAN_MEMORY` と `SPINELEAN_LEAN_TIMEOUT` を上げて試してもよい。
- **gem に入っているのは CLI だけ。** Lean の意味論は gem ではなく Lake の git 依存から来る。

### このリポジトリの clone で使う

以下のコマンドは、このリポジトリの checkout で `tests/programs/` と `lean/SpinelSem/` を対象に動かす。

#### 前提環境

- **Lean 4**（[`lean/lean-toolchain`](lean/lean-toolchain) でバージョンを固定、`elan` で管理。Mathlib 不要）
- **CRuby**（Prism 同梱版。CRuby 4.0.4 で検証済み）
- **[Spinel](https://github.com/matz/spinel)** バイナリ

#### セットアップと最初の実行

```sh
# 1. CRuby と Spinel のバイナリを環境変数で指定する
export CRUBY=/path/to/ruby
export SPINEL=/path/to/spinel

# 2. Lean の意味論と評価用 CLI をビルドする
cd lean && lake build && cd ..

# 3. Ruby ファイルが spinelean の Ruby に収まるか・意味論で挙動が定まるか確認する
bin/spinelean check tests/programs/sieve.rb

# 4. CRuby・Spinel・意味論で実行して結果を比べる
bin/spinelean run tests/programs/sieve.rb

# 5. 生成される Lean AST と読める Lean コード（RubyM）を表示する
bin/spinelean lean tests/programs/sieve.rb Sieve
```

## これまでの証明例

フィボナッチやエラトステネスの篩といった小さな例だけでなく、Ruby の標準ライブラリやランタイムの土台となる実装についても仕様を証明している。

- **`Integer#times`**（[`int_times.rb`](tests/programs/int_times.rb) / [`Specs/IntTimes.lean`](lean/SpinelSem/Specs/IntTimes.lean)） — CRuby 4.0.4 の `numeric.rb` 由来の Ruby 実装。任意のブロック（`break`・`next`・`return`・例外・出力を含む）について、意味論の組み込み `times` と一致することを証明。
- **`Integer#to_s(base)` と `String#to_i(base)`**（[`int_base.rb`](tests/programs/int_base.rb) / [`Specs/IntBase.lean`](lean/SpinelSem/Specs/IntBase.lean)） — Pure Ruby の基数変換実装について、2〜36 進の数字だけで先頭 0 が付かない文字列になり、`str_to_i(int_to_s(n, base), base) == n` の往復が成り立つことを証明。
- **グレゴリオ暦とユリウス通日の変換**（[`date_jd.rb`](tests/programs/date_jd.rb) / [`Specs/DateJd.lean`](lean/SpinelSem/Specs/DateJd.lean)） — Pure Ruby 版 `ruby/date`（Spinel の `packages/date` 経由）由来。有効な年月日と通日の双方向の往復を証明。
- **`Integer#gcd`・`Integer#lcm`**（[`int_gcd_open.rb`](tests/programs/int_gcd_open.rb) / [`Specs/IntGcdOpen.lean`](lean/SpinelSem/Specs/IntGcdOpen.lean)） — Spinel の `builtins/integer.rb` を組み込みクラスを開く構文（`class Integer`）のまま写し、Lean の `Int.gcd`・`Int.lcm` との一致と、非整数引数での `TypeError` を証明。
- **`Observable`**（[`observable.rb`](tests/programs/observable.rb) / [`Specs/Observable.lean`](lean/SpinelSem/Specs/Observable.lean)） — Spinel の `packages/observer` を写したもの。`notify_observers` は `changed` でなければ誰にも通知せず、`changed` なら登録した順に1回ずつ通知することを証明。通知の途中では、順番の前に外された観測する側は飛ばし、書き換えた呼ぶメソッドを呼ぶ。新しく登録すると CRuby と同じく `RuntimeError` になり、通知はそこで止まる。
- **バイト単位の切り詰めでエンコーディングのエラーが起きない**（[`byte_truncate.rb`](tests/programs/byte_truncate.rb) / [`Specs/ByteTruncate.lean`](lean/SpinelSem/Specs/ByteTruncate.lean)） — 正しい UTF-8 の String `s` と 0 以上の整数 `n`（Spinel モードでは int64 の範囲）について、`byteslice` と `valid_encoding?` で書いた `truncate_bytes(s, n)` は、`s` の先頭 `n` バイト以内でいちばん長い正しい UTF-8 を返すことを証明。
- **`Comparable`・`Enumerable` まわり**（[`Specs/MoneyClamp.lean`](lean/SpinelSem/Specs/MoneyClamp.lean)、[`Specs/ScoreCard.lean`](lean/SpinelSem/Specs/ScoreCard.lean)、[`Specs/ChunkMap.lean`](lean/SpinelSem/Specs/ChunkMap.lean) など） — `clamp`・`between?`・`find`・`any?`・`all?`・`none?`・`uniq`・`tally`・`group_by`・`chunk`・`chunk_while`・`slice_when` や Enumerator 連鎖の一般仕様を証明。

## 結果の意味

- **証明済み:** 定理は Lean の意味論（`lean/SpinelSem/`）について成り立つ。`make check` が `lean/SpinelSem/` 内の全定数を監査し、許可する公理が `propext`・`Classical.choice`・`Quot.sound` のみであることと、`sorry`・`axiom`・`native_decide`・`@[implemented_by]`・`unsafe` を使っていないことを確かめる。
- **テスト済み:** 意味論と CRuby・Spinel が一致することは差分テスト（手書きプログラムと固定シードのランダム差分テスト）で確かめている。あらゆる Ruby プログラムでの一致を証明しているわけではない。
- **信頼する基盤（TCB）:** Ruby ソースから意味論 AST への変換（Prism と `harness/ast.rb`）と Lean 4 カーネル。一覧は [`docs/trust-boundary.md`](docs/trust-boundary.md) を参照。
- **未対応の挙動は安全側で停止:** 意味論で挙動を定めていないもの（意味論の対象外）に出会うと、近い処理へ読み替えたりせず、理由と位置を表示して停止する。

## 対応範囲とカバレッジ

扱える Ruby の範囲（spinelean の Ruby）は、Spinel が対応する Ruby の文法要素を網羅するところまで広げていく（計画は [`docs/roadmap.md`](docs/roadmap.md)）。正規表現・StringIO・`Mutex` / `Queue`・`Marshal` は意味論に入っている。外からの入力（`gets`・`ARGV`・`ENV`・`File`・`system`）とスレッドはまだで、`respond_to?`・`__send__`・`method(:name)` のほかのメタプログラミングは対象外とする。

進み具合は `make coverage` を使い、人手で選別していないテスト群（Spinel のテストと CRuby の `bootstraptest`）を流して通過件数と未対応の理由を [`docs/coverage/`](docs/coverage/) に記録して測っている。

| テスト群 | 通過（意味論と一致） | 不一致 | 合計 | レポート |
| --- | ---: | ---: | ---: | --- |
| Spinel テスト（`2026.10.25`） | 1,688 (19.7%) | 18 | 8,588 | [`docs/coverage/spinel.md`](docs/coverage/spinel.md) |
| CRuby `bootstraptest` `assert_equal`（`v4.0.4`） | 534 (31.5%) | 0 | 1,694 | [`docs/coverage/bootstrap.md`](docs/coverage/bootstrap.md) |

（2026-12-19 時点。不一致の 18 件はこの計測で見つかった意味論の誤りで、多くは Rational・Complex の計算と `Range#bsearch`。[`CHANGELOG.md`](CHANGELOG.md) の既知の問題を参照）

## コマンド一覧（`bin/spinelean`）

| コマンド | 説明 |
| --- | --- |
| `bin/spinelean check FILE.rb` | `FILE.rb` が spinelean の Ruby に収まるか、CRuby / Spinel 両モードの意味論で挙動が定まるか確認する（未対応箇所は書き換え案付き、対象外は停止位置と呼び出し経路を表示）。 |
| `bin/spinelean run FILE.rb` | CRuby・Spinel・意味論（CRuby / Spinel モード）で実行し、標準出力・終了ステータス・例外を比較する。 |
| `bin/spinelean lean FILE.rb [Module]` | 生成される Lean AST と読める Lean コード（`RubyM`）を標準出力に表示する（ファイルは書き換えない）。 |
| `bin/spinelean add FILE.rb Module` | `FILE.rb` を証明の対象に登録し、`FromRuby/<Module>.lean` と `Specs/<Module>.lean` を生成して、全体の出力の定理を Lean で証明する。 |
| `bin/spinelean add FILE.rb Module --by-spec` | カーネルでの直接計算が重すぎるときに使い、全体の出力の主張とひな形だけを生成する（証明はメソッドの仕様から手で書く）。 |
| `bin/spinelean spec FILE.rb Module [--by-spec]` | `add` が生成する `Specs/<Module>.lean` の内容を標準出力にプレビューする（ファイルは書き換えない）。 |
| `bin/spinelean specs [--update]` | すべての `Specs/*.lean` の生成部分が Ruby ファイルと一致するか確認する（`--update` で見出しより上の生成部分だけを作り直し、手で書いた仕様は残す）。 |
| `spinelean init`・`gen [--check]`・`audit`・`verify [--no-run]` | spinelean の外のプロジェクト（`spinelean.txt` のあるディレクトリ）で使う。spinelean を Lake の依存にしたひな形を作り、生成した Lean を作り直す・確かめる、公理を監査する、CI で要るものを1つのコマンドで流す。 |

`add` の Lean 検証時のメモリと時間の上限は `SPINELEAN_LEAN_MEMORY`（MB、デフォルト `4096`）と `SPINELEAN_LEAN_TIMEOUT`（秒、デフォルト `300`）で調整できる。上限を超えたり証明に失敗したりした場合は変更を元に戻し、`--by-spec` の利用を案内する。

## 次に読むドキュメント

| やりたいこと | 始める場所 |
| --- | --- |
| リリースごとの変更を見る | [`CHANGELOG.md`](CHANGELOG.md)（英語） |
| 通常の Ruby を spinelean の Ruby に書き換える | [`docs/spinelean-getting-started.md`](docs/spinelean-getting-started.md) |
| メソッドの仕様を Lean 4 で書いて証明する | [`docs/spinelean-spec-guide.md`](docs/spinelean-spec-guide.md)、[`Specs/Fib.lean`](lean/SpinelSem/Specs/Fib.lean)、[`Specs/IntGcdOpen.lean`](lean/SpinelSem/Specs/IntGcdOpen.lean) |
| 自分のリポジトリの Ruby に証明をつける（spinelean の外で使う） | [`docs/decisions/2026-12-14-external-project.md`](docs/decisions/2026-12-14-external-project.md)、例: [spinelean-examples](https://github.com/kokuyouwind/spinelean-examples) |
| 意味論の定義と対応範囲を読む | [`lean/SpinelSem/Eval.lean`](lean/SpinelSem/Eval.lean)、[`docs/trust-boundary/semantics.md`](docs/trust-boundary/semantics.md) |
| 何が証明済みで何を信頼しているか確認する | [`docs/trust-boundary.md`](docs/trust-boundary.md) |
| 今後の計画と外部テストのカバレッジを見る | [`docs/roadmap.md`](docs/roadmap.md)、[`docs/coverage/`](docs/coverage/) |
| 貢献する（準備・プルリクエスト・証明の決まり） | [`CONTRIBUTING.ja.md`](CONTRIBUTING.ja.md) |
| リポジトリ構成と AI エージェント向けの決まりを確認する | [`CLAUDE.md`](CLAUDE.md) |

## 開発と検査

すべての検査をまとめて実行するには、次を使う。

```sh
make check
```

`make check` は Lean のビルド、`sorry`・公理の監査（`scripts/check-proofs.sh` と `scripts/AxiomAudit.lean`）、パーサと意味論の対応表の照合、生成物の鮮度検査、CRuby・Spinel・意味論の差分テスト、固定シードのランダム差分テスト、`bin/spinelean` のスモークテストを一括で実行する。

## 関連研究

- **[ruby-lean](https://github.com/sam-xif/ruby-lean)** は、知る限りいちばん近いプロジェクトである。Lean で Ruby の意味論を機械化し（Prism・脱糖・実行できる CESK 機械）、CRuby の `bootstraptest` と突き合わせ、Sorbet の型の型検査器の健全性を証明している。開発中のブランチでは、Ruby のソースに事前条件・事後条件の契約を書き、Lean の Hoare 論理で証明する Dafny 風の検証も試している（ループとブロックはまだ扱わない）。spinelean との違いは次の3点。
  - **仕様を置く場所。** spinelean は Ruby に手を加えない。仕様は、各メソッドを読める Lean のコード（`RubyM`）に訳したものについての Lean の定理として書き、Ruby のファイルとは名前だけで結ぶ。
  - **対象。** spinelean は [Spinel](https://github.com/matz/spinel) がコンパイルできる Ruby を対象にし、意味論を CRuby と Spinel の両方と突き合わせる（多倍長と 64 ビットの整数の違いを含む）。
  - **ループとブロック。** spinelean はすでに `while` ループ、ブロック、`yield`、`Enumerable` のメソッド、`Enumerator` をつないだ処理の仕様を証明している。
- **[Rubernetes](https://github.com/Aqua-218/Rubernetes)** は、Ruby の実装を書き直したモデルについて Lean で性質を証明し、両者を差分テストで結ぶ。Ruby の意味論は持たない。
- **The Essence of Ruby**（APLAS 2014）は Ruby の中核の意味論を紙の上で与えている。

## ライセンス

spinelean は [MIT ライセンス](LICENSE)で公開する。一部のテストプログラムは Spinel と CRuby のコードから写したもので、元のライセンスに従う。詳しくは [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) を参照。
