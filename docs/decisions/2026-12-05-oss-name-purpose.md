# 2026-12-05 名前を spinelean にし、目的を「Spinel で書ける Ruby に証明を書けるツール」に広げる

## 背景

OSS として公開する準備として、ユーザーがリポジトリの名前をツールらしい名前にし、目的を
「RubyKaigi の発表のための検証」から「Spinel で書ける Ruby のコードをできるかぎり拾い、そのコードに証明を書けるようにする」へ広げたいと依頼した。

名前を決めるとき、次のことを確かめた。

- BalasRuby は「証明できる Ruby 言語」の見せ方の名前で、Ruby・Spinel と同じ宝石の層にある。書くのは注釈も新しい構文もないふつうの Ruby なので、
  見せ方は「Ruby のコードの証明ツール」のほうが合う（Rust の Aeneas、Haskell の hs-to-coq と同じ見せ方）。サブセットは決まった言語ではなく、広げていく対応範囲として扱う
- 近い先行例に [ruby-lean](https://github.com/sam-xif/ruby-lean)（Apache-2.0）がある。Ruby の実行できる意味論を Lean で持ち、CRuby の bootstraptest と差分テストで合わせ、
  Sorbet の型の健全性と、整数の while ループのプログラムの正しさを証明している。Ruby 全体のモデルを目指す点、読める Lean のコードへの翻訳と Spinel がない点がこちらと違う。
  名前の lean-ruby は取り違えやすいので避けた
- Spinel が扱う Ruby はメタプログラミングを含まない静的に閉じた範囲で、証明できる範囲と重なる。そこで Spinel を主軸にした名前にした
- spinelean は RubyGems・GitHub に同名がない。`spinel-` で始まる名前は Spinel のコミュニティの非公式のツールにも多い（spinel-pg・spinel-http・rubocop_spinel など）。
  公式のツールと取り違えられないよう、README の冒頭に非公式と書く

## 決めたこと

1. ツールの名前は **spinelean**（Spinel ＋ Lean。2026-12-05 ユーザーが決定）。リポジトリ名・コマンド・Lake のパッケージ名をそろえる
2. BalasRuby という言語名は表に出さない。人が書く Ruby のサブセットは「spinelean の Ruby」と呼ぶ
3. 目的は「Spinel で書ける Ruby のコードをできるかぎり拾い、そのコードについての証明を Lean 4 で書けるようにする」。計画（docs/roadmap.md）の文法要素の網羅はそのための手段
4. ruby-lean から2つを取り入れる
   - 手で選んでいないプログラムの集まりを「どれだけ拾えるか」のはしごにする（`harness/coverage.rb`・`make coverage`。Spinel のテストと CRuby の bootstraptest。結果は docs/coverage/）
   - README を「やりたいこと → 始める場所」の表と「結果の意味（証明済み・テスト済み・信じるもの）」から始める
   ブラウザのプレイグラウンドは取り入れない（ユーザーの判断）

## 名前の対応

| 旧 | 新 |
| --- | --- |
| リポジトリ spinel-proof | spinelean（GitHub での改名はユーザーが行う） |
| BalasRuby | spinelean の Ruby |
| `bin/balas` | `bin/spinelean` |
| `BALAS_LEAN_MEMORY`・`BALAS_LEAN_TIMEOUT` | `SPINELEAN_LEAN_MEMORY`・`SPINELEAN_LEAN_TIMEOUT` |
| `harness/balas_*.rb`・`tests/balas*/`・`docs/balas-*.md` | `harness/spinelean_*.rb`・`tests/spinelean*/`・`docs/spinelean-*.md` |
| `make balas-smoke` | `make spinelean-smoke` |
| Lake のパッケージ `spinel_sem` | `spinelean` |

Lean のモジュール名 `SpinelSem`（Spinel のサブセットの意味論）と CLI `spinel-sem` は中身どおりの名前なので変えない。
docs/decisions/ のこれまでの記録は当時の名前のまま残す（ファイル名の `balas` も変えない）。
