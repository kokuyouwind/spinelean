# 外のリポジトリで Ruby に Lean の証明をつける使い方（2026-12-14）

ユーザーの依頼: spinelean をツールとして配り、spinelean の外のリポジトリ（例: spinelean-examples）で Ruby のコードに Lean の証明を
つけられるようにしたい。RubyOS の実験（docs/decisions/2026-12-13-class-consts-functions.md の周辺）のように外のコードを spinelean の
中へ入れる方針は取らない（ユーザー判断 2026-12-13）。ここでは、その使い方の最小の試作と、決めたこと・決めていないことを書く。

## できたこと

外のリポジトリの形（例は kokuyouwind/spinelean-examples）:

```
lakefile.toml        spinelean を Lake の git 依存（subDir = "lean"）で固定する。init が作る
lean-toolchain       spinelean と同じ版
spinelean.txt        定理の対象（「パス モジュール名 [output-by-spec]」。harness/targets.txt と同じ形）。このファイルがあるディレクトリがプロジェクトの根
lib/*.rb             証明の対象の Ruby（Ruby は書き換えない。結びつけはモジュール名だけ）
Proofs/Gen/<M>.lean  生成物（Ruby の AST と読める Lean のコード。手で編集しない）
Proofs/Specs/<M>.lean 定理。「メソッドの仕様」の見出しより上は生成、下は手で書く
```

bin/spinelean は、いまのディレクトリかその親に `spinelean.txt` があればプロジェクトのモードで動く（なければこれまでどおり
spinelean 自身のリポジトリのモード）。変わるのは置き場所と Lake の使い方だけで、読み込み・意味論・定理の形は同じ。

| コマンド | 内容 |
| --- | --- |
| `init [--git URL] [--rev COMMIT \| --path DIR]` | lakefile.toml・lean-toolchain・spinelean.txt・.gitignore を作る。rev は既定で bin/spinelean の checkout の HEAD |
| `check` / `run` / `lean` | これまでどおり（プロジェクトの外の Ruby も読める） |
| `add FILE.rb Module [--by-spec]` | 対象に足し、`Proofs/Gen/`・`Proofs/Specs/` を作り、Lean で確かめる |
| `gen [--check]` | 生成物を作り直す。`--check` は Ruby と一致するかだけ確かめる（spinelean 自身の `make ruby-lean` 相当） |
| `specs [--update]` | これまでどおり。Specs の生成部分の一致と sorry・手で書く定理の有無 |
| `audit` | Specs の全定理の `#print axioms`。propext・Classical.choice・Quot.sound 以外と、`sorry`・`native_decide`・`axiom`・`implemented_by`・`unsafe` の文字を拒む |
| `verify [--no-run]` | CI で呼ぶ1本。gen --check → specs → lake build → audit → CRuby・Spinel・意味論の差分テスト（`run`）を順に流し、1つでも落ちたら止まる |

harness/project_check.rb（make check の project-check）が、init → add → verify → Ruby を書き換えて gen --check が落ちる → sorry を入れて
specs が落ちる、までを使い捨てのプロジェクトで確かめる。

## 決めたこと

- **Lean の部分は Lake の git 依存で固定する**（`rev` はコミット。タグ・ブランチは動くので使わない）。spinelean を意味論を変えるたびに
  外のリポジトリが `rev` を上げる運用になる。Mathlib のような追加の依存は要らない
- **Ruby と定理の結びつけは `spinelean.txt` のモジュール名だけ**。Ruby にコメント（`# @proof ...`）を足さない（Ruby を汚さず、
  同じ Ruby を CRuby・Spinel でそのまま動かせる）。生成物は Ruby から機械的に作り直せるので、Ruby を書き換えると `gen --check` が落ち、
  定理は新しい AST に対して Lean が通らなくなったところで壊れた場所が分かる
- **Ruby の読み込み（Prism・harness/ast.rb）は bin/spinelean の checkout が持つ**。外のリポジトリは `SPINELEAN_HOME` のような場所に
  spinelean を checkout して `$SPINELEAN_HOME/bin/spinelean` を呼ぶ。lakefile の `rev` と checkout の HEAD が違うと verify が知らせる
  （止めない）。これは信頼する基盤（docs/trust-boundary.md の Ruby→AST）のままで、外に出ても変わらない
- 名前は init・add・gen・audit・verify。コーディネーター案の `extract` は add に含めた（生成と定理のひな形が1回で出るため）

## 決めていないこと（ユーザーの判断が要る）

1. **配り方**: いまは「spinelean を checkout して bin/spinelean を呼ぶ」。gem にする場合、Prism と CRuby の版（4.0.4）、Spinel のビルド、
   Lean の版が絡む。gem は Ruby の読み込みと CLI だけを配り、Lean の部分は Lake の git 依存、という分け方を考えている
2. **初回ビルド**: 依存の SpinelSem のビルドが、成果物がない環境で約40分かかる（意味論が大きい）。外のリポジトリ向けに
   ビルド済みの成果物を配る（Lake の `cache` やリリースの tarball）か、CI のキャッシュに任せるか
3. **Lean の部分の rev を上げる運用**: 意味論が足りない Ruby に出会ったら spinelean 側を直し、外のリポジトリの rev を上げる。
   spinelean の更新で、外のリポジトリの既存の Gen・Specs が壊れる（意味論の変更が証明を壊す）ことがありうる。外のリポジトリの CI が
   ここで落ちるので、rev を上げるときは `verify` で壊れた証明を知る
4. **名前空間**: 生成物と Specs は `SpinelSem.FromRuby.<M>`・`SpinelSem.Specs.<M>` の名前空間のまま（置き場所だけを
   `Proofs.Gen`・`Proofs.Specs` にした）。外のリポジトリ用に変えるなら生成の部分に手を入れる必要がある
5. **Ruby が複数ファイルのとき**（require・クラスの開き直しなど）は、いまのサブセットの範囲のまま。外のコードに出会ったときに広げる
