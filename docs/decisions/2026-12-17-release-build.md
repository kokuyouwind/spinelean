# gem の利用者の初回ビルドを、ビルド済みの成果物のダウンロードにする（2026-12-17）

ユーザーの疑問（2026-12-17）: gem に全部入れられないか。`bundle install` やその後に、ビルドしていないものが git から落ちてくるのは微妙。

## いまの動き

`gem install spinelean` で入るのは Ruby の CLI と harness だけ（docs/decisions/2026-12-16-gem.md）。`spinelean init` が書く
lakefile.toml は、spinelean リポジトリの `lean/` を Lake の git の依存として gem の `REVISION` に固定する。最初の `add`・`verify` で
Lake がソースを取ってきて、意味論の全体を手元でコンパイルする（数十分）。

## gem に入れない理由

- ソースを gem に入れても、Lake がコンパイルすることは変わらない
- ビルド済みの `.olean` と spinel-sem は Lean の版と OS（ターゲット）ごとに違う。`lean/.lake/build` 全体は展開して 2.6 GB、
  gzip で約 820 MB（2026-12-17、main 622fbac で測った）。RubyGems に OS ごとの gem として置くのは大きすぎる

## 決めること

Lake の GitHub Release の仕組みを使う。Lake 本体（v4.36.0 の `Lake/Build/Package.lean`）の動き:

- 依存のパッケージに `preferReleaseBuild = true` があり、その依存の `.lake/build` がまだなければ、ビルドの前に
  `<releaseRepo>/releases/download/<タグ>/<名前>-<System.Platform.target>.tar.gz` を curl で落として `.lake/build` に展開する
- タグは依存の checkout で `git describe --tags --exact-match HEAD`。Lake は依存を `git fetch --tags` で取るので、gem の `REVISION`
  （タグ `v<版>` のコミット）ならタグが見つかる
- 落とせなければ警告（`building from source; failed to fetch GitHub release`）を出してソースからビルドする。止まらない
- 展開したものが使えるかは、ふつうのビルドと同じくトレース（中身のハッシュ）で決まる。合わないモジュールだけビルドし直す

そこで次の3つを入れる。

1. `lean/lakefile.toml` に `preferReleaseBuild = true` と `releaseRepo = "https://github.com/kokuyouwind/spinelean"`
   （spinelean 自身を開発するとき（根のパッケージ）は効かない）
2. `.github/workflows/release-build.yml`: タグ `v*` の push で、Linux（ubuntu-24.04、x86_64）と macOS（macos-15、arm64）で
   `lake build SpinelSem spinel-sem` を流し、`lake upload <タグ>` で Release に置く。キャッシュは使わない（タグのものだけを入れるため）
3. README の「最初の Lean のビルドは遅い」を、成果物のある OS では数分になる、に直す

ユーザーが 2026-12-18 に承認した（成果物は SpinelSem と spinel-sem だけ）。

### 成果物に入れる範囲

| 範囲 | gzip の大きさ（測った値） | 依存側 |
| --- | --- | --- |
| 既定のターゲット全部（SpinelSemRuby・SpinelSemSpecs を含む） | 約 820 MB（古い spinel-sem-lite 約 45 MB を含む） | 何もビルドしない |
| **SpinelSem と spinel-sem**（推奨） | 約 405 MB | `SpinelSem.Specs.*` を import したときだけ、そのファイルをビルドする |

Specs は Ruby のファイルごとの例の定理で、外のプロジェクトが使うのはその一部（spinelean-examples は `Specs.InsertionSort` だけ）。
ダウンロードを半分にするほうを推す。GitHub Release は1ファイル 2 GiB 未満、合計と転送量に上限はない
（https://docs.github.com/en/repositories/releasing-projects-on-github/about-releases）。

## 手元での試し（2026-12-17）

GitHub を使わずに、同じ URL の形を手元の HTTP サーバーで出して確かめた。

- spinelean の bare リポジトリにテスト用のコミット（上の 1 を入れたもの）とタグ `v-test` を置き、
  `http://127.0.0.1:8765/spinelean/releases/download/v-test/spinelean-x86_64-unknown-linux-gnu.tar.gz` に main 622fbac の
  `lake pack` の成果物を置いた。`releaseRepo` はそのサーバーに向けた
- `spinelean init` と同じ形の lakefile（git の依存・rev 固定・subDir = "lean"）で、`SpinelSem.SpecSupport` と `SpinelSem.RubyMLemmas` を
  import するファイルを置き、`lake update` → `lake build -v`
- 結果: Lake が `optRelease` で成果物を落として展開し、`lake build` は 53 秒（大半はダウンロードと展開）。SpinelSem のモジュールを
  コンパイルし直したものは0件。続けて `lake build @spinelean/spinel-sem` も 0.3 秒で済んだ（ビルドし直さない）
- 成果物はタグのコミットと別のコミット（lakefile だけ違う）で作ったが使えた。トレースはソースの中身で決まり、コミットには依らない

## 信頼の境界が変わる

成果物を落とすと、利用者の手元では spinelean の意味論と補題を Lean のカーネルでもう一度確かめない（`.olean` の中の定理をそのまま使う）。
信頼するものに「タグの push で GitHub Actions が公開リポジトリのソースからビルドした成果物」が加わる。自分の定理（Proofs/）は
これまでどおり手元でカーネルが確かめる。手元で全部確かめたいときは `lake build --no-cache`（または `.lake/packages/spinelean/lean/.lake` を
消して `--no-cache`）でソースからビルドする。docs/trust-boundary.md の「信頼する基盤」に1行足した。

## 決めていないこと

- Linux の arm64（ubuntu-24.04-arm）と Intel の macOS も置くか。最初は2つにして、要望があれば足す
- v0.1.0 は lakefile に 1 がないので、成果物を置いても使われない。最初に効くのは次の版から
- gem の push と CI の完了の順番。CI が終わる前に入れた人は、ソースからのビルドに戻るだけ
