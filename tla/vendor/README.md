# TLA+ ツールの固定版

TLC と CommunityModules はこのディレクトリの jar に固定する。環境を用意するときは、ここから好きな場所（例: `/opt/tla/`）にコピーし、
`SHA256SUMS` で検証してから、`TLA2TOOLS` に `tla2tools.jar` のパスを入れる。

| ファイル | 出所 | 版 |
| --- | --- | --- |
| `tla2tools.jar` | https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar | nightly、ビルド 2026-11-28T00:44:11Z（`TLC ... Version 2026.11.28.004411`） |
| `CommunityModules-deps.jar` | https://github.com/tlaplus/CommunityModules/releases/download/202611191749/CommunityModules-deps.jar | リリース `202611191749` |

ライセンス: どちらも MIT（tlaplus/tlaplus、tlaplus/CommunityModules）。`tla2tools.jar` は EPL-2.0・Apache-2.0 などのライブラリを同梱していて、その許諾文は jar の中にある（リポジトリ直下の `THIRD_PARTY_NOTICES.md`）。

## なぜ jar をリポジトリに置くのか

- `tlaplus/tlaplus` の `v1.8.0` タグは毎晩上書きされる nightly で、URL では版を固定できない
- 公式の固定リリース v1.7.4 の jar には `tlc2.value.impl.KSubsetValue` が無く、
  CommunityModules（2023-11〜2026-11 のどのリリースでも）が `NoClassDefFoundError` で動かない
- CommunityModules の Json / IOUtils はトレース検証で使う予定なので、nightly TLC との組み合わせを固定する

判断の経緯: 2026-11-28〜29 の環境確認。

## 動作確認

```sh
cd tla/vendor/smoke
java -cp ../tla2tools.jar:../CommunityModules-deps.jar tlc2.TLC -deadlock -workers 1 -metadir /tmp/tlc-smoke Smoke
# => Model checking completed. No error has been found.
```

## 更新するとき

jar を差し替えたら `sha256sum tla2tools.jar CommunityModules-deps.jar > SHA256SUMS` を更新し、
上の動作確認を通してから、この表を書き換える。
