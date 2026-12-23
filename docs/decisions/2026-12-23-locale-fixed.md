# 差分テストはいつも UTF-8 のロケールで動かす（2026-12-23）

## 困りごと

`make check` の結果が、流す人の環境変数で変わっていた。`tests/programs/operator_methods.rb` は `["120円"]` を `inspect` で出す。
CRuby は、UTF-8 のロケールなら `["120円"]`、`LANG` が空の環境（既定の外部 encoding が US-ASCII）なら `["120\u5186"]` と出す。意味論と Spinel は前者だけを出すので、
同じコミットの検査が、UTF-8 の環境では通り `LANG` が空の環境では落ちた。

## 決めたこと

`harness/runners.rb` は、CRuby と Spinel のプログラムをいつも `LC_ALL=C.UTF-8` で動かす。いままでは引数を渡すときだけだった
（`2026-12-23-argv-args.md`）。意味論の `inspect` は UTF-8 のロケールの CRuby を写すと決めてある
（`docs/trust-boundary/changes/2026-12-18-utf8-case-inspect.md`）ので、前提は増えない。

`make local-ci` の記録がどの環境でも同じ意味を持つためにも要る（`2026-12-23-local-ci.md`）。
