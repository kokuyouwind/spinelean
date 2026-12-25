# frozen_string_literal: true

# 環境変数を1つも渡さないプログラムを CRuby で動かすときに、`-r` で読み込む（runners.rb の run_cruby）。
# ロケールは UTF-8 で起動し、それを決めた環境変数だけを、プログラムが動く前に消す
# （docs/decisions/2026-12-23-locale-fixed.md）
ENV.delete("LC_ALL")
