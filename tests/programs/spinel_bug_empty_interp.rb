# spinel-bug: reports/2026-11-30-empty-interpolation-crash.md
# 空の式展開 "#{}" で Spinel のコンパイラが異常終了する（CRuby は空文字列）
puts "[#{}]"
