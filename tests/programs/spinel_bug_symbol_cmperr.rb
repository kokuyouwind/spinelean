# spinel-bug: reports/2026-12-08-symbol-cmperr-says-string.md
# Symbol と Symbol でない値の比較（Comparable#<）の ArgumentError のメッセージ。
# CRuby は「comparison of Symbol with 1 failed」。Spinel は「comparison of String with 1 failed」（例外のクラスは同じ）。
begin
  :a < 1
rescue ArgumentError => e
  puts e.message
end
