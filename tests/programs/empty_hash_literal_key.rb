# spinel-bug: reports/2026-12-01-empty-hash-literal-string-key.md
# 段階18 のランダム差分テストで見つけた: 空の {} のキーを Integer として使うと、Spinel がコンパイルを断る。
# CRuby と Lean の両モードは 0 と 1 を出す
h = {}
puts h.map { |k, v| k / 2 }.sum
h.each { |k, v| puts k / 2 }
puts 1
