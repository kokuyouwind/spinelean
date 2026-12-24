# 最初の文がトップレベルの self を使うプログラム（docs/decisions/2026-12-24-record-class-methods.md）
p self
def top = self
puts "#{top}", top.equal?(self)
