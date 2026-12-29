#!ruby -lan
# 1行目のスイッチ（docs/decisions/2026-12-29-short-forms.md）
# input: {"stdin": "b 2\nc  3 x\n\nlast"}
# input: {"stdin": ""}
total = (total || 0) + $F.size
print $_.size, ":", $F.last.inspect
puts "row #{total}" if $_.start_with?("c")
print
