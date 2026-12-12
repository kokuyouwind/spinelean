# spinel-bug: reports/2026-12-12-array-block-arg-checks.md
# ブロックつきの Array#min・max・permutation・rindex の引数とブロックの値の扱いが CRuby と違う
p [4, 5].max(nil) { |x, y| x <=> y }
p [4, 5].min(nil) { |x, y| x <=> y }
p [1, 2, 3].rindex(2) { |x| true }
begin
  p [1, 2, 3].max { |a, b| "x" }
rescue ArgumentError => e
  puts e.message
end
[1, 2].permutation(nil) { |c| p c }
