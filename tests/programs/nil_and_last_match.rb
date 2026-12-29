# `nil =~ x` は `$~` を変えない（docs/decisions/2026-12-29-short-forms.md）
def look(v)
  "xyz" =~ /(y)/
  [v =~ /(b)/, $1]
end
p look("abc"), look(nil), look("q"), look(:cb)
s = [nil][0]
"abc" =~ /(a)/
p s =~ /(b)/, $1, s !~ /(b)/, $1
