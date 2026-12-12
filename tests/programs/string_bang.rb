# 書き換えできる String の ! のメソッド（変わらなければ nil、変われば自分）と slice!。
# docs/decisions/2026-12-12-string-edits.md
s = +"  Hello, World  "
p s.strip!
p s.strip!
p s.swapcase!
p s.tr!("LO", "01")
p s.delete!("z")
p s.squeeze!("1")
p s.sub!(",", ";")
p s.gsub!("W", "W")
p s.slice!(0)
p s.slice!("01")
p s.reverse!
p s.succ!
p s
