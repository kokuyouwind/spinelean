# ASCII でない文字列の書記素（docs/decisions/2026-12-22-unicode-normalize.md）
def show(s)
  p s.grapheme_clusters.map { |g| g.codepoints.size }
end

show("e\u0301a\r\n\u1100\u1161\u11a8b")           # 結合文字、改行、ハングルの字母
show("\u{1F468}\u200D\u{1F469}\u200D\u{1F467}!")  # 家族の絵文字（ZWJ でつないだもの）
show("\u{1F44D}\u{1F3FD}\u{1F44D}")               # 肌の色
show("\u{1F1EF}\u{1F1F5}\u{1F1FA}\u{1F1F8}\u{1F1EF}") # 国旗は2文字ずつ
show("\u0600a\u0915\u093F\u0915\u094D\u0937")     # 前につく文字、母音記号、連結子
"e\u0301\u3042\uac01\u11a8".each_grapheme_cluster { |g| puts g }
s = +"\u{1F1EF}\u{1F1F5}e\u0301"
s.each_grapheme_cluster { |g| p g.codepoints }
p s.grapheme_clusters.join == s
p "\u65e5\u672c".grapheme_clusters.length
