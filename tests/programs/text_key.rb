# 見た目や書き方の違う文字列を、正規化した見出しで比べる（docs/decisions/2026-12-22-unicode-normalize.md）
# 仕様は lean/SpinelSem/Specs/TextKey.lean

# s の見出し: 合成文字は分解し、全角の英字・半角のカナ・合字などはふつうの文字にそろえる
def text_key(s)
  s.unicode_normalize(:nfkd)
end

# 見出しが同じか
def same_text?(a, b)
  text_key(a) == text_key(b)
end

p same_text?("caf\u00e9", "cafe\u0301")
p same_text?("\uff32\uff55\uff42\uff59", "Ruby")
p same_text?("\uff76\uff9e", "\u30ac")
p same_text?("caf\u00e9", "cafe")
puts text_key("\ufb01le")
