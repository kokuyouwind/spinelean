# spinel-bug: reports/2026-12-14-index-last-match.md
# `$~` を読むスコープの rindex(re)・rindex(re, pos) と index(re, pos)。CRuby は当たったところ（当たらなければ nil）を `$~` に
# 入れる。Spinel は rindex では `$~` を書かず、pos つきの index が当たらないとき（pos が範囲の外のときも）`$~` を前のままにする
# （docs/decisions/2026-12-14-regexp-inline-options.md）
def last_vowel(s, pos)
  "xyz" =~ /y/
  i = s.rindex(/[aeiou]/i, pos)
  [i, $~ && $~.pre_match]
end

def digit_from(s, pos)
  "xyz" =~ /y/
  i = s.index(/\d/, pos)
  [i, $~ && $~.post_match]
end

p last_vowel("bAnana", 3)
p last_vowel("xyz", 9)
p last_vowel("Abc", -9)
p digit_from("a1b", 2)
p digit_from("a1b2", 9)
p digit_from("a1b2", -9)
