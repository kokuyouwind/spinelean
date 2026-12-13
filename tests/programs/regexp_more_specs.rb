# 名前つきの組と limit つきの split で書いたメソッドと、その仕様（docs/decisions/2026-12-13-regexp-more.md）

# `メジャー.マイナー` の版を 100 倍した数に（ないときは nil）
def version_of(line)
  if /(?<major>\d+)\.(?<minor>\d+)/ =~ line
    major.to_i * 100 + minor.to_i
  end
end

# 最初の区切りの前と後ろ
def head_tail(s)
  s.split(/[-_]/, 2)
end

p version_of("ruby 4.0")
p version_of("none")
p head_tail("a-b_c")
