# 読んだ数を、組み込みのクラスに足した上限に収める（docs/decisions/2026-12-27-core-reopen-forms.md）
class Integer
  CEILING = 100

  def self.capped(n) = n > CEILING ? CEILING : n
end

def volume(n) = Integer.capped(n)
puts volume(250)
puts volume(7)
