# このファイルのクラスと組み込みのクラスの両方に include するモジュール（docs/decisions/2026-12-27-core-reopen-forms.md）
module Tagged
  def tagged = [:tag, self.class.to_s]
  def twice_tagged = [tagged, tagged]
end

class Note
  include Tagged
end

class String
  include Tagged
end

class Integer
  include Tagged
end

p "s".tagged, Note.new.tagged, 3.twice_tagged
p [Note.new, "a", 1, nil].map { |x| x.tagged rescue :none }
