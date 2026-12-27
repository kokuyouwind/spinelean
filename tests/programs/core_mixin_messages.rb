# 組み込みのクラスに入れたモジュールの中の、ない名前の文面（docs/decisions/2026-12-28-core-calls-review.md）
module Extra
  def other = zork
end
class NilClass; include Extra; end
class Row; include Extra; end

[-> { nil.other }, -> { Row.new.other }].each do |f|
  f.call
rescue NameError => e
  puts e.message
end
