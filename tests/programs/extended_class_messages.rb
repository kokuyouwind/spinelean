# クラスに extend したモジュールの中の、ない名前の文面（docs/decisions/2026-12-28-core-calls-review.md）
module Lost
  def gone = zork
end
class Own; extend Lost; end

begin
  Own.gone
rescue NameError => e
  puts e.message
end
