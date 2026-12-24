# 差し替えた標準出力への `p` と、出力先にならない値の代入（docs/decisions/2026-12-24-standard-streams.md）
# spinel-bug: reports/2026-12-24-reassigned-stdout-calls.md
# Spinel は、`p` の値と改行を1つの文字列にまとめて write へ渡し、`$stdout = 3` を例外にしない
class Sizes
  def initialize = @log = []
  def log = @log
  def write(*xs)
    @log << xs.size
    xs.size
  end
end

sizes = Sizes.new
$stdout = sizes
p :z
$stdout = STDOUT
p sizes.log
begin
  $stdout = 3
rescue TypeError => e
  puts e.message
end
