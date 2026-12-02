# spinel-bug: reports/2026-12-02-rescue-ivar-reference.md
# `rescue => @ivar` で Spinel はインスタンス変数に例外を代入しない（段階39 で発見）
class C
  def run
    raise "boom"
  rescue => @err
    @err.message
  end
end
puts C.new.run
