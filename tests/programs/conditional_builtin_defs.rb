# 条件の中の、組み込みのクラスと Module のメソッドの定義（docs/decisions/2026-12-30-hook-and-body-stops.md）。
# 形は Spinel の test/（コミット 3e1072e301、MIT） の cond_def_builtin_reopen_ivar.rb・class_reopen_entry_receiving_class.rb から
class Array
  def mark(v) = (@mark = v) if ARGV.size < 100
  def marked = @mark
end
a = [1]
a.mark(:q)
p a.marked, [2].marked

class Target; end
def early(k) = k.shown(:z) { 0 }
begin
  early(Target)
rescue NoMethodError => e
  puts e.class
end
unless ENV["SPINELEAN_UNSET"]
  class Module
    def shown(m, &block) = (block ? "#{name}.#{m} with block" : "#{name}.#{m}")
  end
end
puts early(Target), Target.shown(:b)

