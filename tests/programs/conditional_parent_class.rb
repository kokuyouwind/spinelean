# 条件の中のクラスを、同じ名前のクラスを後で作るモジュールの中で継承する（docs/decisions/2026-12-30-hook-and-body-stops.md）。
# 形は Spinel の test/（コミット 3e1072e301、MIT） の cond_top_class_super_in_module_ahead.rb から
if ARGV.empty?
  class B; end
end
module Outer
  class H < B; end
end
module Outer
  class B; end
end
p Outer::H.superclass, Outer::B.superclass

