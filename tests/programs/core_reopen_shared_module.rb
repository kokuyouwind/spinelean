# 1つのモジュールをいくつもの組み込みのクラスに include する形（docs/decisions/2026-12-30-core-reopen-more.md）

class Object
  def label(opt = nil) = "object #{inspect} #{opt.inspect}"
end

module Encoded
  def label(opt = nil) = opt ? super(opt) : "encoded"
end

class String; include Encoded; end
class Integer; include Encoded; end
class NilClass; include Encoded; end

["s", 1, nil, 1.5, :q].each { |v| puts v.label, v.label(2) }
