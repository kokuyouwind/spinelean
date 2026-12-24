# クラスの関数の中の `define_method`（docs/decisions/2026-12-24-define-method.md）
module Fields
  def field(name, kind, default: nil)
    (@fields ||= []) << name
    define_method(name) { [name, kind, default] }
  end

  def pair(a, b)
    field a, "first"
    field b, "second", default: 0
  end

  def fields = @fields
end

class Page
  extend Fields
  field :title, "text", default: "none"
  pair :left, :right
end

a = Page.new
p a.title, a.left, a.right, Page.fields
