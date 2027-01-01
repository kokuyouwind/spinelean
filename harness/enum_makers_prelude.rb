# frozen_string_literal: true

# 書き換えが置く、Enumerator の仲間を作る呼び出し（harness/ast.rb の ENUM_MAKERS）の、CRuby での定義。書き換えた文面を CRuby で動かす検査
# （source_rewrite_check.rb・rewrite_output.rb）が読み込む。docs/decisions/2026-12-29-blockless-enumerable.md
module Kernel
  private

  def __sr_new_chain(es) = Enumerator::Chain.new(*es)
  def __sr_new_product(es) = Enumerator::Product.new(*es)
  # 渡し終えた後の Yielder のメソッドは、意味論と同じように対象外で止める
  def __sr_yielder
    made = Enumerator::Yielder.new { |*xs| xs }
    %i[<< yield to_proc].each { |m| made.define_singleton_method(m) { |*| __sr_out_of_model("Yielder##{m}") } }
    made
  end
  def __sr_to_enum(r, m, *as) = r.to_enum(m, *as)
  # Struct の each・each_pair の代わり（harness/library_sources/core_struct.rb）。`n` はメンバーの数。メンバーの名前が `to_enum` のこともある
  def __sr_to_enum_core(r, m, n = nil) = Kernel.instance_method(:to_enum).bind_call(r, m) { n || r.size }
  # `size` を計算するブロックは文面に残らないので、`size` は意味論と同じように対象外で止める
  def __sr_to_enum_sized(r, m, *as) = r.to_enum(m, *as) { __sr_out_of_model("size") }
  # 表示だけを、書き換える前の受け手・名前・引数のものにした Enumerator
  def __sr_enum_shown(e, call)
    r, m, *as = call
    shown = -> { "#<Enumerator: #{r.inspect}:#{m}#{"(#{as.map(&:inspect).join(", ")})" unless as.empty?}>" }
    e.define_singleton_method(:inspect) { shown.call }
    e
  end
  def __sr_root_inspect(x) = Kernel.instance_method(:inspect).bind_call(x)
  def __sr_root_to_s(x) = Kernel.instance_method(:to_s).bind_call(x)
end

# 書き換えが文面で起こす NameError・NoMethodError（harness/rewrite_output.rb の named_raises）。意味論は `name` を文面から読むので、
# CRuby でも同じ名前を持たせる（docs/decisions/2026-12-30-exception-range-rest.md）
module NoMethodError__sr_text
  def self.exception(text) = NoMethodError.new(text, text[/'(.+?)' (?:for|called for) /, 1]&.to_sym)
end

module NameError__sr_text
  def self.exception(text)
    name = text[/\Auninitialized constant (?:.*::)?(\w+)\z/, 1] || text[/\Auninitialized class variable (@@\w+)/, 1] ||
           text[/\Aundefined (?:local variable or )?method '(.+?)' for /, 1]
    name ? NameError.new(text, name.to_sym) : NameError.new(text)
  end
end
