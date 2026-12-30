# frozen_string_literal: true

require "prism"

module SourceRewrite
  # 組み込みの値と、本体のない Struct のオブジェクトのインスタンス変数（docs/decisions/2026-12-29-mark-stops.md）。
  #
  #   h.instance_variable_set(:@tag, 1); x = h.dup
  #   →  __sr_held_instance_variable_set(h, "@tag", 1); x = (__sr_1 = h; __sr_ivar_row_copy(__sr_1, __sr_1.dup))
  #
  # 意味論の String・Array・Hash・Struct はインスタンス変数を持たない。値ごとの変数を表に持ち、`equal?` で引く。表を読み書きするのは
  # ReflectionPass と IvarListPass が足す関数で、この段は表と、変数も写す `dup`・`clone`・`merge`・`compact` を用意する。
  class ValueIvarPass < Pass
    include Prelude

    TABLE = "$#{PREFIX}slots".freeze
    # Struct・Data の代わりのクラス（harness/library_sources/core_struct.rb）が持つ `__sr_slot` と、同じ名前にしない
    SLOT = "#{PREFIX}ivar_row".freeze
    KINDS = %w[String Array Hash Struct].freeze
    # 変数も写した、新しい値を返す組み込みのメソッド
    COPIERS = %i[dup clone merge compact].freeze
    # 値の写しやインスタンス変数を、文面に出ない形で見るもの
    UNSEEN = /\b(?:remove_instance_variable|Marshal|__sr_marshal_dump|BasicObject|refine|define_method|instance_eval|instance_exec|class_eval|initialize_copy|initialize_clone|initialize_dup)\b/n

    # この段が表を足した後の文面か
    def self.table?(code) = code.include?("def #{SLOT}(")

    # 表に変数を持つ値か
    def self.kind(o) = "(#{KINDS.map { |k| "#{o}.is_a?(#{k})" }.join(" || ")})"

    private

    def plan
      sets = @nodes.grep(Prism::CallNode).select { |n| n.name == :instance_variable_set && n.receiver && !fixed?(n.receiver) && !added?(n) }
      return if sets.empty? || helpers_redefined? || extended_core? || ivars_on_values? || code.match?(UNSEEN) || unseen_copies?

      copies = @nodes.grep(Prism::CallNode).select { |n| COPIERS.include?(n.name) && n.receiver && !fixed?(n.receiver) }
      return if copies.any? { |n| heredocs_in?(n) || (n.block && !n.block.is_a?(Prism::BlockArgumentNode)) }

      copies.each { |n| @edits[n] = -> { copied(n) } }
      prepend_definitions do
        "#{TABLE} = []; def #{SLOT}(o); row = #{TABLE}.find { |x| x[0].equal?(o) }; row.nil? ? nil : row[1]; end; " \
          "def #{SLOT}_put(o, n, x); row = #{SLOT}(o); row.nil? ? #{TABLE}.push([o, {n.to_sym => x}]) : row[n.to_sym] = x; x; end; " \
          "def #{SLOT}_copy(o, c); return c unless #{ValueIvarPass.kind("o")}; return c if o.equal?(c); row = #{SLOT}(o); #{TABLE}.push([c, row.dup]) unless row.nil?; c; end; "
      end
    end

    def fixed?(r) = r.is_a?(Prism::SelfNode) || r.is_a?(Prism::ConstantReadNode) || r.is_a?(Prism::ConstantPathNode)

    # 前の段が、例外に印を付けるために足した代入か
    def added?(n) = (a = n.arguments&.arguments&.first).is_a?(Prism::SymbolNode) && a.unescaped.start_with?("@#{PREFIX}")

    # 写すところが文面からわからないか。`f(**h)` を受けた `**o` も、h の変数を持つ
    def unseen_copies?
      @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |s| COPIERS.include?(s.unescaped.b.to_sym) && !hash_key?(s) } || @nodes.grep(Prism::DefNode).any? { |d| d.name == :equal? } ||
        (@nodes.any?(Prism::KeywordRestParameterNode) && @nodes.any?(Prism::AssocSplatNode))
    end

    def hash_key?(s) = @parent[s].is_a?(Prism::AssocNode) && @parent[s].key.equal?(s)

    def copied(n)
      t = temp
      hash = %i[merge compact].include?(n.name)
      call = "#{t}.#{render(n.message_loc.start_offset, n.location.end_offset, [n.arguments, n.block].compact)}"
      "(#{t} = (#{text(n.receiver)}); #{"#{t}.nil? ? nil : " if n.safe_navigation?}#{hash ? "(#{t}.is_a?(Hash) ? #{SLOT}_copy(#{t}, #{call}) : #{call})" : "#{SLOT}_copy(#{t}, #{call})"})"
    end
  end
end
