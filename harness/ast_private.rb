# frozen_string_literal: true

# ast.rb の続き。トップレベルの `def` と同じ名前を、受け手を書いて呼んだときの例外の文（信頼する基盤）。
# docs/decisions/2026-12-28-object-methods.md
#
# トップレベルの `def upcase` は Object の private のメソッドなので、`nil.upcase` の NoMethodError は
# `private method 'upcase' called for nil`。評価器は組み込みの値への呼び出しをメソッドの表を見ずに「ない」と決めるので、
# メッセージを読む `rescue` の節のはじめで、捕まえた例外の文を直す（意味論の `%exc_private`）。
module SpinelAst
  PRIVATE_ERRORS = %i[NoMethodError NameError StandardError Exception].freeze

  module_function

  # 例外の文を直す名前。メッセージを読まなければ空
  def private_call_names(root)
    asked = Set.new
    named = @growth_source.b.match?(/\b(?:public_send|__send__|send|public_method|method|to_proc|inject|reduce)\b|&/n)
    find_nodes(root, Prism::CallNode, Prism::SymbolNode, Prism::StringNode) do |n|
      asked << (n.is_a?(Prism::CallNode) ? n.name.to_s : n.unescaped) if n.is_a?(Prism::CallNode) ? n.receiver : named
      false
    end
    names = @top_stmts.grep(Prism::DefNode).reject(&:receiver).select { asked.include?(_1.name.to_s) }
    return [] if names.empty? || !exc_message_read?(root, PRIVATE_ERRORS, own_inspect: true, masked: false)

    # `raise NoMethodError, "undefined method 'f' for …"` と書いた文は直さない。書き換えが足した、名前を式展開する形は、ないメソッドの呼び出しの例外
    text = /undefined method '(?:#{Regexp.union(names.map { _1.name.to_s })}'#{'|#\\{' if @growth_source.b.include?("undefined method '\#{")})/n
    made = find_nodes(root, Prism::CallNode) { |n| %i[raise new exception].include?(n.name) && n.arguments&.slice&.b&.match?(text) }.first
    raise Unsupported, "an exception made with the message of a missing method (#{loc(made)})" if made
    names
  end

  # 節 arm が捕まえた例外の文を直してから h を評価する
  def exc_private(arm, stmts, h)
    v = arm[:var]
    return h if v.nil? || @private_calls.empty? || (!arm[:classes].empty? && (arm[:classes] & PRIVATE_ERRORS.map(&:to_s)).empty?)

    at = stmts&.location&.start_offset || 0
    # 節より後に書いた def は、節がメソッドの中になければ、まだない
    inside = @all_defs.any? { |d| d.location.start_offset < at && at < d.location.end_offset }
    names = @private_calls.select { inside || _1.location.start_offset < at }.map { { t: "str", v: _1.name.to_s } }
    return h if names.empty?

    fixed = { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: "%exc_private" }, v.slice(:t, :name), *names] }
    exc_seq(exc_assign(v, fixed), h)
  end
end
