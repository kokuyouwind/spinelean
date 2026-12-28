# frozen_string_literal: true

# ast.rb の続き。トップレベルの `def` と同じ名前を、受け手を書いて呼んだときの例外の文（信頼する基盤）。
# docs/decisions/2026-12-28-object-methods.md
#
# トップレベルの `def upcase` は Object の private のメソッドなので、`nil.upcase` の NoMethodError は
# `private method 'upcase' called for nil`。評価器は組み込みの値への呼び出しをメソッドの表を見ずに「ない」と決めるので、
# メッセージを読む `rescue` の節のはじめで、捕まえた例外の文を直す（意味論の `%exc_private`）。
module SpinelAst
  PRIVATE_ERRORS = %i[NoMethodError NameError StandardError Exception].freeze

  # メッセージに「undefined method」を持ち込まないとわかる引数
  PLAIN_ARGUMENTS = [Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::StringNode, Prism::IntegerNode, Prism::FloatNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::SymbolNode].freeze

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

    # プログラムが自分で書いた「undefined method 'f' for …」の例外は、直してはいけない。その文がファイルにあって、例外を文面のとおりの
    # メッセージだけで作っているとは言えなければ読まない
    text = /undefined method '(?:#{Regexp.union(names.map { _1.name.to_s })}'|#\{|\z)/n
    if @growth_source.b.match?(/undefined method '/n)
      own = find_nodes(root, Prism::StringNode, Prism::InterpolatedStringNode, Prism::XStringNode) { |n| n.slice.b.match?(text) || (n.is_a?(Prism::StringNode) && n.unescaped.b.match?(text)) }
      made = find_nodes(root, Prism::CallNode) { |n| %i[raise fail new exception].include?(n.name) && n.arguments && !n.arguments.arguments.all? { |a| PLAIN_ARGUMENTS.any? { _1 === a } && !a.slice.b.match?(text) } }.first
      raise Unsupported, "an exception made with the message of a missing method (#{loc(made)})" if own.any? && made
    end
    # 節のあるメソッドが、その def より先に動きうるなら、文を直してよいかわからないので読まない
    late = names.find { |d| rescues_before?(root, @top_stmts.index(d)) }
    raise Unsupported, "a missing method with the name of a later method (#{loc(late)})" if late
    names
  end

  # rescue の節のあるメソッドを、トップレベルの at 番目の文より前で呼びうるか。呼ぶ名前だけをたどる。
  # 名前がどこにも出てこないメソッド（`to_s`・`each` など、Ruby が呼ぶもの）は、呼ばれうるとみなす
  def rescues_before?(root, at)
    early = @top_stmts.take(at).select { |s| runs_code?(s) }
    return false if early.empty?

    @called_in ||= {}.compare_by_identity
    called = ->(n) { @called_in[n] ||= find_nodes(n, Prism::CallNode, Prism::SymbolNode) { _1.is_a?(Prism::CallNode) || _1.is_a?(Prism::SymbolNode) }.to_set { |c| c.is_a?(Prism::CallNode) ? (c.name == :new ? :initialize : c.name) : c.unescaped.to_sym } }
    reach = @all_defs.select { |d| find_nodes(d, Prism::RescueNode) { _1.is_a?(Prism::RescueNode) }.any? }.to_set(&:name)
    nil while @all_defs.any? { |d| called.(d).intersect?(reach) && reach.add?(d.name) }
    reach.any? { |m| !called.(root).include?(m) } || early.any? { |s| called.(s).intersect?(reach) }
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
