# frozen_string_literal: true

require "prism"

module SourceRewrite
  # クラスを値にして呼ぶ `k.new(a: 1)` の k が、トップレベルで作った Struct・Data のクラスのとき（docs/decisions/2026-12-29-mark-stops.md）。
  #
  #   S = Struct.new(:a, :b); [S, 0][0].new(b: 2)   →   k == S ? (…知らない名前なら例外…; S.new(h[:a], h[:b])) : …
  #
  # Struct は、キーワードだけならメンバーの値、ほかの引数もあれば最後の引数の Hash として受け取る。Data は、足りない名前、知らない名前の順に断る。
  module RecordKeywords
    module_function

    # 受け手 recv・位置の引数 front・キーワードの Hash の変数 h で呼ぶ式の、クラスごとの枝。front の数は決まっていること
    # 呼び出し call より後ろで作るクラスは、まだないかもしれない
    def arms(root, nodes, recv, front, h, call)
      records(root, nodes).map { |name, (base, members)| "#{"defined?(#{name}) && " if made_at(root, name) > call.location.start_offset}#{recv} == #{name} ? #{base == :Data ? data(name, members, front, h) : struct(name, members, front, h)} : " }.join
    end

    def made_at(root, name) = root.statements.body.find { _1.is_a?(Prism::ConstantWriteNode) && _1.name == name }.location.start_offset

    # トップレベルで1度だけ、メンバーの名前を並べて作り、開き直さないクラス。名前から [:Struct か :Data, メンバー]
    def records(root, nodes)
      return {} if nodes.any? { |n| n.is_a?(Prism::SymbolNode) && n.unescaped == "keyword_init" }

      root.statements.body.grep(Prism::ConstantWriteNode).filter_map { |w|
        v = w.value
        next unless v.is_a?(Prism::CallNode) && v.receiver.is_a?(Prism::ConstantReadNode) && { Struct: :new, Data: :define }[v.receiver.name] == v.name && v.block.nil?

        as = v.arguments&.arguments || []
        next unless as.any? && as.all?(Prism::SymbolNode) && nodes.one? { |n| (n.is_a?(Prism::ConstantWriteNode) || n.is_a?(Prism::ClassNode)) && n.name == w.name }

        [w.name, [v.receiver.name, as.map { |a| a.unescaped.to_sym }]]
      }.to_h
    end

    def struct(name, members, front, h)
      return "#{name}.new(#{[*front, h].join(", ")})" if front.any?

      extra = "(#{h}.keys - #{members.inspect})"
      "(#{plain_keys(h)}; raise(ArgumentError, \"unknown keywords: \#{#{extra}.map { |k| k.to_s }.join(\", \")}\") if #{extra}.any?; #{name}.new(#{members.map { |m| "#{h}[#{m.inspect}]" }.join(", ")}))"
    end

    def data(name, members, front, h)
      return "raise(ArgumentError, \"wrong number of arguments (given #{front.size + 1}, expected 0)\")" if front.any?

      list = ->(xs, kind) { "raise(ArgumentError, \"#{kind} keyword\#{\"s\" if #{xs}.size > 1}: \#{#{xs}.map { |k| k.inspect }.join(\", \")}\")" }
      missing = "(#{members.inspect} - #{h}.keys)"
      extra = "(#{h}.keys - #{members.inspect})"
      "(#{plain_keys(h)}; #{list[missing, "missing"]} if #{missing}.any?; #{list[extra, "unknown"]} if #{extra}.any?; #{name}.new(#{members.map { |m| "#{h}[#{m.inspect}]" }.join(", ")}))"
    end

    def plain_keys(h) = "#{PREFIX}out_of_model(\"a member name that is not a Symbol\") unless #{h}.keys.all? { |k| k.is_a?(Symbol) }"
  end
end
