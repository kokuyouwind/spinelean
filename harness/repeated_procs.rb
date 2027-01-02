# frozen_string_literal: true

# 同じ `proc { }` を、同じ環境で2回以上動かしうる所を探す（docs/decisions/2027-01-02-loop-proc-equality.md）。
# CRuby は、同じ場所の `proc { }` を同じ環境で2回動かして作った Proc どうしを、`==` で等しいとする（`rb_proc_eq`）。
# 環境はメソッドやブロックの呼び出しごとに新しいので、2回動かせるのは、同じ呼び出しの中のくり返し（`while`・`until`・`retry`・`redo`）だけ。
# ast.rb と world_reader.rb が、見つけたブロックに、とらえる変数を1つ足す（意味論の procTwin がそのセルで見分ける）。

require "prism"

module RepeatedProcs
  module_function

  # `for` の本体も、CRuby では1回ごとに新しい呼び出し
  FRAMES = [Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode,
            Prism::ForNode].freeze
  LOOPS = [Prism::WhileNode, Prism::UntilNode].freeze

  # names: くり返しの中のブロックと lambda のノード => 場所ごとに違う名前
  # within: ブロックや `for` のノード => すぐ中（別の呼び出しを挟まない所）にある names の名前。呼び出しごとに新しくする変数
  Found = Struct.new(:names, :within)

  def find(root)
    found = Found.new({}.compare_by_identity, Hash.new([].freeze).compare_by_identity)
    walk(root, root, false, found)
    found
  end

  def walk(node, frame, inside, found)
    outer, inner = parts(node)
    if FRAMES.include?(node.class)
      if inside && (node.is_a?(Prism::BlockNode) || node.is_a?(Prism::LambdaNode))
        name = found.names[node] = "%here#{found.names.size}"
        found.within[frame] += [name]
      end
      again = again?(inner, Prism::RedoNode)
      inner.each { |c| walk(c, node, again, found) }
    elsif LOOPS.include?(node.class) || (node.is_a?(Prism::BeginNode) && again?(outer, Prism::RetryNode))
      inside = true
    end
    outer.each { |c| walk(c, frame, inside, found) }
  end

  # 子を、いまの呼び出しの中で動く所（`for` の `in` の右・`class` の親クラスの式・`def` の受け手も）と、新しい呼び出しの中で動く所に分ける
  def parts(node)
    return [node.compact_child_nodes, []] unless FRAMES.include?(node.class)

    fresh = node.is_a?(Prism::ForNode) ? [node.index, node.statements] : [(node.parameters if node.respond_to?(:parameters)), node.body]
    node.compact_child_nodes.partition { |c| fresh.none? { c.equal?(_1) } }
  end

  # 別の呼び出しになる所を除いて、`kind` があるか
  def again?(nodes, kind) = nodes.any? { |c| c.is_a?(kind) || again?(parts(c).first, kind) }
end
