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
    if FRAMES.include?(node.class)
      if inside && (node.is_a?(Prism::BlockNode) || node.is_a?(Prism::LambdaNode))
        name = found.names[node] = "%here#{found.names.size}"
        found.within[frame] += [name]
      end
      frame = node
      inside = again?(node, Prism::RedoNode)
    elsif LOOPS.include?(node.class) || (node.is_a?(Prism::BeginNode) && again?(node, Prism::RetryNode))
      inside = true
    end
    node.compact_child_nodes.each { |c| walk(c, frame, inside, found) }
  end

  # 中の、別の呼び出しになる所（ブロック・def など）を除いた所に `kind` があるか
  def again?(node, kind)
    node.compact_child_nodes.any? { |c| c.is_a?(kind) || (!FRAMES.include?(c.class) && again?(c, kind)) }
  end
end
