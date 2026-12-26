# frozen_string_literal: true

require "prism"
require_relative "source_rewrite_libraries"

module SourceRewrite
  # library_sources/ の1つのファイルの定義を、使う分だけ取り出す
  class Pieces
    # names: このファイルが呼びうる名前（残りのメソッドは入れない）
    def initialize(file)
      @top = Prism.parse(File.read(File.join(__dir__, "library_sources", file), encoding: "UTF-8")).value.statements.body
    end

    def functions = @functions ||= @top.grep(Prism::DefNode).to_h { |d| [d.name, d] }

    def class_defs = @class_defs ||= @top.grep(Prism::ClassNode).first.body.body.to_h { |d| [d.name, d] }

    def self.line(d) = "#{LibraryPass.one_line(d.slice)}; "

    # names の定義と、そこから呼ぶ defs の定義の名前
    def self.closure(defs, names)
      keep = names & defs.keys
      keep.each { |m| keep.concat((calls(defs[m]) & defs.keys) - keep) }
      defs.keys & keep
    end

    def self.calls(d)
      out = []
      stack = [d]
      while (n = stack.pop)
        out << n.name if n.is_a?(Prism::CallNode)
        stack.concat(n.compact_child_nodes)
      end
      out.uniq
    end
  end

  # このファイルが定義していて、組み込みのものとは限らないメソッドの名前
  module DefinedNames
    private

    def defined_names = @defined_names ||= @nodes.grep(Prism::DefNode).map(&:name) + @nodes.grep(Prism::AliasMethodNode).map { |a| a.new_name.is_a?(Prism::SymbolNode) ? a.new_name.unescaped.to_sym : raise(GiveUp) } + symbols_defined

    # `attr_reader :undump` や `Struct.new(:chain)` のように、Symbol の名前で定義しうるもの
    def symbols_defined
      @nodes.grep(Prism::CallNode).select { |n| %i[attr attr_reader attr_accessor define_method alias_method def_delegator def_delegators new define].include?(n.name) }
            .flat_map { |n| (n.arguments&.arguments || []).select { |a| a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) }.map(&:unescaped).select(&:valid_encoding?).map(&:to_sym) }
    end
  end

  # `xs.map(&:name)` を `xs.map { |x| x.name }` にする
  module SymbolBlocks
    # 値を1つだけ渡すメソッド
    ONE = %i[map collect flat_map select filter reject filter_map sort_by min_by max_by group_by partition any? all? none? find detect sum count
             uniq find_index take_while drop_while tally_by chunk each].freeze
    # 引数を2つ以上渡しうる Enumerator を作るもの。`&:name` は2つ目を引数にして呼ぶので、`{ |x| x.name }` と違う
    SEVERAL = %i[each_with_index with_index each_with_object with_object each_pair].freeze

    private

    # 直せる `&:name` なら、その名前
    def symbol_block(n)
      e = n.block.expression if n.block.is_a?(Prism::BlockArgumentNode)
      return unless e.is_a?(Prism::SymbolNode) && ONE.include?(n.name) && (n.arguments.nil? || n.arguments.arguments.empty?)
      return if code.match?(/\.yield\b/n) || (n.receiver && descendants(n.receiver).any? { |c| c.is_a?(Prism::CallNode) && c.block.nil? && SEVERAL.include?(c.name) })

      e.unescaped if e.unescaped.match?(/\A[a-z_]\w*[?!]?\z/)
    end

    def plain_block(n)
      x = temp
      b = n.block
      m = symbol_block(n)
      block = "{ |#{x}| #{m == "itself" ? x : "#{x}.#{m}"} }"
      # `f(&:name)` の括弧は、ブロックの前で閉じる
      return @edits[b] = -> { block } unless n.closing_loc

      @edits[n] = -> { "#{render(n.location.start_offset, n.opening_loc.start_offset, [n.receiver].compact)} #{block}" }
    end
  end

  # 変数に入れたり、メソッドに渡したりする Enumerator::Lazy を、段の並びを Proc で持つオブジェクトにする
  # （docs/decisions/2026-12-25-small-forms.md）。その場で回すもの（`xs.lazy.map { … }.first(2)`）は harness/ast.rb がそのまま読む。
  class LazyPass < Pass
    include Prelude
    include DefinedNames
    include SymbolBlocks

    # 書き換えた文面にある印（harness/ast.rb の handed_text）
    MARK = "def #{PREFIX}lazy("

    # Lazy そのもののクラスや、中身を見せるもの
    SHOWN = /\bLazy\b|\b(?:respond_to\?|instance_of\?|is_a\?\s*\(?\s*Enumer|kind_of\?\s*\(?\s*Enumer|Marshal|BasicObject|method_missing)|(?:Enumerator|Enumerable)\s*===|when\s+Enumer/n
    # 代わりのクラスにない、Lazy のメソッド
    MISSING = (Enumerator::Lazy.instance_methods - Object.instance_methods).grep(/\A\w+[?!]?\z/).freeze

    # 代わりのクラスの、大きさを覚える部分
    SIZES = /\.sized(?<args>\((?:[^()]|\g<args>)*\))|; @size = nil/

    def self.pieces = @pieces ||= Pieces.new("lazy.rb")

    private

    def plan
      calls = @nodes.select { |n| n.is_a?(Prism::CallNode) && n.name == :lazy && n.receiver && n.arguments.nil? && n.block.nil? }
      return if calls.empty?
      return if helpers_redefined? || code.match?(SHOWN) || defined_names.intersect?(%i[lazy call])

      calls.reject! { |n| n.safe_navigation? || heredocs_in?(n) }
      # その場で回すものは、受け手が Lazy の値（`e.each_cons(2).lazy` の e など）でなければ、そのまま読む
      left = calls.select { |n| forced?(n) && !lazy_value?(n.receiver) }
      calls -= left
      return if calls.empty? || @nodes.any? { |n| n.is_a?(Prism::CallNode) && n.name == :class && n.receiver && !n.receiver.is_a?(Prism::SelfNode) && !rescue_variable?(n.receiver) }

      calls.each { |n| @edits[n] = -> { "#{PREFIX}lazy(#{text(n.receiver)})" } }
      # `x.chunk_while { … }.to_a` を、ast.rb は組み込みのクラスの値だけの形に読むので、名前を変える
      grouped = @nodes.select { |n| grouped?(n) && lazy_value?(n.receiver) }
      grouped.each { |n| @edits[n] = -> { "#{text(n.receiver)}.force" } }
      mentioned << :force if grouped.any?
      # 代わりのクラスのメソッドは自作のメソッドなので、`&:name` を受け取れない
      @nodes.each { |n| plain_block(n) if n.is_a?(Prism::CallNode) && n.receiver && !n.safe_navigation? && !heredocs_in?(n) && symbol_block(n) }
      prepend_definitions { definitions(left.empty? ? [] : [:lazy]) }
    end

    def grouped?(n)
      n.is_a?(Prism::CallNode) && n.name == :to_a && n.arguments.nil? && n.block.nil? && n.receiver.is_a?(Prism::CallNode) && SpinelAst::SLICE_WHEN.include?(n.receiver.name.to_s) && !heredocs_in?(n)
    end

    # 受け手の並びのいちばん元が、`lazy` を呼んだものか、それを入れた変数か
    def lazy_value?(e)
      while e.is_a?(Prism::CallNode) && e.receiver
        return true if e.name == :lazy

        e = e.receiver
      end
      return false unless e.is_a?(Prism::LocalVariableReadNode)

      ws = @nodes.select { |w| w.is_a?(Prism::LocalVariableWriteNode) && w.name == e.name }
      ws.any? && ws.all? { |w| descendants(w.value).any? { |c| c.is_a?(Prism::CallNode) && c.name == :lazy } }
    end

    # 作ったその場で回すか
    def forced?(n)
      require_relative "ast" unless defined?(SpinelAst)
      up = @parent[n]
      up = @parent[up] while up.is_a?(Prism::ParenthesesNode) || up.is_a?(Prism::StatementsNode)
      return false unless up.is_a?(Prism::CallNode) && inside_receiver?(up, n)
      return SpinelAst::LAZY_FORCE.include?(up.name.to_s) && !SpinelAst.lazy_take_lost?(up) unless stage?(up)

      forced?(up)
    end

    def stage?(c)
      name = c.name.to_s
      return false if c.safe_navigation? || (c.block && !c.block.is_a?(Prism::BlockNode) && !c.block.expression.is_a?(Prism::SymbolNode))
      return !c.block.nil? && c.arguments.nil? if SpinelAst::LAZY_BLOCK_OPS.key?(name)

      c.name == :each_with_index ? c.block.nil? : [*SpinelAst::LAZY_ARG_OPS, *SpinelAst::LAZY_PLAIN_OPS, *SpinelAst::LAZY_OPT_BLOCK_OPS.keys].include?(name)
    end

    def inside_receiver?(c, n) = c.receiver && c.receiver.location.start_offset <= n.location.start_offset && c.receiver.location.end_offset >= n.location.end_offset

    def mentioned = @mentioned ||= @nodes.filter_map { |n| n.name if n.is_a?(Prism::CallNode) && n.receiver }.concat(@nodes.grep(Prism::SymbolNode).filter_map { |n| n.unescaped.to_sym if n.unescaped.valid_encoding? && !n.unescaped.empty? }).uniq

    # `lazy` という名前の def があると、書き換えずに残した `xs.lazy` が読めない
    def definitions(unnamed)
      defs = LazyPass.pieces.class_defs
      kept = Pieces.closure(defs, mentioned + %i[initialize on inspect stage to_a])
      # 大きさを聞かないファイルには、大きさを覚える部分を入れない
      sizes = mentioned.include?(:size)
      kept -= %i[size sized] unless sizes
      line = ->(m) { sizes ? Pieces.line(defs[m]) : Pieces.line(defs[m]).gsub(SIZES, "") }
      stubs = ((MISSING & mentioned) - defs.keys - unnamed).map { |m| "def #{m}(*xs) = #{PREFIX}out_of_model(\"Lazy##{m}\"); " }
      "class Lazy#{PREFIX[..-2]}; #{kept.map(&line).join}#{stubs.join}end; #{LazyPass.pieces.functions.values.map { Pieces.line(_1) }.join}".b
    end
  end
end
