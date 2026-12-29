# frozen_string_literal: true

module SourceRewrite
  # main だけが持つメソッド `def self.k` と、同じ名前のトップレベルの def（どのオブジェクトも持つ）が両方あるファイルで、main のものを別の名前の
  # トップレベルの def にする（docs/decisions/2026-12-29-definition-rest.md）。同じ名前の def がなければ SingletonPass が読む。
  #
  #   def k = 1                      def k = 1
  #   def self.w = k                 def __sr_main_w = (if $__sr_has_k then __sr_main_k else k end)
  #   def self.k = 2                 def __sr_main_k = 2; $__sr_has_k = true
  #   p w, k                         p __sr_main_w, __sr_main_k
  #
  # self が main とわかる呼び出しだけが main のものを呼びうる。main でもほかのオブジェクトでもありうるところ（トップレベルのふつうの def の中）で
  # 呼んでいれば、読まない。
  class MainMethodPass < Pass
    # メソッドのありかや名前、main の値を見せるもの
    SHOWN = /\b(?:singleton_methods?|define_singleton_method|define_method|instance_eval|instance_exec|class_eval|class_exec|module_eval|module_exec|methods|private_methods|public_methods|source_location|method_missing|respond_to_missing\?|undef|undef_method|remove_method|super_method|binding|TOPLEVEL_BINDING|eval|Ractor|ObjectSpace|caller|caller_locations|backtrace|backtrace_locations|__method__|instance_method|method_added|singleton_method_added|full_message)(?!\w)/n
    # ブロックの中の self を変えるもの
    REBINDS = %i[new define].freeze

    private

    def plan
      defs = main_defs
      plain = @nodes.grep(Prism::DefNode).select { |d| d.receiver.nil? && top?(d) }.map(&:name)
      return if (defs.map { |d, _| d.name } & plain).empty? || code.match?(SHOWN)

      names = defs.group_by { |d, _| d.name }.transform_values { |ds| ds.map(&:first) }
      check(names, defs.map(&:first))
      @mains = defs.to_h.compare_by_identity
      calls = @nodes.grep(Prism::CallNode).select { |n| names.key?(n.name) && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) }
      calls.each { |n| call(n, names[n.name], plain.include?(n.name)) }
      defs.each { |d, _| @edits[d] = -> { define(d) } }
      defs.filter_map(&:last).uniq(&:__id__).each { |c| @edits[c] = -> { opened(c) } }
    end

    def top?(n) = @parent[n].is_a?(Prism::StatementsNode) && @parent[@parent[n]].is_a?(Prism::ProgramNode)

    # main のメソッドの def と、それを書いた `class << self`（`def self.f` なら nil）
    def main_defs
      @root.statements.body.flat_map do |s|
        next [[s, nil]] if s.is_a?(Prism::DefNode) && s.receiver.is_a?(Prism::SelfNode)
        next [] unless s.is_a?(Prism::SingletonClassNode) && s.expression.is_a?(Prism::SelfNode)
        raise GiveUp unless s.body.is_a?(Prism::StatementsNode) && s.body.body.all? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? }

        s.body.body.map { |d| [d, s] }
      end
    end

    def check(names, defs)
      # 組み込みのメソッドと同じ名前は、Ruby が中で呼ぶことがある
      raise GiveUp unless names.each_key.all? { |m| m.match?(/\A[a-z_]\w*[?!]?\z/) && !Object.method_defined?(m) && !Object.private_method_defined?(m) }
      # 最後の文の値（def の名前）は、だれも使わない。ほかの場所の `def self.f` は、self が main かどうかを見ていない
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| d.receiver.is_a?(Prism::SelfNode) && context(d) != :none && !defs.include?(d) }
      raise GiveUp if defs.any? { |d| heredocs_in?(d) || descendants(d).any? { |n| n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode) } }
      # main を値にすると、`x.f` でも呼べる
      raise GiveUp if @nodes.grep(Prism::SelfNode).any? { |n| !quiet_self?(n) && context(n) != :none }
      # 名前の値からの呼び出しは、main でないとわかる `K.new.send(:f)` だけ
      raise GiveUp if @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |n| n.unescaped.valid_encoding? && names.key?(n.unescaped.to_sym) && !sent_to_new?(n) }
      raise GiveUp if @nodes.any? { |n| n.is_a?(Prism::AliasMethodNode) || n.is_a?(Prism::CallNode) && (%i[send __send__ public_send respond_to? method].include?(n.name) && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) || n.name == :extend && context(n) != :none) }
    end

    def quiet_self?(n)
      up = @parent[n]
      up.is_a?(Prism::CallNode) && up.receiver.equal?(n) || up.is_a?(Prism::DefNode) || up.is_a?(Prism::SingletonClassNode)
    end

    def sent_to_new?(n)
      c = @parent[@parent[n]]
      c.is_a?(Prism::CallNode) && %i[send __send__].include?(c.name) && c.arguments.arguments[0].equal?(n) && c.receiver.is_a?(Prism::CallNode) && c.receiver.name == :new && c.receiver.receiver.is_a?(Prism::ConstantReadNode)
    end

    # n の self。:main（main とわかる）・:any（main のことも、ほかのこともある）・:none（main でない）
    def context(n)
      while (up = @parent[n])
        case up
        when Prism::DefNode
          return :main if @mains ? @mains.key?(up) : up.receiver.is_a?(Prism::SelfNode) && top?(up)
          return up.receiver.nil? && top?(up) ? :any : :none unless up.receiver.equal?(n)
        when Prism::ClassNode then return :none unless up.superclass.equal?(n)
        when Prism::ModuleNode then return :none
        when Prism::SingletonClassNode then return :none unless up.expression.equal?(n)
        when Prism::CallNode then return :any if up.block.equal?(n) && REBINDS.include?(up.name)
        end
        n = up
      end
      :main
    end

    def call(n, defs, plain)
      where = context(n)
      return if where == :none
      raise GiveUp if where == :any

      made = made?(n, defs[0])
      return if made == false

      after = -> { render(n.message_loc.end_offset, n.location.end_offset, [n.arguments, n.block].compact) }
      return @edits[n] = -> { name(n.name) + after.call } if made
      # まだないときに呼ぶと NameError になる
      raise GiveUp unless plain && !n.slice.include?("\n") && !heredocs_in?(n)

      (@flags ||= {})[n.name] = true
      @edits[n] = -> { "(if #{flag(n.name)} then ".b + name(n.name) + after.call + " else ".b + inner(n) + " end)".b }
    end

    # n が動くときに、def d がもう動いているか。文面で決まらなければ nil
    def made?(n, d)
      later = enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)
      later = enclosing(later, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode) while later && enclosing(later, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)
      at = (later || n).location.start_offset
      return true if at >= d.location.start_offset

      later ? nil : false
    end

    def name(m) = "#{PREFIX}main_#{m}".b
    def flag(m) = "$#{PREFIX}has_#{m.to_s.sub("?", "_p").sub("!", "_b")}"

    def define(d)
      "def ".b + name(d.name) + render(d.name_loc.end_offset, d.location.end_offset, d.compact_child_nodes - [d.receiver]) + ("; #{flag(d.name)} = true" if @flags&.key?(d.name)).to_s.b
    end

    # `class << self; def f; end; end` は、中の def だけを並べる
    def opened(c)
      a, z = c.body.body.values_at(0, -1)
      head = @src.byteslice(c.location.start_offset, a.location.start_offset - c.location.start_offset)
      tail = @src.byteslice(z.location.end_offset, c.location.end_offset - z.location.end_offset)
      "\n".b * head.count("\n") + render(a.location.start_offset, z.location.end_offset, c.body.body) + "\n".b * tail.count("\n")
    end
  end
end
