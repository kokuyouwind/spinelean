# frozen_string_literal: true

require_relative "source_rewrite_method_table"

module SourceRewrite
  # 文面のリテラルや、定数の書き方だけで答えが決まるもの（docs/decisions/2026-12-25-class-statements.md）。
  #
  #   alias :"m#{"3"}" m1                 alias :m3 m1
  #   7::C = 1・class nil::C; end         raise(TypeError, "7 is not a class/module")
  #   class A; ::C = 1; end               C = 1; class A; end
  #   Object::X・Object::X ||= 1          X・X = 1
  #   module M; end; M.name・M.class      "M".freeze・Module
  class LiteralFormPass < Pass
    include MethodTable

    SPACES = [Prism::ClassNode, Prism::ModuleNode].freeze

    private

    def plan
      @made = method_names
      @opened = @nodes.select { |n| SPACES.include?(n.class) }.map { _1.constant_path.slice.delete_prefix("::").to_sym }
      @nodes.each do |n|
        case n
        when Prism::CallNode then module_word(n)
        when Prism::AliasMethodNode then [n.new_name, n.old_name].each { symbol(_1) }
        when Prism::UndefNode then n.names.each { symbol(_1) }
        when Prism::ConstantPathWriteNode then path_write(n)
        when Prism::ConstantPathOrWriteNode then or_write(n)
        when Prism::ConstantPathNode then root_constant(n)
        when *SPACES then under_literal(n)
        end
      end
    end

    # 式展開の中身がリテラルだけのシンボル
    def symbol(s)
      return unless s.is_a?(Prism::InterpolatedSymbolNode)

      parts = s.parts.map { |x| part(x) or return }
      @edits[s] = -> { parts.join.to_sym.inspect }
    end

    def part(x)
      return x.unescaped if x.is_a?(Prism::StringNode)
      return unless x.is_a?(Prism::EmbeddedStatementsNode) && x.statements&.body&.size == 1

      v = x.statements.body[0]
      v.unescaped if v.is_a?(Prism::StringNode) || v.is_a?(Prism::SymbolNode)
    end

    # --- 定数 ---

    # クラスでない値の文面。なければ nil
    def not_a_space(k)
      return k.slice if [Prism::IntegerNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode].include?(k.class) && k.slice.match?(/\A(?:\d+|nil|true|false)\z/)
      return unless k.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(k.name)

      ws = @nodes.select { |w| w.respond_to?(:name) && w.name == k.name && w.class.name.match?(/Constant\w*(?:Write|Target)|ClassNode|ModuleNode/) }
      w = ws[0]
      w.value.slice if ws.size == 1 && w.is_a?(Prism::ConstantWriteNode) && w.value.slice.match?(/\A\d+\z/) && @parent[@parent[w]].is_a?(Prism::ProgramNode) && w.location.start_offset < k.location.start_offset
    end

    def path_write(n)
      v = n.target.parent
      if v.nil? then root_write(n)
      elsif (t = not_a_space(v)) then @edits[n] = -> { "raise(TypeError, \"#{t} is not a class/module\")" } if constant?(n.value)
      elsif object?(v) && @parent[@parent[n]].is_a?(Prism::ProgramNode) then @edits[n] = -> { "#{n.target.name} = #{text(n.value)}" }
      end
    end

    # `class nil::C; end`
    def under_literal(n)
      k = n.constant_path
      return unless k.is_a?(Prism::ConstantPathNode) && k.parent && (t = not_a_space(k.parent)) && (!n.is_a?(Prism::ClassNode) || n.superclass.nil?)

      @edits[n] = -> { "raise(TypeError, \"#{t} is not a class/module\")" }
    end

    # トップレベルのクラスの本体の、値の決まった `::C = v`。クラスの文の前に置く
    def root_write(n)
      return unless constant?(n.value) && !heredocs_in?(n.value) && descendants(n.value).none?(Prism::SelfNode)

      list = @parent[n]
      c = @parent[list]
      name = n.target.name
      if c.is_a?(Prism::ProgramNode) then return @edits[n] = -> { "#{name} = #{text(n.value)}" }
      end
      return unless SPACES.include?(c.class) && @parent[@parent[c]].is_a?(Prism::ProgramNode) && !@edits[c]
      # 前の文から見えない、ほかに同じ名前がない
      return if !list.body[0].equal?(n) || @nodes.any? { |x| !x.equal?(n) && !x.equal?(n.target) && x.respond_to?(:name) && x.name == name && (x.class.name.match?(/Constant\w*(?:Write|Target)|ClassNode|ModuleNode/) || x.location.start_offset < n.location.start_offset) } || c.is_a?(Prism::ClassNode) && c.superclass

      @edits[n] = -> { "" }
      @edits[c] = -> { "#{name} = #{text(n.value)}; ".b + inner(c) }
    end

    def object?(k) = k.is_a?(Prism::ConstantReadNode) && k.name == :Object && !@opened.include?(:Object)

    # `Object::X`。X は、トップレベルのただ1つの定数
    def root_constant(n)
      return unless object?(n.parent) && [Prism::ConstantPathNode, Prism::ConstantPathWriteNode, Prism::ConstantPathOrWriteNode, *SPACES, Prism::DefinedNode].none? { @parent[n].is_a?(_1) } && only_at_top?(n.name)

      @edits[n] = -> { n.name.to_s }
    end

    def only_at_top?(name)
      ws = @nodes.select { |w| (w.is_a?(Prism::ConstantWriteNode) || SPACES.include?(w.class)) && w.name == name }
      root = @nodes.grep(Prism::ConstantPathWriteNode).any? { |w| w.target.parent.nil? && w.target.name == name }
      (root || ws.any?) && ws.all? { |w| @parent[@parent[w]].is_a?(Prism::ProgramNode) }
    end

    # はじめて書く `Object::X ||= v`
    def or_write(n)
      name = n.target.name
      return unless object?(n.target.parent) && !CORE_NAMES.include?(name) && enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::WhileNode, Prism::UntilNode, *SPACES).nil?
      return if @nodes.any? { |x| !x.equal?(n.target) && !x.equal?(n) && x.respond_to?(:name) && x.name == name && x.class.name.include?("Constant") || SPACES.include?(x.class) && x.constant_path.slice == name.to_s }

      v = temp
      @edits[n] = -> { @parent[n].is_a?(Prism::StatementsNode) && @parent[@parent[n]].is_a?(Prism::ProgramNode) ? "#{name} = #{text(n.value)}" : "(#{v} = (#{text(n.value)}); #{v})" }
    end

    # `M.name` をリテラルにすると、同じものかの答えが変わりうるか。モジュールの値から読んだ `m.name` は `M.name` と同じもので、
    # リテラルの `"M".freeze` は違うもの
    def identity_seen?(name)
      return false unless code.match?(/\b(?:equal\?|object_id|__id__|compare_by_identity)/n)

      @nodes.of(Prism::StringNode, Prism::SymbolNode).any? { |s| s.unescaped == name.to_s } ||
        @nodes.of(Prism::ConstantReadNode).any? { |c| c.name == name && !@parent[c].is_a?(Prism::ModuleNode) && !(@parent[c].is_a?(Prism::CallNode) && @parent[c].receiver.equal?(c)) }
    end

    # トップレベルのモジュールの `M.name`・`M.class`
    def module_word(n)
      return unless %i[name class].include?(n.name) && n.receiver.is_a?(Prism::ConstantReadNode) && n.arguments.nil? && n.block.nil? && !@made.include?(n.name) && !@opened.include?(:Module)

      ms = @nodes.select { |m| SPACES.include?(m.class) && m.constant_path.slice == n.receiver.name.to_s || m.is_a?(Prism::ConstantWriteNode) && m.name == n.receiver.name }
      return unless ms.any? && ms.all? { |m| m.is_a?(Prism::ModuleNode) && @parent[@parent[m]].is_a?(Prism::ProgramNode) } && ms[0].location.start_offset < n.location.start_offset

      return if n.name == :name && identity_seen?(n.receiver.name)

      @edits[n] = -> { n.name == :name ? "\"#{n.receiver.name}\".freeze" : "Module" }
    end
  end

  # リテラルと `$~` の値。そのままで読めるファイルにも使う（意味論は、文字列のリテラルの frozen? と、MatchData の表示を定めない）
  #
  #   "a".frozen?・__FILE__.frozen?       true（`# frozen_string_literal: true` があるとき。なければ、__FILE__ をリテラルにする）
  #   print($~)・"#{$~}"                  print($~.to_s)・"#{$~.to_s}"
  #   f = proc { … }; f.source_location   [__FILE__, 3]（ブロックを開いた行）
  class LiteralValuePass < Pass
    MAGIC = /\A(?:#.*\n)*#.*frozen[_-]string[_-]literal: *true/ni

    private

    def plan
      @made = method_names
      @nodes.of(Prism::CallNode, Prism::InterpolatedStringNode).each do |n|
        case n
        when Prism::CallNode then frozen(n) || printed(n) || place(n)
        when Prism::InterpolatedStringNode then n.parts.grep(Prism::EmbeddedStatementsNode).each { |e| shown(e.statements&.body&.last) } unless @made.include?(:to_s)
        end
      end
    end

    # 文面に見える Proc の source_location。前の段が行を動かしていないことを、元のソースの同じ行にブロックがあるかで確かめる
    def place(n)
      return unless n.name == :source_location && n.arguments.nil? && n.block.nil? && !n.safe_navigation? && !@made.include?(:source_location) && @counter.original

      r = n.receiver
      if r.is_a?(Prism::LocalVariableReadNode)
        # BEGIN は、書いた場所より前に動く
        return if enclosing(n, Prism::PreExecutionNode)

        ws = @nodes.select { |w| (w.class.name.match?(/::LocalVariable\w*(?:Write|Target)Node\z/) || w.class.name.include?("Parameter") || w.is_a?(Prism::BlockLocalVariableNode)) && w.respond_to?(:name) && w.name == r.name }
        # 1度だけ、呼び出しより前にトップレベルで入れた変数
        return unless ws.size == 1 && ws[0].is_a?(Prism::LocalVariableWriteNode) && @parent[@parent[ws[0]]].is_a?(Prism::ProgramNode) && ws[0].location.end_offset <= n.location.start_offset

        r = ws[0].value
      end
      at = proc_opening(r)&.start_line
      return if at.nil? || original_openings[at] != 1

      @edits[n] = -> { r.equal?(n.receiver) ? "(#{text(r)}; [__FILE__, #{at}])" : "[__FILE__, #{at}]" }
    end

    # 元のソースの行と、そこで開く Proc の数
    def original_openings = @original_openings ||= descendants(Prism.parse(@counter.original).value).filter_map { |x| proc_opening(x)&.start_line }.tally

    # Proc を作る式の、`{` か `do`
    def proc_opening(r)
      case r
      when Prism::LambdaNode then r.opening_loc
      when Prism::CallNode
        kernel = r.receiver.nil? && %i[proc lambda].include?(r.name) && !@made.include?(r.name)
        r.block.opening_loc if r.block.is_a?(Prism::BlockNode) && r.arguments.nil? && (kernel || (r.name == :new && !@made.include?(:new) && r.receiver.is_a?(Prism::ConstantReadNode) && r.receiver.name == :Proc))
      end
    end

    # 文字列のリテラルの frozen?。実行時に作る文字列は、いつも凍結していない
    def frozen(n)
      return unless n.name == :frozen? && n.arguments.nil? && n.block.nil? && n.receiver && !@made.include?(:frozen?)

      r = n.receiver
      r = r.body.body[0] while r.is_a?(Prism::ParenthesesNode) && r.body.is_a?(Prism::StatementsNode) && r.body.body.size == 1
      return if heredoc?(r)

      case r
      # 印のないファイルでは、Spinel だけが true にする。そのリテラルは ast.rb が読む
      when Prism::StringNode, Prism::SourceFileNode
        if @src.match?(MAGIC) then @edits[n] = -> { "(true)" }
        elsif r.is_a?(Prism::SourceFileNode) then @edits[n] = -> { "\"\".frozen?" }
        end
      when Prism::InterpolatedStringNode then @edits[n] = -> { "(#{inner(r)}; false)" } if computed?(r)
      end
    end

    # 実行時に作る文字列か。固定した Spinel は、文字列だけの式展開をリテラルにまとめる
    def computed?(r) = r.parts.grep(Prism::EmbeddedStatementsNode).any? { |e| !(v = e.statements&.body&.last).nil? && !v.is_a?(Prism::StringNode) && !v.is_a?(Prism::InterpolatedStringNode) }

    # `print(…)`・`puts(…)` の引数の値になる `$~`
    def printed(n)
      return unless %i[print puts].include?(n.name) && n.receiver.nil? && !@made.include?(n.name) && !@made.include?(:to_s)

      n.arguments&.arguments&.each { |a| shown(a) }
      nil
    end

    def shown(v)
      case v
      when Prism::BackReferenceReadNode, Prism::GlobalVariableReadNode then @edits[v] = -> { "$~.to_s" } if v.name == :$~
      when Prism::ParenthesesNode then shown(v.body.body.last) if v.body.is_a?(Prism::StatementsNode)
      when Prism::AndNode then shown(v.right)
      end
    end
    end
end
