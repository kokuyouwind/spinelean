# frozen_string_literal: true

require_relative "source_rewrite_class_variables"

module SourceRewrite
  # クラスの本体の定数のうち、値を作るときにこのファイルのクラスのオブジェクトを作るもの。Ruby では、本体のそこまでの定義で動くので、
  # 本体をそこで閉じ、トップレベルで代入してから開き直す（docs/decisions/2026-12-28-class-body-forms.md）。
  #
  #   class K; def initialize(n) = …; ONE = new(1); def f = 2; end
  #   class K; def initialize(n) = …; end; K::ONE = K.new(1); class K; def f = 2; end
  #
  # 開き直した本体は、後の ReopenPass が、間に動く式から見えないときだけ1つにまとめる。
  class BodyObjectPass < Pass
    SPACES = [Prism::ClassNode, Prism::ModuleNode].freeze
    # 本体の途中で、クラスの中身や書いた場所を見せるもの
    REFUSED = /\b(?:nesting|binding|eval|const_added|inherited|private_constant|deprecate_constant|const_missing|const_get|const_set|constants|refine|__method__|instance_eval|instance_exec|class_eval|class_exec|module_eval|module_exec)(?!\w)/n
    VISIBILITY = %i[private public protected].freeze

    private

    def plan
      writes = @nodes.grep(Prism::ConstantWriteNode).select { |w| made?(w) }
      return if writes.empty? || code.match?(REFUSED)

      writes.each { |w| move(w) }
    end

    # クラスの本体に直接書いた代入で、値の式がこのファイルのクラスの `new` を呼ぶか。ほかの呼び出しは、
    # 同じ本体で2度定義する関数でなければ、harness/ast.rb がそのまま読む
    def made?(w)
      c = @parent[@parent[w]]
      return false unless c.is_a?(Prism::ClassNode) && !c.body.nil? && @parent[w].equal?(c.body)

      @names ||= @nodes.grep(Prism::DefNode).map(&:name).to_set
      @spaces ||= @nodes.of(*SPACES).group_by { _1.constant_path.slice.split("::").last.to_sym }
      inside(w.value).any? do |n|
        next false unless n.is_a?(Prism::CallNode)

        n.name == :new && (n.receiver.nil? || n.receiver.is_a?(Prism::ConstantReadNode) && @spaces.key?(n.receiver.name)) || n.receiver.nil? && redefined?(n.name, c)
      end
    end

    def redefined?(m, c) = c.body.body.count { |s| s.is_a?(Prism::DefNode) && s.receiver.is_a?(Prism::SelfNode) && s.name == m } > 1

    # メソッドの本体のほかのノード
    def inside(v) = descendants(v).reject { |n| (d = enclosing(n, Prism::DefNode)) && d.location.start_offset >= v.location.start_offset }

    def move(w)
      ups = chain(w)
      raise GiveUp if heredocs_in?(w) || descendants(w.value).any? { |n| n.is_a?(Prism::DefNode) || SPACES.include?(n.class) || n.is_a?(Prism::ConstantWriteNode) || n.class.name.include?("ClassVariable") || n.is_a?(Prism::InstanceVariableReadNode) || n.is_a?(Prism::InstanceVariableWriteNode) || n.is_a?(Prism::InstanceVariableOrWriteNode) }
      c = ups[0]
      path = ups.reverse.map { _1.constant_path.slice }.join("::")
      inside(w.value).each { |n| place(n, w, c, path, ups) }

      state = c.body.body.take_while { !_1.equal?(w) }.select { |s| s.is_a?(Prism::CallNode) && s.receiver.nil? && s.arguments.nil? && VISIBILITY.include?(s.name) }.last
      open = ups.reverse.map { |u| "#{u.is_a?(Prism::ClassNode) ? "class" : "module"} #{u.constant_path.slice}; " }.join
      @edits[w] = -> { "#{"end; " * ups.size}#{path}::#{w.name} = ".b + text(w.value) + "; #{open}#{"#{state.name}; " if state}".b }
    end

    # w を囲むクラス・モジュール（内側から）。トップレベルまで、本体に直接書いたものだけ
    def chain(w)
      ups = []
      n = w
      until @parent[@parent[n]].is_a?(Prism::ProgramNode)
        up = @parent[@parent[n]]
        # 分けた本体で、ローカル変数は続かない
        raise GiveUp unless SPACES.include?(up.class) && @parent[n].equal?(up.body) && up.locals.empty? && up.constant_path.is_a?(Prism::ConstantReadNode)

        ups << up
        n = up
      end
      ups
    end

    # トップレベルに出しても、同じものを指すようにする
    def place(n, w, c, path, ups)
      case n
      when Prism::SelfNode then @edits[n] = -> { path }
      when Prism::ConstantReadNode
        @edits[n] = -> { "#{scope(n.name, ups)}#{n.name}" }
      when Prism::ConstantPathNode
        raise GiveUp if n.parent.nil?
      when Prism::CallNode
        return unless n.receiver.nil?
        # 本体の `new` と、自分の関数の呼び出し。private なら、外からは呼べない
        hidden = @nodes.grep(Prism::CallNode).any? { |m| m.name == :private_class_method && descendants(m).any? { |s| s.is_a?(Prism::SymbolNode) && s.unescaped == n.name.to_s || s.is_a?(Prism::DefNode) && s.name == n.name } }
        own = n.name == :new || own_function?(n.name, c)
        raise GiveUp if !own && @names.include?(n.name) && !top_def?(n.name) || hidden
        return unless own

        @edits[n] = -> { "#{path}.".b + inner(n) }
      end
    end

    # 定数 name が、囲むクラスのどれの中にあるか。トップレベルか組み込みのものなら空
    def scope(name, ups)
      defs = @nodes.select { |d| (d.is_a?(Prism::ConstantWriteNode) || SPACES.include?(d.class)) && d.name == name }
      i = ups.index { |u| defs.any? { |d| (s = @parent[@parent[d]]) && SPACES.include?(s.class) && s.name == u.name } }
      return ups.drop(i).reverse.map { "#{_1.constant_path.slice}::" }.join if i
      raise GiveUp unless defs.any? { @parent[@parent[_1]].is_a?(Prism::ProgramNode) } || defs.empty? && CORE_NAMES.include?(name)

      ""
    end

    def own_function?(m, c)
      @nodes.of(*SPACES).select { _1.name == c.name }.any? do |k|
        (k.body.is_a?(Prism::StatementsNode) ? k.body.body : []).any? { |s| s.is_a?(Prism::DefNode) && s.receiver.is_a?(Prism::SelfNode) && s.name == m || s.is_a?(Prism::CallNode) && s.arguments&.arguments.to_a.any? { |d| d.is_a?(Prism::DefNode) && d.receiver && d.name == m } }
      end
    end

    def top_def?(m) = @nodes.grep(Prism::DefNode).select { _1.name == m }.all? { @parent[@parent[_1]].is_a?(Prism::ProgramNode) }
  end
end
