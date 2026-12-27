# frozen_string_literal: true

require_relative "source_rewrite_core_facts"

module SourceRewrite
  # 開いた組み込みのクラス・モジュールの本体の定数を、トップレベルの定数にする（docs/decisions/2026-12-27-core-reopen-forms.md）。
  #
  #   class Dir                                  class Dir
  #     VERSION = "1.0"                            end; Dir__sr_k_VERSION = "1.0"; class Dir
  #     def self.shown = VERSION                   def self.shown = Dir__sr_k_VERSION
  #   end                                        end
  #   Dir::VERSION                               Dir__sr_k_VERSION
  #
  # 同じ名前の定数がファイルに1つだけで、読むところが全部、書いた形から、この定数を指すと決まるときに書き換える。
  class CoreConstantPass < Pass
    include CoreFacts

    # 名前から定数を引くか、一覧にするもの
    REFLECTION = /\b(?:const_get|const_set|const_defined\?|constants|const_missing|const_source_location|remove_const|private_constant|deprecate_constant|class_eval|module_eval|class_exec|module_exec|instance_eval|instance_exec|eval|binding|autoload)(?!\w)/n

    private

    def plan
      writes = @root.statements.body.select { |n| core_space?(n) }.flat_map { |n| n.body.body.grep(Prism::ConstantWriteNode).map { |w| [n, w] } }
      return if writes.empty?
      raise GiveUp if code.match?(REFLECTION)

      @moved = writes.to_h { |n, w| [w.name, n] }
      raise GiveUp if @moved.size < writes.size

      writes.each { |n, w| write(n, w) }
      @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).each { |n| read(n) if @moved.key?(n.name) }
    rescue GiveUp
      @edits.clear
    end

    def core_space?(n)
      (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.constant_path.is_a?(Prism::ConstantReadNode) && (CORE_NAMES.include?(n.name) || n.name == :RbConfig) && n.body.is_a?(Prism::StatementsNode) && Object.const_defined?(n.name)
    end

    def core(name) = Object.const_get(name)

    def name_of(k, name) = "#{k}#{PREFIX}k_#{name}"

    def write(n, w)
      # Object と Kernel の定数は、どこからでも名前だけで読める
      raise GiveUp if %i[Object Kernel BasicObject].include?(n.name) || heredocs_in?(n) || (n.is_a?(Prism::ClassNode) && n.superclass)
      # 途中で本体を閉じると、`private` の後の def が public になる
      raise GiveUp if n.body.body.any? { |s| s.is_a?(Prism::CallNode) && s.receiver.nil? && s.arguments.nil? }
      raise GiveUp if written(w.name).size > 1 || !free?(w.value)

      if n.name == :RbConfig
        # 意味論は RbConfig を知らないので、本体が定数だけのときに、モジュールごと外す
        raise GiveUp unless n.body.body.all?(Prism::ConstantWriteNode) && @nodes.grep(Prism::ConstantReadNode).all? { |c| c.name != :RbConfig || c.equal?(n.constant_path) || @parent[c].is_a?(Prism::ConstantPathNode) && @moved.key?(@parent[c].name) }

        @edits[w] = -> { name_of(n.name, w.name).b + " =".b + render(w.operator_loc.end_offset, w.location.end_offset, [w.value]) }
        return @edits[n] = -> { render(n.constant_path.location.end_offset, n.end_keyword_loc.start_offset, [n.body]) }
      end
      @edits[w] = -> { "end; ".b + name_of(n.name, w.name).b + " =".b + render(w.operator_loc.end_offset, w.location.end_offset, [w.value]) + "; #{n.is_a?(Prism::ClassNode) ? "class" : "module"} #{n.name}; ".b }
    end

    # name に値を入れるか、name という名前のクラス・モジュールを作るところ
    def written(name)
      @nodes.select { |n| (n.class.name.match?(/::Constant\w*(?:Write|Target)Node\z/) && (n.respond_to?(:name) ? n.name : n.target.name) == name) || ((n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.name == name) }
    end

    # 値の式が、本体の self にも、作ったものに付く定数の名前にもよらないか
    def free?(v)
      [v, *descendants(v)].none? do |x|
        x.is_a?(Prism::SelfNode) || x.is_a?(Prism::DefNode) || x.class.name.match?(/InstanceVariable|ClassVariable|LocalVariable/) ||
          (x.is_a?(Prism::CallNode) && (x.receiver.nil? ? !Object.private_method_defined?(x.name) : %i[new define].include?(x.name) && !x.receiver.is_a?(Prism::ConstantReadNode))) ||
          (x.is_a?(Prism::ConstantReadNode) && %i[Class Module Struct Data].include?(x.name))
      end
    end

    # 定数 n.name を読むところ
    def read(n)
      k = @moved[n.name].name
      w = written(n.name)[0]
      # 値を入れる前に読むと NameError になる
      raise GiveUp unless n.location.start_offset > w.location.start_offset || loud_before(top_index(w)).empty?
      raise GiveUp if enclosing(n, Prism::DefinedNode)

      if n.is_a?(Prism::ConstantPathNode)
        raise GiveUp unless n.parent.is_a?(Prism::ConstantReadNode) && n.parent.name == k

        return @edits[n] = -> { name_of(k, n.name) }
      end
      return if @parent[n].is_a?(Prism::ConstantPathNode) && !@parent[n].parent.equal?(n)

      # 名前だけで読むときは、書いた場所のクラスとその上のクラスから探す
      c = enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)
      raise GiveUp unless c && core_space?(c) && @parent[@parent[c]].is_a?(Prism::ProgramNode) && core(c.name) <= core(k)

      @edits[n] = -> { name_of(k, n.name) }
    end
  end

  # 前の段が定義を外に出して空になった、組み込みのクラスの2つ目からの文を消す。空の `class Integer; end` は何もしない
  class EmptyReopenPass < Pass
    private

    def plan
      opens = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |n| n.constant_path.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(n.name) && Object.const_defined?(n.name) && @parent[@parent[n]].is_a?(Prism::ProgramNode) }
      opens.group_by(&:name).each_value do |ns|
        empty = ns.select { |n| n.body.nil? && !(n.is_a?(Prism::ClassNode) && n.superclass) }
        empty = empty.drop(1) if empty.size == ns.size
        empty.each { |n| @edits[n] = -> { "\n" * n.slice.b.count("\n") } unless @root.statements.body.last.equal?(n) }
      end
    end
  end
end
