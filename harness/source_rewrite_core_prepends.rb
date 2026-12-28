# frozen_string_literal: true

module SourceRewrite
  # 組み込みのクラスに prepend したモジュールのメソッドを、そのクラスの本体に写す（docs/decisions/2026-12-28-core-reopen-rest.md）。
  #
  #   module Loud; def size = super + 1; end      module Loud; end
  #   String.prepend(Loud)                        class String; alias __sr_under_size size; def size = __sr_under_size() + 1; end
  #
  # prepend したメソッドは、クラス自身のメソッドより先に見つかるので、クラスのメソッドを置き換えたのと同じに動く。`super` は、置き換える前の
  # メソッドの別名を呼ぶ。同じ名前をほかの所で定義していれば、どちらが先に見つかるかが変わるので読まない。
  class CorePrependPass < Pass
    # prepend したモジュールや、メソッドの持ち主が見えるもの
    SEEN = /\b(?:ancestors|included_modules|include\?\s*\(?[A-Z]|instance_method|public_instance_method|\w*instance_methods|\w*method_defined\?|public_method|method|methods|owner|super_method|source_location|prepended|prepend_features|refine|using|undef|undef_method|remove_method|method_missing|__method__|__callee__|caller|backtrace|class_eval|module_eval|class_exec|module_exec|instance_eval|instance_exec|eval|const_get|binding|ObjectSpace|TracePoint|set_trace_func)(?!\w)/n
    # すべての値に届くものは、並びがほかのクラスのメソッドと重なる
    TARGETS = (CORE_NAMES - %i[Object Kernel BasicObject Comparable Enumerable Module Class Fiber Thread Time IO File Dir]).freeze

    private

    def plan
      return if !code.match?(/\bprepend\b/n) || code.match?(SEEN)

      @drops = {}.compare_by_identity
      sites = @nodes.grep(Prism::CallNode).filter_map { |c| site(c) }
      return if sites.empty?

      sites.each { |c, k, a| copy(c, k, a, sites) }
      @drops.each_key { |m| @edits[m] = -> { "#{m.is_a?(Prism::ModuleNode) ? "module #{m.name}" : raise(GiveUp)}#{lines_of(m)}; end" } }
    rescue GiveUp
      @edits.clear
    end

    # [`prepend M` の呼び出し, 組み込みのクラスの名前, M か `Module.new { … }`]
    def site(c)
      as = c.arguments&.arguments || []
      return unless c.name == :prepend && as.size == 1 && c.block.nil? && @parent[c].is_a?(Prism::StatementsNode)

      up = @parent[@parent[c]]
      if c.receiver.nil? then k = up if up.is_a?(Prism::ClassNode) && up.constant_path.is_a?(Prism::ConstantReadNode) && @parent[@parent[up]].is_a?(Prism::ProgramNode)
      elsif c.receiver.is_a?(Prism::ConstantReadNode) && up.is_a?(Prism::ProgramNode) then k = c.receiver
      end
      return if k.nil? || !TARGETS.include?(k.name) || !Object.const_defined?(k.name) || !Object.const_get(k.name).is_a?(Class)
      raise GiveUp unless module_name?(as[0]) || module_literal?(as[0])

      [c, k.name, as[0]]
    end

    def module_literal?(a) = a.is_a?(Prism::CallNode) && a.name == :new && a.receiver.is_a?(Prism::ConstantReadNode) && a.receiver.name == :Module && a.block.is_a?(Prism::BlockNode) && a.block.parameters.nil?

    def module_name?(a) = a.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(a.name)

    def copy(c, k, a, sites)
      m = module_literal?(a) ? a.block : module_of(a, c, sites)
      defs = m.body.nil? ? [] : m.body.is_a?(Prism::StatementsNode) ? m.body.body : raise(GiveUp)
      raise GiveUp unless defs.all? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? && d.name != :initialize } && defs.map(&:name).uniq.size == defs.size && !heredocs_in?(m)

      inside = { m => true }.compare_by_identity
      sites.each { |_, _, x| (y = module_literal?(x) ? x.block : named(x)) && inside[y] = true }
      # 同じ名前の、ほかの定義。このファイルのクラスのものは、組み込みの値の呼び出しに届かない
      others = @nodes.grep(Prism::DefNode).reject { |d| inside[@parent[@parent[d]]] || inside[@parent[d]] || enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode, Prism::SingletonClassNode).then { |o| o.is_a?(Prism::ClassNode) && o.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(o.name) } }.map(&:name) + aliased
      raise GiveUp if defs.any? { |d| others.include?(d.name) } || sites.count { |_, x, _| x == k || related?(x, k) } > 1 && defs.any?

      lines = defs.map { |d| def_line(d, k) }
      drop = @nodes.grep(Prism::ModuleNode).include?(m) && defs.any?
      @drops[m] = true if drop
      body = lines.empty? ? "nil" : lines.join("; ")
      @edits[c] = -> { c.receiver ? "class #{k}; #{body}; #{lines_of(c)}end".b : body + lines_of(c) }
    end

    # n の文面にある改行。行の番号がずれないように残す
    def lines_of(n) = "\n" * n.slice.b.count("\n")

    def named(a) = @nodes.grep(Prism::ModuleNode).find { |m| m.name == a.name }

    def related?(a, b)
      x, y = [a, b].map { |c| Object.const_get(c) }
      x <= y || y <= x
    end

    # 別名にした名前と、書き換えで値を作るもの
    def aliased = @nodes.of(Prism::AliasMethodNode, Prism::CallNode).flat_map { |n| n.is_a?(Prism::AliasMethodNode) ? [n.new_name, n.old_name] : %i[alias_method attr_reader attr_accessor attr_writer attr define_method define_singleton_method private public protected].include?(n.name) ? n.arguments&.arguments || [] : [] }.grep(Prism::SymbolNode).map { _1.unescaped.to_sym }

    # 1度だけ書いた、前にあるモジュール。prepend するほかに使わないこと
    def module_of(a, c, sites)
      ms = @nodes.of(Prism::ModuleNode, Prism::ClassNode).select { |n| n.name == a.name }
      raise GiveUp unless ms.size == 1 && ms[0].is_a?(Prism::ModuleNode) && ms[0].constant_path.is_a?(Prism::ConstantReadNode) && @parent[@parent[ms[0]]].is_a?(Prism::ProgramNode) && ms[0].location.start_offset < c.location.start_offset
      raise GiveUp unless @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::ConstantWriteNode).select { |x| x.name == a.name }.all? { |x| x.equal?(ms[0].constant_path) || sites.any? { |_, _, y| y.equal?(x) } }

      ms[0]
    end

    # 本体に写す def。super は、置き換える前のメソッドの別名を呼ぶ
    def def_line(d, k)
      inside = descendants(d).drop(1)
      raise GiveUp if inside.any? { |x| [Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::DefinedNode].any? { |t| x.is_a?(t) } || x.class.name.include?("ClassVariable") }

      supers = inside.select { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) }
      return one_line(inner(d)) if supers.empty?
      raise GiveUp unless Object.const_get(k).method_defined?(d.name)

      under = "#{PREFIX}under_#{SourceRewrite.plain_name(d.name)}"
      supers.each { |x| @edits[x] = -> { super_text(d, x, under) } }
      "alias #{under} #{d.name}; ".b + one_line(inner(d))
    end

    def super_text(d, x, under)
      raise GiveUp unless enclosing(x, Prism::DefNode).equal?(d) && enclosing(x, Prism::BlockNode, Prism::LambdaNode).then { |b| b.nil? || b.location.start_offset < d.location.start_offset }

      # ブロックを書かない super は、受け取ったブロックを渡す
      blk = d.parameters&.block&.name
      raise GiveUp if x.block.nil? && blk.nil? && (@nodes.grep(Prism::CallNode).any? { |c| c.name == d.name && c.block } || code.match?(/\b(?:send|__send__|public_send)\b/n))
      if x.is_a?(Prism::SuperNode)
        as = [(text(x.arguments) if x.arguments), (text(x.block) if x.block.is_a?(Prism::BlockArgumentNode)), ("&#{blk}" if blk && x.block.nil?)]
        return "#{under}(#{as.compact.join(", ")})#{" #{text(x.block)}" if x.block.is_a?(Prism::BlockNode)}"
      end

      ps = d.parameters
      raise GiveUp if x.block || ps && (ps.keywords.any? || ps.keyword_rest || (ps.rest && !ps.rest.respond_to?(:name)) || (ps.rest && ps.rest.name.nil?) || (ps.requireds + ps.posts).any?(Prism::MultiTargetNode))

      as = ps ? [*ps.requireds.map(&:name), *ps.optionals.map(&:name), *("*#{ps.rest.name}" if ps.rest), *ps.posts.map(&:name), *("&#{blk}" if blk)] : []
      "#{under}(#{as.join(", ")})"
    end
  end
end
