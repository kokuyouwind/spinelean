# frozen_string_literal: true

require_relative "source_rewrite_list_values"

module SourceRewrite
  # ListPass の続き。写しで追えない定義（条件つきの def・メソッドの中の `define_method`・`class_eval` のブロックなど）が、どのクラスの
  # メソッドを変えうるかを求める（docs/decisions/2026-12-30-core-and-conversion-stops.md）。変えうるクラスに関わる問いだけを、答えずに残す。
  module ListChanges
    # どのクラスを変えるかを、受け手から決められないもの
    UNPLACED = %i[instance_eval class_exec module_exec instance_exec eval const_set remove_const refine using append_features extend_object prepend_features include_all load autoload
                  def_delegator def_delegators def_instance_delegator def_instance_delegators].freeze
    # ブロックを取らない Array のメソッド
    BLOCKLESS = %i[clear length size reverse compact pop shift hash to_s inspect].freeze

    private

    # 写しで追えなかった変更 ns に関わる問いを、答えないことにする
    def leave_changed(ns)
      return if ns.empty?

      hit = Set.new.compare_by_identity
      ns.each { |n| hit.merge(touched(n)) }
      @queries.each { |q| q.value = :unknown if outside_mirror?(q.node) || (hit.any? && (ups = looked_up(q)).nil?) || ups&.any? { hit.include?(_1) } }
      # 答えずに残した一覧の並びの順は、CRuby でも、名前が文面に出てくる順で変わる
      left = @nodes.of(Prism::CallNode).select { |n| ListValues::LISTS.include?(n.name) } - @queries.reject { _1.value.nil? || _1.value == :unknown }.map(&:node)
      raise GiveUp unless left.all? { unordered_value?(_1) }
    end

    # 問い q の答えに関わるクラス。わからなければ nil
    def looked_up(q)
      n = q.node
      return [] if q.value == :unknown
      return nil if q.later && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode))

      k = receiver(n, @asked_in[n], q.value.path) or return nil
      k = k.real if k.is_a?(ListValues::Core)
      return k.singleton_class.ancestors if %i[respond_to? singleton_methods methods].include?(n.name)

      own = arguments(n)[ListValues::ASKS.include?(n.name) ? 1 : 0].is_a?(Prism::FalseNode)
      own ? [k] : k.ancestors
    end

    # 写しにしていないクラスの本体か、self の変わるブロックの中の問いか
    def outside_mirror?(n)
      up = n
      while (up = @parent[up])
        return true if [Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode].include?(up.class) && !@seen[up]
        return true if up.is_a?(Prism::BlockNode) && !at_once?(up) && !@seen[@parent[up]] && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode))
      end
      false
    end

    # 変更 n でメソッドの変わりうるクラス。決められなければあきらめる
    def touched(n)
      case n
      when Prism::ClassNode then n.superclass ? sides(known_space(n)) : []
      when Prism::ModuleNode, Prism::SingletonClassNode then []
      when Prism::DefNode
        return only_methods(definee(n)) if n.receiver.nil?

        n.receiver.is_a?(Prism::SelfNode) ? sides(*selves(n)) : sides(named_space(n.receiver, n))
      when Prism::AliasMethodNode, Prism::UndefNode then only_methods(definee(n))
      when Prism::CallNode then touched_by_call(n)
      else raise GiveUp
      end
    end

    def touched_by_call(n)
      if maker?(n)
        raise GiveUp if @parent[n].is_a?(Prism::ConstantWriteNode) && @spaces.any? { |name, _| name.split("::").last == @parent[n].name.to_s }

        return []
      end
      own = n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)
      if unknown_send?(n)
        # オブジェクトの `send(name, x)` が変えるのは、そのオブジェクトだけのメソッド
        raise GiveUp unless own && selves(n).empty? && enclosing(n, Prism::DefNode)

        return []
      end
      raise GiveUp if UNPLACED.include?(n.name)
      return sides(*selves(n)) if own
      raise GiveUp unless n.receiver.is_a?(Prism::ConstantReadNode)

      k = named_space(n.receiver, n)
      # ブロックの中の def は、1つずつ見る
      return [] if %i[class_eval module_eval].include?(n.name) && n.arguments.nil? && n.block.is_a?(Prism::BlockNode)
      raise GiveUp if %i[class_eval module_eval].include?(n.name)

      sides(k)
    end

    def sides(*ks) = ks.compact.map { _1.is_a?(ListValues::Core) ? _1.real : _1 }.flat_map { |k| [k, k.singleton_class] }

    # レシーバのない def が変えるもの。モジュールは `module_function` もありうる
    def only_methods(k)
      k = k.real if k.is_a?(ListValues::Core)
      return [] if k.nil?

      k.instance_of?(Module) ? sides(k) : [k]
    end

    # 名前のついたクラスの写し。写しのないものに尋ねる問いには答えないので nil
    def named_space(c, at)
      raise GiveUp unless c.is_a?(Prism::ConstantReadNode)

      path = []
      up = at
      while (up = @parent[up])
        path.unshift(up.constant_path.slice) if up.is_a?(Prism::ClassNode) || up.is_a?(Prism::ModuleNode)
      end
      k = resolve(c, path)
      raise GiveUp if k.nil? && @nodes.of(Prism::ClassNode, Prism::ModuleNode).none? { |x| x.name == c.name }

      k
    end

    def known_space(c)
      names = [c]
      while (c = enclosing(c, Prism::ClassNode, Prism::ModuleNode))
        names.unshift(c)
      end
      raise GiveUp unless names.all? { _1.constant_path.is_a?(Prism::ConstantReadNode) }

      full = names.map(&:name).join("::")
      @spaces[full] || (names.size == 1 && core?(full) && Object.const_defined?(full) ? ListValues::Core.new(Object.const_get(full)) : nil)
    end

    # レシーバのない def・alias・undef が変えるクラス
    def definee(n)
      up = n
      while (up = @parent[up])
        case up
        when Prism::ClassNode, Prism::ModuleNode then return known_space(up)
        when Prism::SingletonClassNode
          k = opened_space(up)
          return k && k.singleton_class
        when Prism::BlockNode
          c = @parent[up]
          return nil if maker?(c)
          return named_space(c.receiver, c) if %i[class_eval module_eval].include?(c.name) && c.receiver
          raise GiveUp unless at_once?(up)
        when Prism::LambdaNode, Prism::PreExecutionNode, Prism::PostExecutionNode then raise GiveUp
        end
      end
      Object
    end

    # `class << X` の X の写し
    def opened_space(c)
      return named_space(c.expression, c) unless c.expression.is_a?(Prism::SelfNode)

      at = enclosing(c, Prism::ClassNode, Prism::ModuleNode, Prism::DefNode, Prism::BlockNode)
      raise GiveUp unless at.is_a?(Prism::ClassNode) || at.is_a?(Prism::ModuleNode)

      k = known_space(at)
      k.is_a?(ListValues::Core) ? k.real : k
    end

    # n のところの self になりうるクラス。クラスでないオブジェクトだけなら、空
    def selves(n)
      up = n
      while (up = @parent[up])
        case up
        when Prism::DefNode
          return receivers_of(up)
        when Prism::ClassNode, Prism::ModuleNode then return [known_space(up)]
        when Prism::SingletonClassNode then return [(k = opened_space(up)) && k.singleton_class]
        when Prism::BlockNode
          c = @parent[up]
          return [] if maker?(c)
          return [named_space(c.receiver, c)] if %i[class_eval module_eval].include?(c.name) && c.receiver
          raise GiveUp unless at_once?(up)
        when Prism::LambdaNode, Prism::PreExecutionNode, Prism::PostExecutionNode then raise GiveUp
        end
      end
      [Object]
    end

    # メソッド d の中の self になりうるクラス
    def receivers_of(d)
      k = d.receiver.nil? ? definee(d) : nil
      if d.receiver
        k = d.receiver.is_a?(Prism::SelfNode) ? selves(d).then { |ks| ks.size == 1 ? ks[0] : raise(GiveUp) } : named_space(d.receiver, d)
        raise GiveUp if k.nil? || k.is_a?(ListValues::Core) || k == Object

        k = k.singleton_class
      end
      raise GiveUp if k.nil? || k == Object || k.is_a?(ListValues::Core)
      return [] if k.is_a?(Class) && !k.singleton_class? && !(k <= Module)
      raise GiveUp if k.instance_of?(Module) && !only_mixed_in?(@spaces.key(k))

      @spaces.values.reject { _1.is_a?(ListValues::Core) }.select { |x| x.singleton_class.ancestors.include?(k) }
    end

    # モジュール name が、`module` と、追えた `include`・`extend` のほかに出てこないか
    def only_mixed_in?(name)
      name && !name.include?("::") && @nodes.grep(Prism::ConstantReadNode).select { _1.name.to_s == name }.all? do |c|
        up = @parent[c]
        up.is_a?(Prism::ModuleNode) || (up.is_a?(Prism::ArgumentsNode) && (x = @parent[up]).is_a?(Prism::CallNode) && %i[include extend prepend].include?(x.name) && @seen[x])
      end
    end

    # 組み込みの Array に、ブロックを呼ばないメソッドを定義したとき、それに渡したブロックの中か
    def dropped_block?(n)
      up = n
      while (up = @parent[up])
        c = @parent[up]
        return true if up.is_a?(Prism::BlockNode) && c.is_a?(Prism::CallNode) && c.receiver.is_a?(Prism::ArrayNode) && blockless?(c)
      end
      false
    end

    # 配列リテラルへの呼び出し c が、ブロックを使わない定義に決まるか
    def blockless?(c)
      ds = @nodes.of(Prism::DefNode, Prism::AliasMethodNode).select { |d| (d.is_a?(Prism::DefNode) ? d.name : d.is_a?(Prism::AliasMethodNode) && literal(d.new_name)) == c.name }
      return false unless ds.size == 1 && (at = @parent[@parent[ds[0]]]).is_a?(Prism::ClassNode) && at.constant_path.slice == "Array" && @parent[@parent[at]].is_a?(Prism::ProgramNode) &&
                          at.location.start_offset < c.location.start_offset
      return BLOCKLESS.include?(literal(ds[0].old_name)) && @nodes.grep(Prism::DefNode).none? { |d| d.name == literal(ds[0].old_name) } if ds[0].is_a?(Prism::AliasMethodNode)

      ds[0].receiver.nil? && ds[0].parameters&.block.nil? && descendants(ds[0]).none? { |x| x.is_a?(Prism::YieldNode) || x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) || (x.is_a?(Prism::CallNode) && %i[binding proc lambda eval].include?(x.name)) }
    end
  end
end
