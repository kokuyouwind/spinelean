# frozen_string_literal: true

require_relative "source_rewrite_method_table"

module SourceRewrite
  # `extend Enumerable` したクラスを、その each を呼ぶ値にする（docs/decisions/2026-12-25-packed-procs.md）。
  #
  #   class C                               class C; def self.each; yield 1; end; end
  #     extend Enumerable                   class C__sr_each; include Enumerable
  #     def self.each; yield 1; end           def each; C.each { |x| yield x }; self; end
  #   end                                   end
  #   C.map { |x| x }                       C__sr_each.new.map { |x| x }
  #
  # C を、名前で受け手にするところだけで使うファイルに限る。
  class ClassEnumerablePass < Pass
    include MethodTable

    NAMES = (Enumerable.instance_methods - Object.instance_methods).freeze
    # ブロックをつけると、受け手（クラス）を返すもの
    SELVES = %i[each_entry each_with_index reverse_each each_slice each_cons].freeze
    # クラスの並びや、メソッドの一覧を見せるもの
    HIDDEN = /\b(?:ancestors|singleton_class|included_modules|singleton_methods|methods|respond_to\?|method|public_send|send|__send__|instance_eval|instance_exec|superclass|refine|binding|eval)(?!\w)/n

    private

    def plan
      calls = @nodes.select { |n| n.is_a?(Prism::CallNode) && n.name == :extend && arguments(n).any? { |a| a.slice.delete_prefix("::") == "Enumerable" } }
      return if calls.empty? || code.match?(HIDDEN)

      calls.each { |c| one(c) }
    rescue GiveUp
      @edits.clear
    end

    def one(c)
      k = @parent[@parent[c]]
      raise GiveUp unless arguments(c).size == 1 && (c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode)) && k.is_a?(Prism::ClassNode) && top?(k) && spaces[k.name] && k.constant_path.is_a?(Prism::ConstantReadNode)

      # C を継承したクラスも、同じように使える
      family = @nodes.select { |n| n.is_a?(Prism::ClassNode) && n.superclass&.slice == k.name.to_s }
      raise GiveUp unless family.all? { |d| top?(d) && spaces[d.name] } && @nodes.none? { |n| n.is_a?(Prism::ClassNode) && family.any? { |d| n.superclass&.slice == d.name.to_s } }

      bodies = spaces[k.name].flat_map { body_of(_1) }
      own = functions(bodies)
      raise GiveUp unless own.count { _1.name == :each } == 1
      names = NAMES - own.map(&:name) - mixed(bodies)
      raise GiveUp if @nodes.any? { |n| n.is_a?(Prism::CallNode) && names.include?(n.name) && n.receiver.is_a?(Prism::CallNode) && n.receiver.name == :class }
      @edits[c] = -> { "nil" + blank(c) }
      helper(k.name, own, names, bodies)
      family.map(&:name).uniq.each do |d|
        inside = spaces[d].flat_map { body_of(_1) }
        raise GiveUp if inside.any? { |s| s.is_a?(Prism::CallNode) && s.name == :extend }

        helper(d, functions(inside), names - functions(inside).map(&:name), inside)
      end
    end

    def functions(bodies) = bodies.grep(Prism::DefNode).select { |d| d.receiver.is_a?(Prism::SelfNode) }

    # 名前 k のクラスを受け手にした、Enumerable のメソッドの呼び出しを、each だけを持つ値の呼び出しにする
    def helper(k, own, names, bodies)
      own.select { _1.name == :each }.each { |d| raise GiveUp unless one_value?(d) }
      name = "#{k}__sr_each"
      uses = @nodes.select { |n| n.is_a?(Prism::ConstantReadNode) && n.name == k && !(space?(@parent[n]) && (@parent[n].constant_path.equal?(n) || @parent[n].superclass.equal?(n))) }
      calls = uses.filter_map do |u|
        up = @parent[u]
        raise GiveUp unless up.is_a?(Prism::CallNode) && up.receiver.equal?(u) && !up.safe_navigation?

        if %i[is_a? kind_of?].include?(up.name) && arguments(up)[0]&.slice == "Enumerable"
          raise GiveUp if @nodes.any? { |d| d.is_a?(Prism::DefNode) && d.name == up.name }

          @edits[up] = -> { "true" }
          nil
        elsif names.include?(up.name) then up
        end
      end
      # クラスの関数の中の、受け手のない呼び出し
      bare = own.flat_map { |d| descendants(d).select { |n| n.is_a?(Prism::CallNode) && names.include?(n.name) && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) } }
      raise GiveUp if (calls + bare).any? { |n| SELVES.include?(n.name) && n.block && !unused?(n) }
      # 継承したクラスから呼ぶと、self は継承したクラス
      raise GiveUp if bare.any? && @nodes.any? { |n| n.is_a?(Prism::ClassNode) && n.superclass&.slice == k.to_s }
      raise GiveUp if own.any? { |d| descendants(d).any? { |n| n.is_a?(Prism::SelfNode) && !n.equal?(d.receiver) && !(@parent[n].is_a?(Prism::CallNode) && @parent[n].receiver.equal?(n)) } }
      raise GiveUp if bodies.any? { |s| !s.is_a?(Prism::DefNode) && descendants(s).any? { |n| n.is_a?(Prism::CallNode) && n.receiver.nil? && names.include?(n.name) } }

      calls.each { |n| @edits[n.receiver] = -> { "#{name}.new" } }
      bare.each { |n| n.receiver ? @edits[n.receiver] = -> { "#{name}.new" } : @edits[n] = -> { "#{name}.new.".b + inner(n) } }
      last = spaces[k].last
      raise GiveUp if @edits.key?(last) || calls.any? { |n| n.location.start_offset < last.location.end_offset && !enclosing(n, Prism::DefNode) }
      @edits[last] = -> { inner(last) + "; class #{name}; include Enumerable; def each; #{k}.each { |#{PREFIX}x| yield #{PREFIX}x }; self; end; end".b }
    end

    # 値を使わない文か
    def unused?(n)
      up = @parent[n]
      up.is_a?(Prism::StatementsNode) && (!up.body.last.equal?(n) || @parent[up].is_a?(Prism::ProgramNode))
    end

    # each が、いつも1つの値を渡すか
    def one_value?(d)
      return false if d.parameters || descendants(d).any? { |n| n.is_a?(Prism::CallNode) && %i[to_enum enum_for].include?(n.name) }

      descendants(d).grep(Prism::YieldNode).then { |ys| ys.any? && ys.all? { |y| arguments(y).size == 1 && !arguments(y)[0].is_a?(Prism::SplatNode) && !arguments(y)[0].is_a?(Prism::KeywordHashNode) } }
    end

    # このファイルのモジュールを extend して入る名前。Enumerable より先でも後でも、どちらが先に見つかるかは書いた順で決まる
    def mixed(bodies)
      list = bodies.select { |s| s.is_a?(Prism::CallNode) && s.name == :extend && (s.receiver.nil? || s.receiver.is_a?(Prism::SelfNode)) }.flat_map { |s| arguments(s) }
      at = list.index { |a| a.slice.delete_prefix("::") == "Enumerable" }
      list.each_with_index.flat_map do |a, i|
        next [] if i == at

        raise GiveUp unless a.is_a?(Prism::ConstantReadNode) && spaces[a.name]
        made = spaces[a.name].flat_map { body_of(_1) }.grep(Prism::DefNode).map(&:name)
        raise GiveUp if i < at && (made & NAMES).any?

        made
      end
    end
  end
end
