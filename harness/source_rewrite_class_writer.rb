# frozen_string_literal: true

module SourceRewrite
  # クラス・モジュール自身の代入のメソッド `def self.x=(v)` を、ふつうの名前のメソッドにする
  # （docs/decisions/2026-12-24-own-operators.md）。
  #
  #   def self.x=(v); @x = v.to_s; end      def self.__sr_set_x(v); @x = v.to_s; end
  #   C.x = 3                               C.__sr_set_x(3)
  #   p(C.x = 3)                            p((__sr_1 = 3; C.__sr_set_x(__sr_1); __sr_1))
  #   k.x = 3                               __sr_write_x(k, 3)
  #
  # `C.x = 3` の値は、メソッドの返す値でなく右辺の値。受け手がクラスかオブジェクトか文面からわからないところは、
  # 関数 `__sr_write_x` が、`x=` を持つクラスかどうかで呼び分ける。
  class ClassWriterPass < Pass
    NAME = /\A[A-Za-z_]\w*=\z/
    WRITES = [Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode].freeze
    # 代入のメソッドの名前や、クラスとクラスのつながりを、文面に出ない形で使うもの
    HIDDEN = /\b(?:method_missing|define_method|define_singleton_method|method_added|singleton_method_added|singleton_methods?|methods|public_methods|instance_methods|public_instance_methods|instance_method|method_defined\?|singleton_class|class_eval|module_eval|class_exec|module_exec|undef_method|remove_method|undef|refine|prepend|const_set|TracePoint|set_trace_func|caller|caller_locations|backtrace|__method__|__callee__)\b|\b(?:Class|Module)\.new\b/n
    # ブロックを、ほかの self で動かすもの
    EVALS = /\b(?:instance_exec|instance_eval)\b/n

    private

    def plan
      @spaces = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |n| n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode) }
      # モジュールに書いた `def x=` は、extend したクラスのメソッドになる
      @extended = @nodes.grep(Prism::CallNode).select { _1.name == :extend }
      defs = @nodes.grep(Prism::DefNode).select { |d| NAME.match?(d.name) && (class_level?(d) || d.receiver.nil? && extended?(space_of(d))) }
      return if defs.empty? || code.match?(HIDDEN) || helpers_redefined?

      owners = defs.group_by(&:name)
      owners.each { |name, ds| plan_name(name, ds) }
    end

    def plan_name(name, defs)
      kept = @edits.dup
      named = @nodes.of(Prism::SymbolNode, Prism::StringNode).select { |n| (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && n.unescaped.b == name.to_s.b }
      raise GiveUp unless defs.all? { |d| one_argument?(d) && known_place?(d) && @nodes.grep(Prism::CallNode).none? { |a| attribute?(a, name) && space_of(a).equal?(space_of(d)) && extended?(space_of(a)) } }

      # `class << self` の attr_accessor と def の両方があると、どちらの `x=` かは、呼ぶときまで決まらない
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |a| attribute?(a, name) && enclosing(a, Prism::SingletonClassNode) }

      @owners = classes(defs)
      # `x=` を def で書いた、オブジェクトのメソッドがあるか
      @methods = @nodes.grep(Prism::DefNode).any? { |n| n.name == name && !defs.include?(n) }
      @instances = @nodes.grep(Prism::CallNode).any? { |n| attribute?(n, name) || (n.is_a?(Prism::CallNode) && record?(n)) } || @methods
      @helpers = {}
      named.each { |s| send_writer(@parent[@parent[s]], s, name) }
      defs.each { |d| rename(d, name) }
      @nodes.each { |n| write(n, name) if written(n) == name }
      place_helper(name) if @helpers.any?
    rescue GiveUp
      @edits = kept
    end

    def class_level?(d) = d.receiver.is_a?(Prism::SelfNode) || (d.receiver.nil? && enclosing(d, Prism::SingletonClassNode, Prism::ClassNode, Prism::ModuleNode).is_a?(Prism::SingletonClassNode))

    def space_of(n) = enclosing(n, Prism::ClassNode, Prism::ModuleNode)

    # `extend M` の書いてあるモジュール
    def extended?(m)
      m.is_a?(Prism::ModuleNode) && @extended.any? { |c| c.arguments&.arguments.to_a.any? { |a| (a.is_a?(Prism::ConstantReadNode) || a.is_a?(Prism::ConstantPathNode)) && a.name == m.name || (a.is_a?(Prism::SelfNode) && space_of(c).equal?(m)) } }
    end

    def one_argument?(d)
      ps = d.parameters
      ps && ps.requireds.size == 1 && ps.requireds[0].is_a?(Prism::RequiredParameterNode) && ps.compact_child_nodes.size == 1 && !(enclosing(d, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode))
    end

    # 名前の決まったクラスか、クラスだけが extend するモジュールの中か
    def known_place?(d)
      s = space_of(d)
      return false unless s && s.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(s.name)
      return true if class_level?(d)

      # include もするモジュールの `x=` は、オブジェクトのメソッドにもなる
      @nodes.grep(Prism::CallNode).none? { |c| c.name == :include && c.arguments&.arguments.to_a.any? { |a| a.respond_to?(:name) && a.name == s.name } } &&
        users(s).all? { |c| (c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode)) && @parent[@parent[c]].then { |up| up.is_a?(Prism::ClassNode) || up.is_a?(Prism::ModuleNode) } }
    end

    def users(m) = @extended.select { |c| c.arguments&.arguments.to_a.any? { |a| a.respond_to?(:name) && a.name == m.name || a.is_a?(Prism::SelfNode) } }

    # `x=` を持つクラス・モジュールの名前（継承したものも）
    def classes(defs)
      names = defs.flat_map { |d| class_level?(d) ? [space_of(d).name] : users(space_of(d)).map { |c| space_of(c).name } }.uniq
      names.each do |name|
        below = @spaces.select { |c| c.is_a?(Prism::ClassNode) && c.superclass.respond_to?(:name) && c.superclass.name == name }
        names.concat(below.map(&:name) - names)
      end
      raise GiveUp unless names.all? { |x| @spaces.any? { |s| s.name == x && s.constant_path.is_a?(Prism::ConstantReadNode) && @parent[@parent[s]].is_a?(Prism::ProgramNode) } }
      raise GiveUp if @nodes.grep(Prism::ConstantWriteNode).any? { |n| (names.include?(n.name) || (n.value.is_a?(Prism::ConstantReadNode) && names.include?(n.value.name))) }

      names
    end

    # `attr_writer :x`・`attr_accessor :x`
    def attribute?(n, name)
      n.is_a?(Prism::CallNode) && %i[attr_writer attr_accessor].include?(n.name) && n.arguments&.arguments.to_a.any? { |a| !a.is_a?(Prism::SymbolNode) || "#{a.unescaped}=" == name.to_s }
    end

    def record?(n) = n.receiver.is_a?(Prism::ConstantReadNode) && { new: :Struct, define: :Data }[n.name] == n.receiver.name

    def set_name(name) = "#{PREFIX}set_#{name.to_s.delete_suffix("=")}"

    def write_name(name) = "#{PREFIX}write_#{name.to_s.delete_suffix("=")}"

    def call_name(name) = "#{PREFIX}call_#{name.to_s.delete_suffix("=")}"

    def rename(d, name)
      @edits[d] = lambda do
        @src.byteslice(d.location.start_offset, d.name_loc.start_offset - d.location.start_offset) + set_name(name).b +
          render(d.name_loc.end_offset, d.location.end_offset, [d.parameters, d.body].compact)
      end
    end

    # n が書き込む代入のメソッドの名前
    def written(n)
      case n
      when Prism::CallNode then n.name if n.attribute_write? && NAME.match?(n.name)
      when *WRITES then n.write_name
      when Prism::CallTargetNode then n.name
      end
    end

    def write(n, name)
      kind = kind_of(n.receiver)
      return if kind == :object
      raise GiveUp if n.is_a?(Prism::CallTargetNode) || n.safe_navigation? || heredocs_in?(n)

      @helpers[:write] = true if kind == :unknown
      if n.is_a?(Prism::CallNode)
        value = n.arguments.arguments
        raise GiveUp if value.size != 1 || value[0].is_a?(Prism::SplatNode)

        t = temp if used?(n)
        @edits[n] = lambda do
          r, v = text(n.receiver), text(value[0])
          next "#{write_name(name)}(#{r}, #{v})" if kind == :unknown
          next "#{r}.#{set_name(name)}(#{v})" unless used?(n)

          "(#{t} = #{v}; #{r}.#{set_name(name)}(#{t}); #{t})"
        end
      else
        # 受け手は、読むときと書くときの2回評価する
        raise GiveUp unless read_only?(n.receiver) || kind == :class

        t = temp
        # 読むメソッドや右辺が受け手の変数を変えうるので、受け手を先に覚える
        held = temp unless kind == :class || constant?(n.receiver)
        @edits[n] = lambda do
          v = text(n.value)
          r = held || text(n.receiver)
          first = "#{held} = #{text(n.receiver)}; " if held
          put = kind == :unknown ? "#{write_name(name)}(#{r}, #{t})" : "#{r}.#{set_name(name)}(#{t})"
          case n
          when Prism::CallOrWriteNode then "(#{first}#{r}.#{n.read_name} || (#{t} = (#{v}); #{put}; #{t}))"
          when Prism::CallAndWriteNode then "(#{first}#{r}.#{n.read_name} && (#{t} = (#{v}); #{put}; #{t}))"
          else "(#{first}#{t} = #{r}.#{n.read_name} #{n.binary_operator} (#{v}); #{put}; #{t})"
          end
        end
      end
    end

    # `k.send(:x=, v)`。値はメソッドの返す値なので、`x=` がどれもクラスのメソッドか、右辺を返す attr_writer・attr_accessor のときだけ
    def send_writer(n, s, name)
      raise GiveUp unless n.is_a?(Prism::CallNode) && %i[send __send__ public_send].include?(n.name) && n.receiver && n.block.nil? && !n.safe_navigation?
      raise GiveUp unless n.arguments.arguments.size == 2 && n.arguments.arguments[0].equal?(s) && !heredocs_in?(n)

      value = n.arguments.arguments[1]
      raise GiveUp if value.is_a?(Prism::SplatNode) || value.is_a?(Prism::KeywordHashNode)

      kind = kind_of(n.receiver)
      raise GiveUp if kind == :object || kind == :unknown && @methods
      return @edits[n] = -> { "#{text(n.receiver)}.#{set_name(name)}(#{text(value)})" } if kind == :class

      @helpers[:call] = true
      @edits[n] = -> { "#{call_name(name)}(#{text(n.receiver)}, #{text(value)})" }
    end

    # 受け手 r が、`x=` を持つクラスか（:class）、オブジェクトか（:object）、文面からわからないか（:unknown）
    def kind_of(r)
      case r
      when Prism::ConstantReadNode
        return :class if @owners.include?(r.name)

        # 値の入った定数
        @nodes.grep(Prism::ConstantWriteNode).any? { |n| n.name == r.name } ? :unknown : raise(GiveUp)
      when Prism::SelfNode then self_kind(r)
      when Prism::CallNode
        return :object if r.name == :new && r.receiver.is_a?(Prism::ConstantReadNode)

        own = r.name == :class && r.receiver.is_a?(Prism::SelfNode) && r.arguments.nil? && self_kind(r.receiver) == :object
        own && @owners.include?(space_of(r).name) ? :class : :unknown
      else :unknown
      end
    end

    def self_kind(r)
      return :unknown if code.match?(EVALS) && enclosing(r, Prism::BlockNode, Prism::LambdaNode)

      d = enclosing(r, Prism::DefNode)
      s = space_of(r)
      return :unknown if s.nil?
      if d.nil? || class_level?(d) || (d.receiver.nil? && extended?(s))
        # モジュールの関数の self は、extend したクラス。`x=` を持たないクラスでは NoMethodError になる
        from = d.nil? || class_level?(d) ? [s.name] : users(s).map { |c| space_of(c)&.name }
        raise GiveUp unless (from - @owners).empty?

        return :class
      end
      raise GiveUp unless d.receiver.nil?

      # クラスの def の self は、そのクラスのオブジェクト
      s.is_a?(Prism::ClassNode) ? :object : :unknown
    end

    # 値が使われうるか
    def used?(n)
      up = @parent[n]
      !(up.is_a?(Prism::StatementsNode) && (!up.body.last.equal?(n) || @parent[up].is_a?(Prism::ProgramNode) || @parent[up].is_a?(Prism::ClassNode)))
    end

    # 呼び分ける関数は、`x=` を持つクラスがそろったところに置く。その前に何か動くなら、クラスの定義が終わるたびに定義し直す
    def place_helper(name)
      owners = @owners.map { |c| @spaces.select { |s| s.name == c }.min_by { _1.location.start_offset } }.sort_by { _1.location.start_offset }
      return after(owners.last, helper_text(name, @owners)) if defines_only?(owners.last)

      raise GiveUp if hooks? || !owners.all? { |o| quiet?(o) }

      top = @root.statements.body.find { |s| !(s.is_a?(Prism::CallNode) && s.name == :require) }
      owners.each_with_index { |o, i| after(o, helper_text(name, owners.first(i + 1).map(&:name))) }
      before = @edits[top] || -> { inner(top) }
      # helper_text は、次の名前を調べるときに変わるものを見る
      words = helper_text(name, [])
      @edits[top] = -> { "#{words}; ".b + instance_exec(&before) }
    end

    def after(stmt, words)
      before = @edits[stmt] || -> { inner(stmt) }
      @edits[stmt] = -> { instance_exec(&before) + "; #{words}".b }
    end

    def helper_text(name, owners)
      mine = owners.map { |c| "#{c}.equal?(r)" }.join(" || ")
      other = @instances ? "(r.#{name.to_s.delete_suffix("=")} = v)" : "#{PREFIX}out_of_model(\"an assignment to an object without #{name}\")"
      put = "#{"#{mine} ? r.#{set_name(name)}(v) : " unless owners.empty?}#{other}"
      [("def #{write_name(name)}(r, v); #{put}; v; end" if @helpers[:write]), ("def #{call_name(name)}(r, v) = #{put}" if @helpers[:call])].compact.join("; ")
    end
  end
end
