# frozen_string_literal: true

require "prism"
require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_lazy"

module SourceRewrite
  # `o.instance_variables`。クラスごとに、値を入れてある変数の名前を並べるメソッドを足す（docs/decisions/2026-12-25-small-forms.md）。
  #
  #   class C; def initialize; @a = 1; @b = 2; end; end
  #   →  def __sr_ivars(ordered) = [defined?(@a) ? :@a : nil, defined?(@b) ? :@b : nil].compact
  #
  # 並びは値を入れた順なので、文面から順がわかるところ（initialize が必ず順に入れるもの）を先に置く。
  # それで順が決まらない変数が残るファイルでは、値を入れるたびに名前を控える（`@a = v` → `@a = __sr_ivar_put(:@a, v)`。
  # docs/decisions/2026-12-25-marshal-objects.md）。控えられない書き方があれば、順のわからない変数が2つ以上に値が入っていたときに、
  # 意味論の対象外にする。
  class IvarListPass < Pass
    include Prelude
    include DefinedNames

    # 順によらない使い方
    UNORDERED = %i[sort size length count empty? include? any? to_set].freeze
    CHANGES = /\b(?:remove_instance_variable|class_eval|class_exec|module_eval|BasicObject|refine|instance_variable_names|method_added|prepend)\b/n
    BRANCHES = [Prism::IfNode, Prism::UnlessNode, Prism::CaseNode, Prism::CaseMatchNode, Prism::BeginNode, Prism::RescueModifierNode, Prism::AndNode, Prism::OrNode].freeze
    WRITES = [Prism::InstanceVariableWriteNode, Prism::InstanceVariableTargetNode, Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableAndWriteNode, Prism::InstanceVariableOperatorWriteNode].freeze
    # 組み込みの値。このファイルで変数を足していなければ、変数を持たない
    PLAIN = %w[Integer Float String Symbol Array Hash Range TrueClass FalseClass Rational Complex].freeze

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| list?(n) }
      # 名前が実行時に決まり、`send(:instance_variable_set, …)` もあると、ReflectionPass が書き換えないので、入れた変数の名前がわからない
      return if @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |n| named_set?(n) } && @nodes.grep(Prism::CallNode).any? { |n| n.name == :instance_variable_set && !named?(n.arguments&.arguments&.first) }
      return if calls.empty? || helpers_redefined? || code.match?(CHANGES) || defined_names.intersect?(%i[instance_variables frozen? respond_to?])

      # 名前のわからない変数
      return if @nodes.grep(Prism::CallNode).any? { |n| n.receiver.nil? && %i[attr_writer attr_accessor].include?(n.name) && (n.arguments&.arguments || []).any? { |a| !named?(a) && !(a.is_a?(Prism::SplatNode) && a.expression.is_a?(Prism::ArrayNode) && a.expression.elements.all? { named?(_1) }) } }

      @classes = @nodes.grep(Prism::ClassNode).select { |c| plain_class?(c) }
      return if @classes.map(&:name).uniq.size != @classes.size

      calls.select! { |n| own?(n) || (n.receiver && !n.receiver.is_a?(Prism::SelfNode) && ![Prism::ConstantReadNode, Prism::ConstantPathNode].any? { |k| n.receiver.is_a?(k) }) }
      return if calls.empty?

      calls.each { |n| @edits[n] = -> { own?(n) ? "self.#{PREFIX}ivars(#{ordered?(n)})" : "#{PREFIX}ivars_of(#{text(n.receiver)}, #{ordered?(n)})" } }
      track if tracked?(calls)
      @classes.each { |c| add(c) }
      prepend_definitions do
        "def #{PREFIX}ivars_of(o, ordered); #{"return o.#{PREFIX}ivars(ordered) if o.respond_to?(:#{PREFIX}ivars); " if @classes.any?}" \
          "#{"return [] if o.nil? || #{(ValueIvarPass.table?(code) ? PLAIN - ValueIvarPass::KINDS.map(&:to_s) : PLAIN).map { "o.is_a?(#{_1})" }.join(" || ")}; " unless extended_core? || ivars_on_values?}" \
          "#{"if #{ValueIvarPass.kind("o")}; row = #{ValueIvarPass::SLOT}(o); return row.nil? ? [] : row.keys; end; " if ValueIvarPass.table?(code) && struct_bodies.empty?}#{"return [] if o.is_a?(Struct) || o.is_a?(Data); " if struct_bodies.empty? && !ivars_on_values?}#{PREFIX}out_of_model(\"instance_variables of this value\"); end; "
      end
    end

    # インスタンス変数を使う、Struct・Data で作ったクラスの本体（ふつうのクラスは ivars が答える）
    def struct_bodies
      @struct_bodies ||= @nodes.of(Prism::ClassNode, Prism::BlockNode).select { |c| !@classes.include?(c) && descendants(c).any? { |n| n.class.name.include?("InstanceVariable") } && (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::BlockNode) && (up = @parent[c]).is_a?(Prism::CallNode) && up.receiver.is_a?(Prism::ConstantReadNode) && %i[Struct Data].include?(up.receiver.name)) }
    end

    def named?(a) = a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)

    # `:instance_variable_set` を値として書いたもの
    def named_set?(n) = named?(n) && n.unescaped == "instance_variable_set"

    def list?(n) = n.is_a?(Prism::CallNode) && n.name == :instance_variables && n.arguments.nil? && n.block.nil? && !n.safe_navigation? && !heredocs_in?(n)

    def plain_class?(c)
      return false unless c.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.name) && @parent[@parent[c]].is_a?(Prism::ProgramNode)

      c.superclass.nil? || c.superclass.slice == "Object" || (c.superclass.is_a?(Prism::ConstantReadNode) && @nodes.grep(Prism::ClassNode).any? { |k| k.name == c.superclass.name && plain_class?(k) })
    end

    # self が、足したメソッドを持つクラスのオブジェクトか
    def own?(n)
      return false unless n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)

      d = enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode)
      d = enclosing(d, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode) if d.is_a?(Prism::BlockNode) && !code.match?(/\binstance_(?:eval|exec)\b/n)
      d.is_a?(Prism::DefNode) && d.receiver.nil? && @classes.include?(@parent[@parent[d]])
    end

    def ordered?(n)
      up = @parent[n]
      !(up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && UNORDERED.include?(up.name) && up.block.nil?)
    end

    # このファイルに書いてあるインスタンス変数の名前
    def names
      @names ||= @nodes.filter_map { |n|
        case n
        when Prism::InstanceVariableReadNode, *WRITES then n.name
        when Prism::SymbolNode, Prism::StringNode
          s = n.unescaped
          next unless s.valid_encoding?

          s.match?(ReflectionPass::IVAR) ? s.to_sym : (accessor?(n) && s.match?(/\A[A-Za-z_]\w*\z/) ? :"@#{s}" : nil)
        end
      }.reject { _1.start_with?("@#{PREFIX}") }.uniq
    end

    # `attr_accessor :a`・`attr_accessor(*%i[a b])` の名前。変数の名前を計算して値を入れるファイルでは、`attr_reader :a` の @a にも入りうる
    def accessor?(n)
      up = @parent[n]
      up = @parent[up] while [Prism::ArgumentsNode, Prism::SplatNode, Prism::ArrayNode].any? { up.is_a?(_1) }
      up.is_a?(Prism::CallNode) && (%i[attr_writer attr_accessor].include?(up.name) || %i[attr attr_reader].include?(up.name) && computed_set?)
    end

    def computed_set?
      return @computed_set unless @computed_set.nil?

      @computed_set = @nodes.grep(Prism::CallNode).any? { |c| c.name == :instance_variable_set && !named?(c.arguments&.arguments&.first) }
    end

    def add(c)
      return note(c) if @tracked

      first = allocated? ? [] : sequence(c)[0]
      rest = names - first
      at = (c.superclass || c.constant_path).location.end_offset
      ask = ->(v) { "defined?(#{v}) ? :#{v} : nil" }
      body = "[#{first.map(&ask).join(", ")}].compact"
      if rest.any?
        body = "xs = [#{rest.map(&ask).join(", ")}].compact; #{PREFIX}out_of_model(\"the order of instance_variables\") if ordered && xs.size > 1; #{body} + xs"
      end
      @edits[c] = -> { render(c.location.start_offset, at, c.compact_child_nodes) + "; def #{PREFIX}ivars(ordered); #{body}; end;".b + render(at, c.location.end_offset, c.compact_child_nodes) }
    end

    PUT = "#{PREFIX}ivar_put"
    ORDER = "@#{PREFIX}ivar_order"

    # 値を入れた順を控えるか。文面から順がわかるファイルと、控えられない書き方のあるファイルは、控えない
    def tracked?(calls)
      return false if calls.none? { |n| ordered?(n) } || @classes.all? { |c| (names - (allocated? ? [] : sequence(c)[0])).size < 2 }
      return false if code.match?(/\b(?:instance_eval|instance_exec|define_method|eval|binding|protected|undef)\b/n) || reopened_write?

      writes = @nodes.select { |n| own_write?(n) }
      attrs = @nodes.grep(Prism::CallNode).select { |n| attr?(n) }
      # 代入のメソッドを def で書くと、`o.a += 1` などは読めなくなる。受け手が変数のものは、分けて書ける
      names = attrs.flat_map { |n| n.arguments&.arguments || [] }.grep(Prism::SymbolNode).map(&:unescaped)
      return false if @nodes.any? { |n| compound?(n) && names.include?(n.read_name.to_s) && !(n.receiver.is_a?(Prism::LocalVariableReadNode) && n.is_a?(Prism::CallOperatorWriteNode) && !n.safe_navigation? && !heredocs_in?(n)) }

      writes.all? { |n| write?(n) } && attrs.all? { |n| (@parent[n].is_a?(Prism::StatementsNode)) && (n.arguments&.arguments || []).all? { |a| a.is_a?(Prism::SymbolNode) } }
    end

    # 組み込みのクラス（Object など）を開き直したところで値を入れるか
    def reopened_write?
      @nodes.any? { |n| WRITES.any? { |k| n.is_a?(k) } && (c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)).is_a?(Prism::ClassNode) && !@classes.include?(c) } ||
        @nodes.grep(Prism::CallNode).any? { |n| %i[attr_writer attr_accessor].include?(n.name) && (c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)).is_a?(Prism::ClassNode) && !@classes.include?(c) }
    end

    def compound?(n) = [Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode].any? { n.is_a?(_1) }

    # このクラスのオブジェクトの変数に値を入れるところ（クラス自身や main の変数でないもの）
    def own_write?(n)
      return false if WRITES.none? { n.is_a?(_1) } || n.name.start_with?("@#{PREFIX}")

      d = enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)
      return false unless d.is_a?(Prism::DefNode) && d.receiver.nil?

      c = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)
      c.is_a?(Prism::ModuleNode) || @classes.include?(c)
    end

    def write?(n)
      return false if enclosing(n, Prism::ClassNode, Prism::ModuleNode).is_a?(Prism::ModuleNode) || heredocs_in?(n)
      return true unless n.is_a?(Prism::InstanceVariableTargetNode)

      up = @parent[n]
      up.is_a?(Prism::MultiWriteNode) && [*up.lefts, *up.rights].include?(n) && @parent[up].is_a?(Prism::StatementsNode) && (still?(up.value) || !@parent[up].body.last.equal?(up) || enclosing(up, Prism::DefNode).name == :initialize)
    end

    # 値を入れる前に控えても同じ右辺（変数を読むだけ）か
    def still?(n) = descendants(n).all? { |x| x.is_a?(Prism::ArrayNode) || x.class.name.match?(/::(?:LocalVariableRead|InstanceVariableRead|Integer|Float|Nil|True|False|Symbol|String)Node\z/) }

    def attr?(n) = n.is_a?(Prism::CallNode) && n.receiver.nil? && %i[attr_writer attr_accessor].include?(n.name) && @classes.include?(enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode))

    def track
      @tracked = true
      names = @nodes.grep(Prism::CallNode).select { |n| attr?(n) }.flat_map { |n| (n.arguments&.arguments || []).map(&:unescaped) }
      @nodes.each do |n|
        if compound?(n) && names.include?(n.read_name.to_s)
          o = n.receiver.slice
          @edits[n] = -> { "(#{o}.#{n.write_name} #{o}.#{n.read_name} #{n.binary_operator} (#{text(n.value)}))" }
        elsif attr?(n)
          @edits[n] = -> { "#{"attr_reader #{(n.arguments&.arguments || []).map(&:slice).join(", ")}; " if n.name == :attr_accessor}#{(n.arguments&.arguments || []).map { |a| "def #{a.unescaped}=(x); @#{a.unescaped} = #{PUT}(:@#{a.unescaped}, x); end" }.join("; ")}" }
        elsif n.is_a?(Prism::MultiWriteNode) && (own = [*n.lefts, *n.rights].select { own_write?(_1) }).any?
          notes = own.map { |v| "#{PUT}(:#{v.name}, nil)" }
          @edits[n] = -> { (still?(n.value) ? [*notes, inner(n)] : [inner(n), *notes]).join("; ") }
        elsif own_write?(n) && n.respond_to?(:value)
          bare = n.value.is_a?(Prism::ArrayNode) && n.value.opening_loc.nil?
          @edits[n] = -> { "#{n.name} #{n.is_a?(Prism::InstanceVariableWriteNode) ? "=" : n.slice[/\A#{Regexp.escape(n.name.to_s)}\s*(\S+?=)/, 1]} #{PUT}(:#{n.name}, #{bare ? "[#{text(n.value)}]" : n.value.is_a?(Prism::RescueModifierNode) ? "(#{text(n.value)})" : text(n.value)})" }
        end
      end
    end

    # 控えた順に並べる。控えた後に凍結の例外で値が入らなかった名前は除く
    def note(c)
      return if c.superclass && c.superclass.slice != "Object"

      at = (c.superclass || c.constant_path).location.end_offset
      set = names.map { "defined?(#{_1}) ? :#{_1} : nil" }.join(", ")
      # 凍結したオブジェクトの例外の文面には、足した変数の名前も並んでしまう
      body = "def #{PUT}(n, x); return x if frozen?; #{ORDER} = [] if #{ORDER}.nil?; #{ORDER} += [n] unless #{ORDER}.include?(n); x; end; " \
             "def #{PREFIX}ivars(ordered); xs = [#{set}].compact; ordered && xs.size > 1 ? #{ORDER}.select { |n| xs.include?(n) } : xs; end;"
      @edits[c] = -> { render(c.location.start_offset, at, c.compact_child_nodes) + "; #{body}".b + render(at, c.location.end_offset, c.compact_child_nodes) }
    end

    # initialize を通らずにオブジェクトを作りうるか
    def allocated? = code.match?(/\b(?:(?:#{PREFIX})?allocate|Marshal)\b/n)

    # c の initialize が値を入れる順の、わかるところまでと、最後までわかったか
    def sequence(c)
      d = @nodes.reverse.find { |n| n.is_a?(Prism::DefNode) && n.name == :initialize && n.receiver.nil? && @parent[@parent[n]].equal?(c) }
      return [[], false] if descendants(c).any? { |n| n.is_a?(Prism::CallNode) && n.receiver.nil? && n.name == :include } && @nodes.grep(Prism::DefNode).any? { |n| n.name == :initialize && enclosing(n, Prism::ModuleNode) }
      return above(c) if d.nil?

      out = []
      done = d.body.nil? || walk(d.body, out, c, false)
      [out.uniq, done]
    end

    def above(c)
      up = c.superclass && @classes.find { _1.name == c.superclass.slice.to_sym }
      up ? sequence(up) : [[], true]
    end

    # 評価する順に n をたどる。順がわからなくなったら false
    def walk(n, out, c, maybe)
      case n
      when Prism::DefNode, Prism::ClassNode, Prism::ModuleNode then return true
      when Prism::ReturnNode, Prism::RedoNode, Prism::RetryNode then return false
      when Prism::BlockNode, Prism::LambdaNode, Prism::WhileNode, Prism::UntilNode, Prism::ForNode
        # 何度も、または後で動く
        return descendants(n).all? { |x| WRITES.none? { x.is_a?(_1) } && !x.is_a?(Prism::SuperNode) && !x.is_a?(Prism::ForwardingSuperNode) && !(x.is_a?(Prism::CallNode) && unknown_call?(x)) }
      when Prism::SuperNode, Prism::ForwardingSuperNode
        return false if maybe || !n.compact_child_nodes.all? { walk(_1, out, c, maybe) }

        more, done = above(c)
        out.concat(more)
        return done
      when Prism::MultiWriteNode
        return walk(n.value, out, c, maybe) && [*n.lefts, *n.rest, *n.rights].all? { walk(_1, out, c, maybe) }
      when Prism::CallNode
        return false if unknown_call?(n)
      when Prism::YieldNode then return false if n.arguments&.arguments&.any? { |a| descendants(a).any?(Prism::SelfNode) }
      end
      maybe ||= BRANCHES.any? { n.is_a?(_1) }
      return false unless n.compact_child_nodes.all? { walk(_1, out, c, maybe) }
      return true unless WRITES.any? { n.is_a?(_1) }
      return true if out.include?(n.name)
      return false if maybe && writes(n.name) > 1

      out << n.name
      true
    end

    # self に値を入れうる、中身を見ていない呼び出しか
    def unknown_call?(n)
      return true if n.arguments&.arguments&.any? { |a| descendants(a).any?(Prism::SelfNode) } || %i[instance_eval instance_exec instance_variable_set binding eval].include?(n.name)
      return false unless n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)

      n.receiver || @nodes.grep(Prism::DefNode).any? { |d| d.name == n.name } || %i[send __send__ public_send method].include?(n.name) || n.name.end_with?("=")
    end

    # 名前 v の変数に値を入れうるところの数
    def writes(v)
      @nodes.count { |n| (WRITES.any? { n.is_a?(_1) } && n.name == v) || ((n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && (n.unescaped == v.to_s || (accessor?(n) && "@#{n.unescaped}" == v.to_s))) }
    end
  end
end
