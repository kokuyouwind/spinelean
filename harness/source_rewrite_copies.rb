# frozen_string_literal: true

require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_method_table"
require_relative "source_rewrite_own_new"

module SourceRewrite
  # ふつうのクラスと Struct のオブジェクトの `dup`・`clone` と、`initialize_copy`・`initialize_dup`・`initialize_clone`
  # （docs/decisions/2026-12-24-object-copies.md）。意味論の `dup` は、組み込みのクラスの値だけを写す。
  #
  #   class C                                    class C; def __sr_iv_a(v) = @a = v
  #     def initialize(a) = @a = a                 def __sr_copy_dup; t = self.class.allocate; t.__sr_iv_a(@a) if defined?(@a); t.__sr_init_copy(self); t; end
  #     def initialize_copy(o) = @a = o.a.dup      def __sr_init_copy(o) = @a = __sr_dup_of(o.a)
  #   end                                        end
  #   x.dup                                      __sr_dup_of(x)
  #
  # `initialize` を動かさずに作る `self.class.allocate` は、OwnNewPass が読める形にする。読める形にならなければ、何も書き換えない。
  # 意味論は、ふつうのクラスの `dup` を読んでから対象外で止まるので、そのままで読めるファイルにも使う（`SourceRewrite.fill`）。
  class CopyPass < Pass
    include MethodTable
    include Prelude

    COPIES = %i[dup clone].freeze
    HOOKS = { initialize_copy: "#{PREFIX}init_copy", initialize_dup: "#{PREFIX}init_dup", initialize_clone: "#{PREFIX}init_clone" }.freeze
    HOOK_NAMES = HOOKS.keys.map(&:to_s).freeze
    # `clone(freeze: f)` の f が真偽値でないときの例外
    FREEZE_CHECK = "raise(ArgumentError, \"unexpected value for freeze: \#{f.class}\") unless f.nil? || f == true || f == false; ".freeze
    # 自分で定義した dup・clone の新しい名前
    OWN = COPIES.to_h { [_1, "#{PREFIX}own_#{_1}"] }.freeze
    BASE = COPIES.to_h { [_1, "#{PREFIX}copy_#{_1}"] }.freeze
    OF = COPIES.to_h { [_1, "#{PREFIX}#{_1}_of"] }.freeze
    SET = "#{PREFIX}iv_"
    # 写すものが、インスタンス変数と凍結のほかにもありうるか、変数の並びが見えるもの
    SEEN = /\b(?:extend|singleton_class|define_singleton_method|instance_variables|remove_instance_variable|instance_eval|class_eval|instance_exec|Module\.new|Class\.new|Marshal|Delegator|SimpleDelegator|DelegateClass|refine|using|prepend)(?!\w)|class\s*<<(?!\s*self\b)|\bdef (?!self\b)\w+\./n
    NIL_LIKE = %w[NilClass TrueClass FalseClass Numeric Symbol].freeze
    # 同じオブジェクトかどうかを尋ねなければ、写しがもとの値と同じに見えるもの
    # （文面にあるときだけ書く。Proc という字があると、YieldPass がブロックの受け取り方を見分けられなくなる）
    ALIKE = { "Proc" => /\b(?:lambda|proc|Proc)\b|->/n, "Range" => /\.\.|\bRange\b/n }.freeze
    ASKED = /\bequal\?|\bobject_id\b|\b__id__\b|\bcompare_by_identity\b|\bfrozen\?|\bfreeze\b|\binstance_variable_/n

    # `allocate` は、ここで OwnNewPass に渡す。読める形にならないなら、書き換える前に戻す
    def run
      out = super
      return out if out.b == @src || !out.include?(".allocate")

      after = OwnNewPass.new(out, Prism.parse(out).value, @counter).run
      after.match?(/\bself\.class\.allocate\b/) ? @src.dup.force_encoding(@enc) : after
    end

    private

    def plan
      @sites = @nodes.select { |n| site?(n) }
      @sends = @nodes.grep(Prism::CallNode).select { |n| %i[send __send__].include?(n.name) && n.receiver && !n.safe_navigation? && n.block.nil? && arguments(n).size == 2 && %w[initialize_copy].include?(names_of(arguments(n).first(1))&.first.to_s) }
      @symbols = @nodes.grep(Prism::BlockArgumentNode).select { |n| n.expression.is_a?(Prism::SymbolNode) && %w[dup clone].include?(n.expression.unescaped) }
      @hooks = @nodes.grep(Prism::DefNode).select { |n| HOOKS.key?(n.name) }
      @owns = @nodes.grep(Prism::DefNode).select { |n| COPIES.include?(n.name) && !same_as_core?(n) }
      return if [@sites, @sends, @symbols, @hooks, @owns].all?(&:empty?)
      return if @nodes.any? { |n| space?(n) && CORE_NAMES.include?(n.name) && !(n.name == :Object && body_of(n).any? && body_of(n).all? { same_as_core?(_1) }) }

      raise GiveUp if (@hooks + @owns).any? { |d| !family_def?(d) } || named?
      # 組み込みの dup は、自作の allocate を呼ばない
      # 写しを凍らせるときに、クラスが定義した freeze・frozen? を呼んでしまう。CRuby は呼ばない
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |n| (n.name == :allocate || (%i[freeze frozen?].include?(n.name) && code.match?(/\bclone\b/n))) }
      raise GiveUp if code.match?(SEEN) || code.include?("#{PREFIX}init_")
      # 名前が実行時に決まる呼び出しは、元の名前で dup・clone を呼びうる
      raise GiveUp if (@hooks + @owns).any? && @nodes.grep(Prism::CallNode).any? { |n| %i[send __send__ public_send].include?(n.name) && names_of(arguments(n).first(1)).nil? }

      @plain = spaces.keys.select { plain?(_1) }
      # 写し方を決める def がなければ、ふつうのクラスと Struct の写しは意味論が作る
      @own_copies = [@hooks, @owns, @sends].any?(&:any?) || @sites.any? { |s| s.receiver.nil? || arguments(s).any? } ||
                    @nodes.grep(Prism::ClassNode).any? { |c| c.superclass&.slice&.include?(PREFIX) }
      @roots = @own_copies ? @plain.select { |k| line(k).size == 1 } : []
      raise GiveUp if (@hooks + @owns).any? { |d| !@plain.include?(@parent[@parent[d]].name) }
      # 写すクラスがなければ、`dup` がそのものを返す値がありうるときだけ書き換える
      return if (!@own_copies || @plain.empty? && records.empty?) && (@sites.none? { maybe_nil?(_1) } || !code.match?(/\bnil\b/n) && ALIKE.each_value.none? { |re| code.match?(re) })

      @nodes.grep(Prism::ClassNode).each { |n| @edits[n] = -> { "nil#{blank(n)}" } if n.name == :Object }
      @fresh = code.match?(/\bfreeze\b|\bfrozen\?/n)
      (@hooks + @owns).each { rename_def(_1) }
      @sites.each { site(_1) }
      @symbols.each { symbol(_1) }
      @sends.each { |n| sent(n) }
      @roots.each { |k| open_body(spaces[k][0], root_defs(k)) } if @own_copies
      prepend_definitions { @used.uniq.map { helper(_1) }.join(" ") } if @used
    end

    # `class Object; def dup = super; end`。元の dup と同じに動く
    def same_as_core?(d)
      c = @parent[@parent[d]]
      d.is_a?(Prism::DefNode) && COPIES.include?(d.name) && d.receiver.nil? && c.is_a?(Prism::ClassNode) && c.name == :Object && top?(c) && d.parameters.nil? &&
        d.body.is_a?(Prism::StatementsNode) && d.body.body.size == 1 && d.body.body[0].is_a?(Prism::ForwardingSuperNode) && d.body.body[0].block.nil?
    end

    def called(n) = n.is_a?(Prism::CallNode) && COPIES.include?(n.name) ? n.name : nil

    # 引数のない dup・clone か、`clone(freeze: f)`
    def site?(n)
      return false unless called(n) && n.block.nil? && !n.variable_call? || called(n) && n.receiver.nil? && n.arguments.nil? && n.block.nil?
      return false if n.receiver.is_a?(Prism::ConstantReadNode) && (spaces[n.receiver.name] || CORE_NAMES.include?(n.receiver.name) || n.receiver.name == :ENV) || value?(n.receiver)

      as = arguments(n)
      as.empty? || n.name == :clone && as.size == 1 && freeze_of(as[0])
    end

    def freeze_of(a)
      return nil unless a.is_a?(Prism::KeywordHashNode) && a.elements.size == 1 && (e = a.elements[0]).is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && e.key.unescaped == "freeze"

      e.value.is_a?(Prism::ImplicitNode) ? e.value.value : e.value
    end

    # 組み込みのクラスの値だと、書き方からわかるもの
    def value?(r)
      # `x = x` のように、変数の値が自分に戻るもの
      asking = (@asking ||= {}.compare_by_identity)
      return false if r.nil? || asking[r]

      asking[r] = true
      known_value?(r)
    ensure
      asking&.delete(r)
    end

    def known_value?(r)
      case r
      when Prism::StringNode, Prism::InterpolatedStringNode, Prism::ArrayNode, Prism::HashNode, Prism::SymbolNode, Prism::IntegerNode, Prism::FloatNode, Prism::RegularExpressionNode then true
      when Prism::RangeNode, Prism::LambdaNode then code.match?(ASKED)
      when Prism::ParenthesesNode then r.body.is_a?(Prism::StatementsNode) && r.body.body.size == 1 && value?(r.body.body[0])
      when Prism::CallNode then %i[to_s to_a to_h inspect].include?(r.name) && @nodes.grep(Prism::DefNode).none? { |d| d.name == r.name } || %i[+@ -@].include?(r.name) && value?(r.receiver) ||
        r.name == :new && r.receiver.is_a?(Prism::ConstantReadNode) && !spaces[r.receiver.name] && CORE_NAMES.include?(r.receiver.name)
      when Prism::LocalVariableReadNode then (@valued ||= {})[r.name] || (bs = bindings(r)).to_a.any? && bs.all? { |b| b.is_a?(Prism::LocalVariableWriteNode) && value?(b.value) }
      when Prism::InstanceVariableReadNode, Prism::GlobalVariableReadNode
        ws = @nodes.select { |w| w.class.name.match?(/VariableWrite|VariableTarget|VariableOperatorWrite|VariableOrWrite|VariableAndWrite/) && w.respond_to?(:name) && w.name == r.name }
        ws.any? && ws.all? { |w| w.respond_to?(:value) && w.class.name.match?(/VariableWriteNode/) && value?(w.value) } && !code.match?(/\b(?:attr_writer|attr_accessor|instance_variable_set)\b/n)
      else false
      end
    end

    def maybe_nil?(n) = !n.receiver.nil? && !value?(n.receiver)

    # 名前の値から dup・clone・initialize_copy を呼ぶか、聞くか
    def named?
      return true if @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |n| (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && HOOK_NAMES.include?(n.unescaped) && !told?(n) }
      return false if @owns.empty?

      @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |n| (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && %w[dup clone].include?(n.unescaped) && !@parent[n].is_a?(Prism::BlockArgumentNode) } ||
        @nodes.any? { |n| called(n) && !site?(n) && !value?(n.receiver) }
    end

    # 上の send か、RespondPass が元の名前の表で答えるようにした `respond_to?`
    def told?(n)
      c = @parent[@parent[n]]
      @sends.any? { _1.equal?(c) } || c.is_a?(Prism::CallNode) && c.name.start_with?("#{PREFIX}responds")
    end

    def family_def?(d) = d.receiver.nil? && @parent[@parent[d]].is_a?(Prism::ClassNode) && top?(@parent[@parent[d]])

    # 上のクラスが全部このファイルの、ふつうのクラスか。特異メソッドのためのクラスは除く
    def plain?(k)
      c = spaces[k][0]
      return false unless c.is_a?(Prism::ClassNode) && k != :Object && !k.to_s.match?(/\AObject#{PREFIX}\d/)

      ups(k).all? { |u| spaces[u] || %i[Object Comparable Enumerable Kernel].include?(u) } && line(k).all? { |u| spaces[u].filter_map { _1.superclass if _1.is_a?(Prism::ClassNode) }.all? { |s| s.is_a?(Prism::ConstantReadNode) && (spaces[s.name] || s.name == :Object) } }
    end

    def line(k)
      out = [k]
      while (up = spaces[out.last]&.filter_map { _1.is_a?(Prism::ClassNode) && _1.superclass }&.first) && up.is_a?(Prism::ConstantReadNode) && spaces[up.name]
        raise GiveUp if out.include?(up.name)

        out << up.name
      end
      out
    end

    def family(root) = @plain.select { line(_1).last == root }

    def defs_in(ks, name) = (@hooks + @owns).select { |d| d.name == name && ks.include?(@parent[@parent[d]].name) }

    # トップレベルの `S = Struct.new(:a)`・`P = Data.define(:x)` で、作り方を変えていないもの。名前から、メンバーと Struct か
    def records
      @records ||= @nodes.grep(Prism::ConstantWriteNode).select { |n| top_write?(n) && record?(n.value) }.filter_map do |w|
        ms = names_of(arguments(w.value))
        # メンバーの読み出しが、写す関数の使うメソッドを隠す
        raise GiveUp if ms&.any? { |m| %i[dup clone class is_a? frozen? freeze].include?(m) }
        next if ms.nil? || !w.value.block.nil? || @nodes.grep(Prism::ConstantWriteNode).count { |n| n.name == w.name } > 1
        next if @nodes.any? { |n| space?(n) && (n.name == w.name || n.is_a?(Prism::ClassNode) && n.superclass.is_a?(Prism::ConstantReadNode) && n.superclass.name == w.name) }

        [w.name, [ms, w.value.receiver.name == :Struct]]
      end.to_h
    end

    # --- 定義 ---

    def rename_def(d)
      at = d.name_loc
      name = HOOKS[d.name] || OWN[d.name]
      raise GiveUp if OWN[d.name] && d.parameters && !own_keyword? && !denied?(d)
      raise GiveUp if descendants(d).any? { |n| n.is_a?(Prism::CallNode) && n.name == :__method__ || n.is_a?(Prism::YieldNode) }

      # `clone(freeze: nil)` は、ふつうの引数にする
      @edits[d.parameters] = -> { "freeze = nil#{blank(d.parameters)}" } if OWN[d.name] && d.parameters && !denied?(d)
      @edits[d] = -> { @src.byteslice(d.location.start_offset, at.start_offset - d.location.start_offset) + name + render(at.end_offset, d.location.end_offset, d.compact_child_nodes) }
      supers(d)
    end

    # UndefPass が `undef dup` から作った、何を渡しても NoMethodError になる def か
    def denied?(d)
      ps = d.parameters
      return false unless OWN[d.name] && ps && ps.compact_child_nodes == [ps.rest] && (ps.rest.name.nil? || ps.rest.name.start_with?(PREFIX))

      body_of(d).then { |b| b.size == 1 && b[0].is_a?(Prism::CallNode) && b[0].slice.b.start_with?("raise NoMethodError, \"undefined method '#{d.name}' for ") }
    end

    # 自作の clone が、どれも `freeze: nil` だけを受け取るか
    def own_keyword?
      return @own_keyword unless @own_keyword.nil?

      owns = @owns.reject { denied?(_1) }
      ps = owns.select { _1.name == :clone }.map(&:parameters)
      @own_keyword = ps.any? && owns.none? { |d| d.name == :dup && d.parameters } && ps.all? do |q|
        q && q.compact_child_nodes.size == 1 && (k = q.keywords[0]).is_a?(Prism::OptionalKeywordParameterNode) && k.name == :freeze && k.value.is_a?(Prism::NilNode)
      end
    end

    def supers(d)
      k = @parent[@parent[d]].name
      return unless line(k).last == k

      descendants(d).each do |s|
        next unless s.is_a?(Prism::SuperNode) || s.is_a?(Prism::ForwardingSuperNode)
        raise GiveUp unless enclosing(s, Prism::DefNode).equal?(d) && s.block.nil?

        if OWN[d.name]
          raise GiveUp if s.is_a?(Prism::SuperNode) && arguments(s).any?

          # 引数を書かない super は、変数の今の値を渡す
          @edits[s] = -> { "#{BASE[d.name]}(#{own_keyword? && s.is_a?(Prism::ForwardingSuperNode) ? "freeze" : "nil" if d.name == :clone})#{blank(s)}" }
          next
        end
        o = d.parameters&.requireds&.first
        raise GiveUp unless o.is_a?(Prism::RequiredParameterNode)

        as = s.is_a?(Prism::SuperNode) ? arguments(s) : []
        raise GiveUp unless as.size <= 2 && (s.is_a?(Prism::ForwardingSuperNode) || as[0].is_a?(Prism::LocalVariableReadNode) && as[0].name == o.name && (as.size == 1 || d.name == :initialize_clone && freeze_of(as[1])))
        raise GiveUp if as.size == 2 && !freeze_of(as[1]).is_a?(Prism::LocalVariableReadNode)

        # 組み込みの initialize_copy は何もせず、initialize_dup と initialize_clone は initialize_copy を呼ぶ。値はどれも self
        @edits[s] = -> { (d.name == :initialize_copy ? "self" : "(#{HOOKS[:initialize_copy]}(#{o.name}); self)") + blank(s) }
      end
    end

    # vars のうち、値のないままになりうるものがあるか（子のクラスだけが持つものと、initialize が必ず代入するわけではないもの）
    def partly_set?(ks, vars)
      return true if ks.size > 1 || code.match?(/\b(?:allocate|remove_instance_variable)\b/n)

      makers = @nodes.grep(Prism::DefNode).select { |d| d.name == :initialize && @parent[@parent[d]].is_a?(Prism::ClassNode) && ks.include?(@parent[@parent[d]].name) }
      return true if makers.any? { |d| descendants(d).any?(Prism::ReturnNode) }

      sure = makers.flat_map { |d| body_of(d) }.flat_map { |s| s.is_a?(Prism::InstanceVariableWriteNode) ? [s.name] : [] }
      vars.any? { |v| !sure.include?(:"@#{v}") }
    end

    # いちばん上のクラスに足す関数
    def root_defs(k)
      ks = family(k)
      vars = variables(ks)
      # まだ値のない変数と nil を区別するのは、`defined?` などで尋ねるときと、オブジェクトを表示するときだけ
      asked = code.match?(/\binstance_variable_defined\?/n) || (code.match?(/\b(?:p|pp|inspect|instance_variables)\b/n) && partly_set?(ks, vars)) ? vars : @nodes.grep(Prism::DefinedNode).flat_map { |d| descendants(d) }.grep(Prism::InstanceVariableReadNode).map { _1.name.to_s.delete_prefix("@") }
      hook = HOOKS.keys.to_h { |h| [h, defs_in(ks, h).any?] }
      first = body_of(spaces[k][0])
      out = vars.map { |v| "def #{SET}#{v}(v) = @#{v} = v" }
      hooked = hook.values.any?
      out << "def #{HOOKS[:initialize_copy]}(o) = self" if hooked && defs_in([k], :initialize_copy).none? { |d| first.any? { _1.equal?(d) } }
      %i[initialize_dup initialize_clone].each do |h|
        next if !hook[h] || defs_in([k], h).any? { |d| first.any? { _1.equal?(d) } }

        out << "def #{HOOKS[h]}(o#{", freeze: nil" if h == :initialize_clone && keyword?(ks)}); #{HOOKS[:initialize_copy]}(o); self; end"
      end
      COPIES.each do |m|
        next unless @used&.include?(m) || defs_in(ks, m).any?

        h = m == :dup ? :initialize_dup : :initialize_clone
        call = if m == :clone && hook[h] && keyword?(ks) then "f.nil? ? t.#{HOOKS[h]}(self) : t.#{HOOKS[h]}(self, freeze: f); "
               elsif m == :clone && hook[h] then "raise(ArgumentError, \"wrong number of arguments (given 2, expected 1)\") if !f.nil? && #{refusing(ks)}.include?(self.class.to_s); t.#{HOOKS[h]}(self); "
               elsif hook[h] then "t.#{HOOKS[h]}(self); "
               elsif hooked then "t.#{HOOKS[:initialize_copy]}(self); "
               end
        froze = "t.freeze if f == true || (f.nil? && frozen?); " if m == :clone && @fresh
        out << "def #{BASE[m]}#{"(f)" if m == :clone}; #{FREEZE_CHECK if m == :clone && own_keyword?}t = self.class.allocate; #{vars.map { |v| "t.#{SET}#{v}(@#{v})#{" if defined?(@#{v})" if asked.include?(v)}; " }.join}#{call}#{froze}t; end"
        out << (m == :clone && own_keyword? ? "def #{OWN[m]}(f = nil) = #{BASE[m]}(f)" : "def #{OWN[m]} = #{BASE[m]}(#{"nil" if m == :clone})") if defs_in(ks, m).any? && defs_in([k], m).none? { |d| first.any? { _1.equal?(d) } }
      end
      out
    end

    # `freeze:` を受け取らない initialize_clone を使うクラスの名前の並び
    def refusing(ks)
      own = defs_in(ks, :initialize_clone).map { |d| @parent[@parent[d]].name }
      "[#{ks.select { |k| (line(k) & own).any? }.map { _1.to_s.inspect }.join(", ")}]"
    end

    def keyword?(ks)
      ds = defs_in(ks, :initialize_clone).map { |d| d.parameters && (d.parameters.keywords.any? || d.parameters.keyword_rest) ? true : false }.uniq
      raise GiveUp if ds.size > 1

      ds[0]
    end

    # ks のクラスのオブジェクトが持ちうるインスタンス変数
    def variables(ks)
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| n.name == :instance_variable_set && !names_of(arguments(n).first(1)) }

      cs = ks.flat_map { |k| [k, *ups(k)] }.uniq.flat_map { spaces[_1] || [] }
      inside = cs.flat_map { descendants(_1) }
      named = inside.filter_map { |n| n.name.to_s.delete_prefix("@") if n.class.name.match?(/::InstanceVariable\w+Node\z/) && !n.is_a?(Prism::InstanceVariableReadNode) }
      attrs = inside.select { |n| n.is_a?(Prism::CallNode) && n.receiver.nil? && %i[attr_accessor attr_writer attr].include?(n.name) }.flat_map { |n| (names_of(arguments(n)) || raise(GiveUp)).map(&:to_s) }
      set = @nodes.grep(Prism::CallNode).select { |n| n.name == :instance_variable_set }.map { |n| names_of(arguments(n).first(1))[0].to_s.delete_prefix("@") }
      (named + attrs + set).uniq.tap { |vs| raise GiveUp unless vs.all?(/\A\w+\z/) }
    end

    def open_body(c, texts)
      raise GiveUp unless c.body.nil? || c.body.is_a?(Prism::StatementsNode)

      at = (c.superclass || c.constant_path).location.end_offset
      was = @edits[c]
      raise GiveUp if was

      @edits[c] = lambda do
        render(c.location.start_offset, at, [c.constant_path, c.superclass].compact) + "; ".b + texts.join("; ").b + "; " + render(at, c.location.end_offset, [c.body].compact).sub(/\A[ \t]*;/n, "")
      end
    end

    # --- 呼び出し ---

    def use(m)
      (@used ||= []) << m
      OF[m]
    end

    def site(n)
      m = n.name
      f = arguments(n)[0] && freeze_of(arguments(n)[0])
      raise GiveUp if n.receiver.nil? && enclosing(n, Prism::DefNode).nil?

      name = use(m)
      extra = ->(_) { m == :clone ? ", #{f ? text(f) : "nil"}" : "" }
      if n.safe_navigation?
        t = temp
        @edits[n] = -> { "((#{t} = #{text(n.receiver)}).nil? ? nil : #{name}(#{t}#{extra.call(n)}))" }
      else
        @edits[n] = -> { "#{name}(#{n.receiver ? text(n.receiver) : "self"}#{extra.call(n)})" }
      end
    end

    # `x.send(:initialize_copy, y)`。組み込みのものは、同じクラスのオブジェクトなら何もしない
    def sent(n)
      raise GiveUp if @plain.empty?

      x, y = temp, temp
      # 組み込みの initialize_copy は、凍結したものと、別のクラスのものを断る
      alike = "#{x}.equal?(#{y}) || (#{x}.class.equal?(#{y}.class) && !#{x}.frozen?)"
      other = "#{PREFIX}out_of_model(\"initialize_copy with an object of another class or a frozen object\")"
      copy = "#{x}.#{HOOKS[:initialize_copy]}(#{y})"
      copy = "(#{alike} ? #{copy} : #{other})" if @hooks.any? { |d| d.name == :initialize_copy && descendants(d).any? { |s| s.is_a?(Prism::SuperNode) || s.is_a?(Prism::ForwardingSuperNode) } }
      own = @roots.select { |k| HOOKS.each_key.any? { |h| defs_in(family(k), h).any? } }
      same = "(#{alike} ? #{x} : #{other})"
      @edits[n] = lambda do
        pick = [*own.map { |k| "#{of?(x, k)} ? #{copy} : " }, *(@roots - own).map { |k| "#{of?(x, k)} ? #{same} : " }].join
        "(#{x} = #{text(n.receiver)}; #{y} = #{text(arguments(n)[1])}; #{pick}#{PREFIX}out_of_model(\"initialize_copy of a built-in value\"))"
      end
    end

    # `xs.map(&:dup)`
    def symbol(n)
      c = @parent[n]
      raise GiveUp unless c.is_a?(Prism::CallNode) && c.block.equal?(n) && c.arguments.nil? && c.receiver && %i[map collect each flat_map filter_map map! collect! transform_values to_h].include?(c.name)

      m = n.expression.unescaped.to_sym
      name = use(m)
      v = temp
      @edits[c] = -> { "#{text(c.receiver)}#{c.call_operator}#{c.name} { |#{v}| #{name}(#{v}#{", nil" if m == :clone}) }" }
    end

    # 受け手のクラスで分ける関数
    def helper(m)
      f = m == :clone ? ", f" : ""
      check = m == :clone ? FREEZE_CHECK : ""
      check = "" unless (asked = m == :clone && @sites.any? { |s| arguments(s).any? })
      # `freeze:` を受け取る自作の clone は、どんな値も受け取る
      first, rest = m == :clone && own_keyword? ? @roots.partition { |k| defs_in(family(k), m).any? } : [[], @roots]
      check = first.map { |k| "return x.#{OWN[m]}(f) if #{of?("x", k)}; " }.join + check
      arms = rest.map do |k|
        next "return x.#{BASE[m]}(#{"f" if m == :clone}) if #{of?("x", k)}; " if defs_in(family(k), m).none?
        raise GiveUp if asked && @sites.any? { |s| arguments(s)[0] && ![Prism::TrueNode, Prism::FalseNode].include?(freeze_of(arguments(s)[0]).class) }

        denied = defs_in(family(k), m).map { denied?(_1) }.uniq
        raise GiveUp if asked && denied.size > 1

        no = "raise(ArgumentError, \"wrong number of arguments (given 1, expected 0)\") if !f.nil? && #{of?("x", k)}; " if asked && denied != [true]
        "#{no}return x.#{OWN[m]}() if #{of?("x", k)}; "
      end
      arms += (@own_copies ? records : []).map { |k, (ms, struct)| "if #{of?("x", k)}; t = #{k}.new(#{ms.map { struct ? "x[:#{_1}]" : "x.#{_1}" }.join(", ")}); #{"t.freeze if f == true || (f.nil? && x.frozen?); " if m == :clone && @fresh && struct}return t; end; " }
      refuse = "raise(ArgumentError, \"can't unfreeze \#{x.class}\") if f == false; " if asked
      "def #{OF[m]}(x#{f}); #{check}#{arms.join}if #{(NIL_LIKE + (code.match?(ASKED) ? [] : ALIKE.select { |_, re| code.match?(re) }.keys)).map { "x.is_a?(#{_1})" }.join(" || ")}; #{refuse}return x; end; #{m == :clone ? (!asked ? "x.clone" : "f.nil? ? x.clone : x.clone(freeze: f)") : "x.dup"}; end;"
    end

    # x がクラス k の値かを調べる式。クラスを全部作る前に動きうるなら、まだない定数を書けないので、クラスの名前で調べる
    def of?(x, k)
      return "#{x}.is_a?(#{k})" if made?

      names = spaces[k] ? family(k) : [k]
      "[#{names.map { _1.to_s.inspect }.join(", ")}].include?(#{x}.class.to_s)"
    end

    def made?
      return @made unless @made.nil?

      last = (@roots.flat_map { spaces[_1] } + @root.statements.body.select { |s| s.is_a?(Prism::ConstantWriteNode) && records.key?(s.name) }).max_by { _1.location.start_offset }
      @made = last.nil? || @root.statements.body.take_while { !_1.equal?(last) }.all? { quiet?(_1) } && quiet?(last)
    end
  end
end
