# frozen_string_literal: true

require_relative "source_rewrite_generators"
require_relative "source_rewrite_modules"

# Enumerable を include するクラスの each の、引数と、値を2つ以上渡す yield（docs/decisions/2026-12-24-enum-each-forms.md）
module SourceRewrite
  # Enumerable を include する、トップレベルの、継承しない・されないクラスの each を探す
  module EnumerableClasses
    private

    def enumerable_eachs
      classes = @nodes.grep(Prism::ClassNode)
      parents = classes.filter_map { _1.superclass&.slice }
      classes.select { |c| c.constant_path.is_a?(Prism::ConstantReadNode) && c.superclass.nil? && !parents.include?(c.name.to_s) && classes.count { _1.name == c.name } == 1 }
             .select { |c| statements(c).any? { |s| call?(s, :include) && arguments(s).any? { |a| a.is_a?(Prism::ConstantReadNode) && a.name == :Enumerable } } }
             .filter_map { |c| (ds = statements(c).select { |s| s.is_a?(Prism::DefNode) && s.name == :each && s.receiver.nil? }).size == 1 ? [c.name, ds[0]] : nil }
             .to_h
    end
  end

  # each の、渡さなくてよい引数を、既定の値を持つローカル変数にする。each に引数を渡す呼び出しがないファイルだけ
  #
  #   def each(*r, &b) = @xs.each(*r, &b)   def each(&b) = @xs.each(&b)
  #   def each(n = 2); …; end               def each; n = 2; …; end
  class EachParameterPass < Pass
    include ModuleForms
    include EnumerableClasses

    # 引数を each に渡すメソッドと、名前でメソッドを呼ぶもの
    FORWARDS = %i[each to_a entries to_h to_set each_entry each_with_index reverse_each sum lazy].to_h { [_1, true] }.freeze
    INDIRECT = /\b(?:method|instance_method|public_method|send|__send__|public_send|parameters|arity|binding|eval|instance_eval|class_eval|define_method|alias|alias_method|super)\b/n

    private

    def plan
      eachs = enumerable_eachs.values.select { |d| optional?(d) }
      return if eachs.empty? || code.match?(INDIRECT)

      dropped = eachs.flat_map { |d| rests(d) }
      return if @nodes.grep(Prism::CallNode).any? { |c| (FORWARDS[c.name] && (arguments(c) - dropped).any?) || (%i[to_enum enum_for].include?(c.name) && arguments(c).size > 1) }

      eachs.each { |d| localize(d) }
    end

    def optional?(d)
      ps = d.parameters
      return passes_all?(d) if ps && ps.keyword_rest.is_a?(Prism::ForwardingParameterNode)

      ps && ps.requireds.empty? && ps.posts.empty? && ps.keywords.all?(Prism::OptionalKeywordParameterNode) &&
        [ps.rest, ps.keyword_rest].compact.all? { |r| r.respond_to?(:name) && r.name } && (ps.optionals + ps.keywords + [ps.rest, ps.keyword_rest].compact).any? &&
        d.body.is_a?(Prism::StatementsNode)
    end

    # `def each(...)` で、`...` は呼び出しの引数の全部
    def passes_all?(d)
      d.parameters.compact_child_nodes.size == 1 && descendants(d.body).grep(Prism::ForwardingArgumentsNode).all? { |a| @parent[a].arguments.size == 1 && @parent[@parent[a]].is_a?(Prism::CallNode) }
    end

    # 呼び出しの引数の `*r` と `**k`。r と k は each の引数で、代入し直さず、破壊的なメソッドも呼ばない
    def rests(d)
      return descendants(d.body).grep(Prism::ForwardingArgumentsNode) if d.parameters.keyword_rest.is_a?(Prism::ForwardingParameterNode)

      names = [d.parameters.rest, d.parameters.keyword_rest].compact.map(&:name).select { |x| untouched?(d, x) }
      descendants(d.body).select do |n|
        (n.is_a?(Prism::SplatNode) && read_of?(n.expression, names)) ||
          (n.is_a?(Prism::KeywordHashNode) && n.elements.all? { |e| e.is_a?(Prism::AssocSplatNode) && read_of?(e.value, names) })
      end
    end

    def read_of?(n, names) = n.is_a?(Prism::LocalVariableReadNode) && names.include?(n.name)

    def untouched?(d, x)
      descendants(d.body).select { |n| n.respond_to?(:name) && n.name == x && n.class.name.match?(/LocalVariable|Parameter/) }.all? do |n|
        up = @parent[n]
        n.is_a?(Prism::LocalVariableReadNode) && (up.is_a?(Prism::SplatNode) || up.is_a?(Prism::AssocSplatNode) || (up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && %i[empty? size length any?].include?(up.name)))
      end
    end

    def localize(d)
      ps = d.parameters
      gone = rests(d)
      if ps.keyword_rest.is_a?(Prism::ForwardingParameterNode)
        b = temp
        return [ps, *gone].each { |n| @edits[n] = -> { "&#{b}" } }
      end

      # 呼び出しの引数が `*r` と `**k` だけなら、括弧ごと消す
      gone.map { |x| @parent[@parent[x]] }.uniq.each do |c|
        return @edits.clear unless c.is_a?(Prism::CallNode) && (arguments(c) - gone).empty? && !c.safe_navigation? && c.receiver && (c.block.nil? || c.block.is_a?(Prism::BlockArgumentNode))

        @edits[c] = -> { "#{text(c.receiver)}.#{c.name}#{"(#{text(c.block)})" if c.block}" }
      end
      kept = gone.flat_map { |x| descendants(x) }
      used = (descendants(d.body).grep(Prism::LocalVariableReadNode) - kept).map(&:name)
      sets = (ps.optionals + ps.keywords).map { |q| [q.name, -> { "(#{text(q.value)})" }] }
      sets << [ps.rest.name, -> { "[]" }] if ps.rest && used.include?(ps.rest.name)
      sets << [ps.keyword_rest.name, -> { "{}" }] if ps.keyword_rest && used.include?(ps.keyword_rest.name)
      block = ps.block
      @edits[ps] = -> { block ? text(block) : "" }
      return if sets.empty?

      body = d.body
      @edits[body] = -> { "(#{sets.map { |x, v| "#{x} = #{v.call}; " }.join}#{render(body.location.start_offset, body.location.end_offset, body.body)})" }
    end
  end

  # each の `yield a, b` を `yield([a, b])` にする。
  #
  # Enumerable のメソッドは、値が2つ以上なら配列にまとめるもの（to_a・select など）と、そのままブロックに渡すもの（RAW）がある。
  # RAW の側は、引数が2つ以上のブロックなら Ruby が配列を分けるので同じに動く。引数が1つのブロックは1つ目の値だけを受けるので、
  # 受け手がこのクラスと決まり、yield がどれも2つ以上渡すときに、使わない引数を足す
  class EachValuesPass < Pass
    include ModuleForms
    include BuiltinValues
    include EnumerableClasses

    RAW = GeneratorPass::RAW
    SINGLES = GeneratorPass::SINGLES
    # 値をいくつ渡したかが見えるものと、each を直接呼んで1つ目の値だけを使うもの
    UNPACKED = /\b(?:lazy|next_values|peek_values|method|instance_method|send|__send__|public_send|zip|instance_eval|instance_exec|class_eval|define_method|alias|alias_method|undef|undef_method|remove_method|prepend|Lazy)\b/n

    # 文字列を、定数かメソッドの名前として使いうる呼び出し
    NAMED = /\b(?:const_get|const_source_location|to_sym|intern|to_proc|inject|reduce|\w*eval)\b/n

    private

    # Set を使いうるファイルか。Spinel の Set の演算は each の1つ目の値だけを使うので、`yield a, b` をまとめられない
    def set?
      names = %w[Set to_set]
      @nodes.any? do |n|
        case n
        when Prism::ConstantReadNode, Prism::ConstantPathNode then n.name == :Set
        when Prism::CallNode then n.name == :to_set
        when Prism::SymbolNode then names.include?(n.unescaped)
        when Prism::StringNode then names.include?(n.unescaped) && code.match?(NAMED)
        end
      end
    end

    def plan
      @eachs = enumerable_eachs
      @many = @eachs.select { |_, d| yields(d).any? { |y| arguments(y).size > 1 } }
      return if @many.empty? || code.match?(UNPACKED) || set?
      return if @nodes.of(Prism::DefNode, Prism::ClassNode).any? { |n| (n.is_a?(Prism::DefNode) && RAW.include?(n.name) && !@eachs.value?(n) && n.name != :each) || (n.is_a?(Prism::ClassNode) && CORE_NAMES.include?(n.name)) }
      return if @nodes.grep(Prism::DefNode).any? { |d| d.name == :each && d.parameters&.block }

      multi = @many.values.flat_map { |d| yields(d) }.select { |y| arguments(y).size > 1 }
      return unless multi.all? { |y| arguments(y).none? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::SplatNode) || a.is_a?(Prism::ForwardingArgumentsNode) } && !heredocs_in?(y) }

      ok = @nodes.all? do |n|
        case n
        when Prism::CallNode then !RAW.include?(n.name) || n.block.nil? || receives?(n, n.receiver, n.block)
        when Prism::ForNode then receives?(n, n.collection, n.index)
        else true
        end
      end
      return @edits.clear unless ok

      multi.each { |y| @edits[y] = -> { "yield([#{arguments(y).map { |a| text(a) }.join(", ")}])" } }
    end

    def yields(d) = d.body ? descendants(d.body).grep(Prism::YieldNode) : []

    # ブロック（for の変数）が、まとめた配列を受けても同じに動くか。引数を足せば動くなら足す
    def receives?(n, receiver, block)
      kind = kind(receiver, n)
      return true if kind && !@many.key?(kind)
      return for_index?(kind, block) if n.is_a?(Prism::ForNode)
      return false unless block.is_a?(Prism::BlockNode)

      ps = block.parameters
      return true if ps.nil?
      return false unless ps.is_a?(Prism::BlockParametersNode) && ps.parameters && ps.parameters.compact_child_nodes.size == ps.parameters.requireds.size
      return true if ps.parameters.requireds.size >= 2

      always?(kind) && pad(ps.parameters)
    end

    def for_index?(kind, index)
      return true if index.is_a?(Prism::MultiTargetNode)

      index.is_a?(Prism::LocalVariableTargetNode) && always?(kind) && pad(index)
    end

    # このクラスの each が、いつも値を2つ以上渡すか
    def always?(kind) = kind && yields(@many[kind]).all? { |y| arguments(y).size > 1 }

    def pad(n)
      x = temp
      @edits[n] = -> { "#{render(n.location.start_offset, n.location.end_offset, n.compact_child_nodes)}, #{x}" }
      true
    end

    # 値のクラスの名前。値を1つずつ渡す組み込みの値なら :single、決まらなければ nil
    def kind(v, at, seen = [])
      return :single if one_by_one?(v)

      case v
      when nil, Prism::SelfNode
        c = enclosing(at, Prism::ClassNode, Prism::ModuleNode)
        c.is_a?(Prism::ClassNode) && @eachs.key?(c.name) && enclosing(at, Prism::DefNode)&.receiver.nil? ? c.name : nil
      when Prism::StringNode, Prism::IntegerNode then :single
      when Prism::ParenthesesNode then v.body.is_a?(Prism::StatementsNode) && v.body.body.size == 1 ? kind(v.body.body[0], at, seen) : nil
      when Prism::CallNode
        return v.receiver.name if v.name == :new && v.receiver.is_a?(Prism::ConstantReadNode) && @nodes.grep(Prism::ClassNode).any? { _1.name == v.receiver.name && _1.superclass.nil? }
        return enumerator_kind(kind(v.receiver, at, seen)) if v.name == :each && v.block.nil? && v.arguments.nil? && !v.safe_navigation? && v.receiver
        return :single if v.block.nil? && single_enumerator?(v)
        return nil if v.safe_navigation? || @nodes.grep(Prism::DefNode).any? { |d| d.name == v.name }

        SINGLES.include?(v.name) && !v.receiver.nil? && (v.block || !%i[map flat_map select filter reject sort_by].include?(v.name)) ? :single : nil
      when Prism::LocalVariableReadNode
        return nil if seen.include?(v.name)

        scope = scope_of(v)
        uses = descendants(scope).select { |n| n.respond_to?(:name) && n.name == v.name && n.class.name.match?(/LocalVariable|Parameter/) && !n.is_a?(Prism::LocalVariableReadNode) && scope_of(n).equal?(scope) }
        kinds = uses.map { |n| n.is_a?(Prism::LocalVariableWriteNode) ? kind(n.value, n, [*seen, v.name]) : nil }.uniq
        kinds.size == 1 ? kinds[0] : nil
      end
    end

    # 値を1つずつ渡すこのファイルのメソッドの、`to_enum(:m)` か、`return to_enum(:m) unless block_given?` で始まる `x.m`、
    # `def e = to_enum(:m)` の `x.e` か
    def single_enumerator?(v)
      made = enumerated(v)
      return one_value_each?(made) if made

      ds = defs_named(v.name)
      ds.any? && ds.all? do |d|
        first = statements(d).first
        guard = first.is_a?(Prism::UnlessNode) && first.slice.b.match?(GUARD) && first.statements.body[0].arguments&.arguments&.first
        made = enumerated(guard || (statements(d).size == 1 ? first : nil))
        made && one_value_each?(made)
      end
    end

    GUARD = /\Areturn (?:to_enum|enum_for)\(:\w+[?!]?\) unless block_given\?\z/n

    # `to_enum(:m)` の m
    def enumerated(v)
      return unless v.is_a?(Prism::CallNode) && %i[to_enum enum_for].include?(v.name) && arguments(v).size == 1 && arguments(v)[0].is_a?(Prism::SymbolNode)

      arguments(v)[0].unescaped.to_sym
    end

    def defs_named(name) = @nodes.grep(Prism::DefNode).select { _1.name == name }

    def one_value_each?(name)
      ds = defs_named(name)
      ds.any? && ds.all? { |d| d.parameters&.block.nil? && yields(d).all? { |y| arguments(y).size == 1 && !arguments(y)[0].is_a?(Prism::SplatNode) } }
    end

    # 変数 n が置かれている、ブロックや def
    def scope_of(n)
      scopes = [Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::ProgramNode]
      s = enclosing(n, *scopes)
      (n.respond_to?(:depth) ? n.depth : 0).times { s = enclosing(s, *scopes) }
      s
    end

    # ブロックなしの `x.each` の値。`return to_enum(:each) unless block_given?` で始まる each なら、x と同じ値を渡す
    def enumerator_kind(kind)
      return kind if kind.nil? || kind == :single

      first = @eachs[kind] && statements(@eachs[kind]).first
      first && first.slice.b.match?(/\Areturn (?:to_enum|enum_for)(?:\(:each\)|\(\))? unless block_given\?\z/n) ? kind : nil
    end
  end
end
