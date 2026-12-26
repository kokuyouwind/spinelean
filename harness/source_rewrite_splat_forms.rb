# frozen_string_literal: true

require_relative "source_rewrite_own_names"

module SourceRewrite
  # 配列や引数の中の `*x` のうち、意味論の Array() が読まない値と、`Hash[*xs]`・`singleton_class.attr_accessor(*NAMES)`
  # （docs/decisions/2026-12-25-require-date.md）。
  #
  #   [*"a".."e"]                              [*("a".."e").to_a]
  #   [*xs.each_slice(2)]                      [*(xs.each_slice(2)).to_a]
  #   Hash[*xs]                                __sr_hash_of([*xs])
  #   singleton_class.attr_accessor(*NAMES)    class << self; attr_accessor(:a, :b); end
  #
  # はじめの2つは、書き換えなくても読めるファイルにも使う（SplatRangePass）。
  class SplatRangePass < Pass
    include OwnNames

    # ブロックがなければ Enumerator を返し、to_a が `*` と同じ並びになるもの
    WALKS = %i[each_slice each_cons each_with_index each_char each_byte step upto downto times each_entry each_index reverse_each].freeze

    private

    def plan
      splats = @nodes.grep(Prism::SplatNode).select { |n| n.expression }
      found = splats.select { |n| range?(n.expression) || walk?(n.expression) }
      return if found.empty? || @nodes.grep(Prism::DefNode).any? { |d| %i[to_a each].include?(d.name) && d.receiver.nil? && !own_class?(enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)) } || code.match?(/\brefine\b|\bmethod_missing\b/n)

      found.each { |n| @edits[n] = -> { "*(#{text(n.expression)}).to_a" } unless heredocs_in?(n) }
    end

    # 組み込みのクラスでもモジュールでもない、このファイルのクラスか
    def own_class?(k) = k.is_a?(Prism::ClassNode) && !CORE_NAMES.include?(k.name)

    # 端が String か、端のない Range。整数の Range は、意味論の Array() が読む
    def range?(e)
      e = e.body.body[0] while e.is_a?(Prism::ParenthesesNode) && e.body.is_a?(Prism::StatementsNode) && e.body.body.size == 1
      e.is_a?(Prism::RangeNode) && [e.left, e.right].any? { |x| x.nil? || x.is_a?(Prism::NilNode) || x.is_a?(Prism::StringNode) || x.is_a?(Prism::InterpolatedStringNode) }
    end

    def walk?(e) = e.is_a?(Prism::CallNode) && WALKS.include?(e.name) && e.receiver && e.block.nil? && !e.safe_navigation? && !method_names.include?(e.name)
  end

  class SplatFormPass < SplatRangePass
    ATTRS = %i[attr_accessor attr_reader attr_writer].freeze

    private

    def plan
      super
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode)

        if n.name == :[] && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Hash then hash_of(n)
        elsif ATTRS.include?(n.name) && (n.receiver.nil? ? n.arguments&.arguments&.any?(Prism::SplatNode) : n.receiver.is_a?(Prism::CallNode) && n.receiver.name == :singleton_class) then attributes(n)
        end
      end
      return unless @hashes

      prepended = "def #{PREFIX}hash_of(a); if a.size == 1; x = a[0]; return {}.merge(x) if x.is_a?(Hash); " \
                  "#{PREFIX}out_of_model(\"Hash[] of this value\") unless x.nil? || x.is_a?(Integer) || x.is_a?(String) || x.is_a?(Symbol) || x.is_a?(Array); " \
                  "if x.is_a?(Array); h = {}; i = 0; while i < x.size; e = x[i]; unless e.is_a?(Array); " \
                  "#{PREFIX}out_of_model(\"Hash[] of a list with this element\") unless e.nil? || e.is_a?(Integer) || e.is_a?(String) || e.is_a?(Symbol); " \
                  "raise(ArgumentError, \"wrong element type \#{e.nil? ? \"nil\" : e.class} at \#{i} (expected array)\"); end; " \
                  "raise(ArgumentError, \"invalid number of elements (\#{e.size} for 1..2)\") if e.empty? || e.size > 2; h[e[0]] = e[1]; i += 1; end; return h; end; end; " \
                  "raise(ArgumentError, \"odd number of arguments for Hash\") if a.size.odd?; " \
                  "h = {}; i = 0; while i < a.size; h[a[i]] = a[i + 1]; i += 2; end; h; end; "
      first = @root.statements.body.first
      was = @edits[first]
      @edits[first] = -> { prepended.b + (was ? instance_exec(&was) : inner(first)).b }
    end

    def hash_of(n)
      as = n.arguments&.arguments.to_a
      return unless n.block.nil? && as.any?(Prism::SplatNode) && as.none? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::SplatNode) && a.expression.nil? } && !heredocs_in?(n)
      return if @nodes.grep(Prism::ClassNode).any? { |d| d.constant_path.slice == "Hash" }

      @hashes = true
      @edits[n] = -> { "#{PREFIX}hash_of([#{as.map { |a| @edits[a] ? instance_exec(&@edits[a]) : inner(a) }.join(", ")}])" }
    end

    # クラスやモジュールの本体の文の `singleton_class.attr_accessor(…)` と `attr_accessor(*NAMES)`。名前が文面から決まるもの
    def attributes(n)
      k = n.receiver
      return unless k.nil? || (k.receiver.nil? || k.receiver.is_a?(Prism::SelfNode)) && k.arguments.nil? && k.block.nil?
      return if n.block

      list = @parent[n]
      space = list.is_a?(Prism::StatementsNode) && @parent[list]
      return unless space.is_a?(Prism::ClassNode) || space.is_a?(Prism::ModuleNode)
      return if list.body.last.equal?(n) && !@parent[space].is_a?(Prism::StatementsNode)

      names = n.arguments&.arguments.to_a.flat_map { |a| a.is_a?(Prism::SplatNode) ? listed(a.expression, list, n) || (return) : [a] }
      return unless names.any? && names.all? { |a| (a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) && a.unescaped.match?(/\A[a-z_]\w*\z/) }

      made = "#{n.name}(#{names.map { |a| ":#{a.unescaped}" }.join(", ")})"
      @edits[n] = -> { k ? "class << self; #{made}; end" : made }
    end

    # 同じ本体で、前に1度だけ値を入れた、変わらない配列の要素
    def listed(e, list, n)
      return unless e.is_a?(Prism::ConstantReadNode) || e.is_a?(Prism::LocalVariableReadNode)

      writes = @nodes.select { |w| w.class.name.match?(/(?:Constant|LocalVariable)\w*(?:Write|Target)Node/) && w.respond_to?(:name) && w.name == e.name }
      w = writes[0]
      return unless writes.size == 1 && list.body.include?(w) && w.location.start_offset < n.location.start_offset

      v = w.value
      v = v.receiver if v.is_a?(Prism::CallNode) && v.name == :freeze && v.arguments.nil? && v.block.nil?
      return unless v.is_a?(Prism::ArrayNode) && still_strings?(v.elements)

      reads = @nodes.of(Prism::ConstantReadNode, Prism::LocalVariableReadNode).select { |r| (r.is_a?(Prism::ConstantReadNode) || r.is_a?(Prism::LocalVariableReadNode)) && r.name == e.name }
      # freeze していない配列は、`*` で読むだけのとき
      v.elements if w.value.is_a?(Prism::CallNode) || reads.all? { |r| @parent[r].is_a?(Prism::SplatNode) }
    end
  end
end
