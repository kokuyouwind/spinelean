# frozen_string_literal: true

require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_literal_sends"
require_relative "source_rewrite_method_table"

module SourceRewrite
  # 意味論の AST に形がない小さな書き方を、同じに動く読める書き方にする（docs/decisions/2026-12-25-plain-forms.md）。
  #
  #   [1, **h]                         [1, *((t = {**h}).empty? ? [] : [t])]
  #   [1, *X.new]                      ([] + [1] + X.new.to_a)                 （X が to_a を定義するとき）
  #   x[*i] = v                        __sr_store(x, [*i], v)
  #   s[0, 1] ||= v                    (t = s; t[0, 1] || (t[0, 1] = v))
  #   catch { |t| throw t, 1 }         catch(:__sr_1) { |t| throw t, 1 }       （t は :__sr_1 になる）
  #   public def f = 1                 class Object; def f = 1; end
  #   define_method(:f) { |x| x }      class Object; def f(x); x; end; end     （トップレベル）
  #   class Hash; attr_reader :t; end  class Hash; def t = @t; end
  #   def m(a = 1, b) = super          def m(a = 1, b) = super(a, b)
  #   def self.f(...) = super          def self.f(a) = A.f(a)                  （親の A の f が self を使わないとき）
  #   [A, B].each { |k| k.class_eval("…") }    A.class_eval("…"); B.class_eval("…")
  #   f(1, *[])                        f(1)
  #   proc { x }.ruby2_keywords        proc { x }                             （`*r` のない Proc）
  #   f(a: x, b: y, a: z)              f(b: (x; y), a: z)
  #   f(*a, a.pop, k: 1)               f(*a, (__sr_out_of_model(…); a.pop), k: 1)
  #   class C; begin; def f = 1; end; end   class C; def f = 1; end
  #   x += v                           x = x + (v)                             （組み込みのクラスに `+` を定義したとき）
  #   $_・String === $0                nil・true                               （代入も `gets` もないとき）
  class PlainFormPass < Pass
    include MethodTable
    include Prelude
    include CoreChildren

    READS = /\b(?:gets|readlines?|getlogin|each_line|foreach|ARGF|binding|eval|instance_eval|class_eval)\b|=~|\$_\s*[^\w.\s)]/n
    # 書いた場所で答えが違うもの。`define_method` のブロックでは、外側のメソッドのものになる
    OUTER = [Prism::YieldNode, Prism::NextNode, Prism::BreakNode, Prism::RedoNode, Prism::RetryNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::DefNode].freeze

    OPERATOR_WRITES = [Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::GlobalVariableOperatorWriteNode, Prism::ClassVariableOperatorWriteNode,
                       Prism::IndexOperatorWriteNode, Prism::CallOperatorWriteNode].freeze

    private

    def plan
      return if @root.statements.body.empty?

      @nodes.each do |n|
        kept = @edits.dup
        shared = @shared.dup
        form(n)
      rescue GiveUp
        @edits = kept
        @shared = shared
      end
      prepend_definitions { STORE } if @store
    end

    def form(n)
      late_splat(n) if [Prism::CallNode, Prism::SuperNode, Prism::YieldNode].include?(n.class)
      case n
      when Prism::ArrayNode then elements(n)
      when Prism::NextNode, Prism::BreakNode, Prism::ReturnNode then jump_values(n.arguments)
      when Prism::CallNode then call(n)
      when Prism::MultiWriteNode then multi_store(n)
      when Prism::IndexOrWriteNode then index_or(n)
      when Prism::ForwardingSuperNode then written_super(n)
      when Prism::DefNode
        unused_forward(n)
        n.receiver.is_a?(Prism::SelfNode) ? class_super(n) : unused_singleton(n)
      when Prism::IfNode then jit(n)
      when Prism::GlobalVariableReadNode then global(n)
      when Prism::KeywordHashNode then repeated_keys(n)
      when Prism::BeginNode then plain_begin(n)
      when *OPERATOR_WRITES then operator_write(n)
      end
    end

    # 組み込みのクラスに定義し直した演算子の `x += v`。`x = x + (v)` と書けば、CorePass が演算子の呼び出しとして読む
    def operator_write(n)
      return unless core_operators.include?(n.binary_operator)
      raise GiveUp if heredocs_in?(n)

      case n
      when Prism::IndexOperatorWriteNode
        ks = n.arguments&.arguments || []
        raise GiveUp if n.safe_navigation? || n.block || ks.empty? || ks.any? { |k| [Prism::SplatNode, Prism::KeywordHashNode].any? { k.is_a?(_1) } }

        r = temp
        at = ks.map { temp }
        @edits[n] = lambda do
          "(#{r} = (#{text(n.receiver)}); #{at.zip(ks).map { |t, k| "#{t} = (#{text(k)}); " }.join}#{r}[#{at.join(", ")}] = #{r}[#{at.join(", ")}] #{n.binary_operator} (#{text(n.value)}))"
        end
      when Prism::CallOperatorWriteNode
        raise GiveUp if n.safe_navigation?

        own = n.receiver.is_a?(Prism::SelfNode)
        r = own ? "self" : temp
        @edits[n] = -> { "(#{"#{r} = (#{text(n.receiver)}); " unless own}#{r}.#{n.read_name} = #{r}.#{n.read_name} #{n.binary_operator} (#{text(n.value)}))" }
      else
        # shared がグローバル変数にした変数は、その名前で書く
        name = @edits.key?(n) ? @shared.fetch(n.name) : n.name
        @edits[n] = -> { "#{name} = #{name} #{n.binary_operator} (#{text(n.value)})" }
      end
    end

    # このファイルが開いた組み込みのクラスに書いた、演算子の def の名前
    def core_operators
      @core_operators ||= @nodes.grep(Prism::DefNode).select { |d| d.name.match?(/\A\W/) && d.receiver.nil? && (c = owner_class(d)) && CORE_NAMES.include?(c.name) }.map(&:name).uniq
    end

    # クラスの本体か `class_eval` のブロックに文として書いた、rescue も動く ensure もない `begin … end` は、中の文を並べるのと同じ。def があるときだけ外す
    def plain_begin(n)
      up = @parent[n]
      still = n.ensure_clause.nil? || (n.ensure_clause.statements&.body || []).all? { [Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::IntegerNode, Prism::SymbolNode].include?(_1.class) }
      return unless n.begin_keyword_loc && [n.rescue_clause, n.else_clause].none? && still && n.statements&.body&.any?(Prism::DefNode)
      return unless up.is_a?(Prism::StatementsNode) && (space?(@parent[up]) || opening_block?(@parent[up]))

      last = n.ensure_clause || n.end_keyword_loc
      from, to = last.is_a?(Prism::Location) ? [n.end_keyword_loc.start_offset] * 2 : [last.location.start_offset, n.end_keyword_loc.start_offset]
      @edits[n] = -> { render(n.begin_keyword_loc.end_offset, from, [n.statements]) + "\n" * @src.byteslice(from, to - from).count("\n") }
    end

    # `K.class_eval do … end` のブロックか
    def opening_block?(b)
      b.is_a?(Prism::BlockNode) && (c = @parent[b]).is_a?(Prism::CallNode) && %i[class_eval module_eval].include?(c.name) && c.arguments.nil?
    end

    # `f(a: x, b: y, a: z)` の、後ろに同じキーがある組は、値を読むだけで渡らない（渡る Hash の並びは b、a）。
    # `**h` か、Symbol と書いていないキーがあれば、組を順に入れた Hash になる（並びは a、b）
    def repeated_keys(n)
      return unless repeated_symbols?(n)
      raise GiveUp if heredocs_in?(n)

      last = n.elements.each_with_index.to_h { |e, i| [e.key.unescaped, i] }
      @edits[n] = lambda do
        dropped = []
        n.elements.each_with_index.filter_map do |e, i|
          next (dropped << value_text(e) unless read_only?(e.value); nil) unless last[e.key.unescaped] == i

          value = dropped.empty? ? value_text(e) : "(#{[*dropped, value_text(e)].join("; ")})"
          dropped = []
          "#{text(e.key)}#{" =>" if e.operator_loc} #{value}"
        end.join(", ")
      end
    end

    # --- 配列 ---

    # `next 1, k: 2` は `next [1, {k: 2}]`
    def jump_values(n)
      return unless n&.arguments&.any?(Prism::KeywordHashNode) && n.arguments.size > 1

      elements(n, n.arguments)
      whole = @edits[n]
      @edits[n] = whole || -> { "[#{inner(n)}]" }
    end

    def elements(n, list = n.elements)
      parts = {}.compare_by_identity
      own = method_names.include?(:to_a)
      list.each do |e|
        case e
        when Prism::KeywordHashNode
          raise GiveUp if heredocs_in?(e)

          t = temp
          sure = e.elements.any? { |a| a.is_a?(Prism::AssocNode) || a.value.is_a?(Prism::HashNode) && a.value.elements.any?(Prism::AssocNode) }
          pair = -> { "((#{t} = {#{inner(e)}}).empty? ? [] : [#{t}])" }
          # 足した `empty?` は、置き換えられたものを呼んでしまう
          raise GiveUp if !sure && method_names.include?(:empty?)
          @edits[e] = -> { sure ? "{#{inner(e)}}" : "*#{pair.()}" }
          parts[e] = pair if own && !sure
        when Prism::SplatNode then parts[e] = array_text(e.expression) if own && e.expression
        end
      end
      return if parts.values.none?
      raise GiveUp if heredocs_in?(n) || (n.is_a?(Prism::ArrayNode) && n.opening != "[") || method_names.include?(:+)

      # `*x` は、このファイルの to_a を呼びうる。配列だと言えるものを `+` でつなぐ
      @edits[n] = lambda do
        runs = list.chunk_while { |a, b| !parts[a] && !parts[b] }
        "([]#{runs.map { |es| " + #{parts[es[0]]&.call || "[#{es.map { text(_1) }.join(", ")}]"}" }.join})"
      end
    end

    # `*x` の x が配列だと文面から言えれば、その配列の文面
    def array_text(x)
      return -> { "#{text(x)}.to_a" } if array_like?(x)
      return -> { text(x) } if x.is_a?(Prism::ArrayNode)
      return unless x.is_a?(Prism::LocalVariableReadNode)

      # 配列のリテラルだけを入れる変数
      same = @nodes.select { |v| v.respond_to?(:name) && v.name == x.name && v.class.name.match?(/LocalVariable|Parameter/) && !v.is_a?(Prism::LocalVariableReadNode) }
      -> { x.name.to_s } if same.all? { |v| v.is_a?(Prism::LocalVariableWriteNode) && v.value.is_a?(Prism::ArrayNode) }
    end

    def array_like?(x)
      return false unless x.is_a?(Prism::CallNode) && x.name == :new && x.receiver.is_a?(Prism::ConstantReadNode) && x.block.nil?

      defs = @nodes.grep(Prism::DefNode).select { |d| d.name == :to_a }
      defs.size == 1 && defs[0].parameters.nil? && defs[0].receiver.nil? && (o = owner_class(defs[0])).is_a?(Prism::ClassNode) && o.name == x.receiver.name && !core_child?(o, %i[Array]) &&
        defs[0].body.is_a?(Prism::StatementsNode) && defs[0].body.body.last.is_a?(Prism::ArrayNode) && !code.match?(/\b(?:private|protected|undef)\b/n)
    end

    # --- `x[*i] = v` ---

    STORE = "def #{PREFIX}store(x, i, v); case i.size when 1 then x[i[0]] = v when 2 then x[i[0], i[1]] = v " \
            "else x.is_a?(Array) || x.is_a?(String) || x.is_a?(Hash) || x.is_a?(Struct) || #{PREFIX}out_of_model(\"[]= with this number of arguments\"); " \
            "raise(ArgumentError, \"wrong number of arguments (given \#{i.size + 1}, expected \#{x.is_a?(Array) || x.is_a?(String) ? \"2..3\" : \"2\"})\") end; v; end;"

    def own_store? = method_names.any? { |m| %i[[]= to_a size is_a?].include?(m) } || code.match?(/:\[\]=|"\[\]="|\bmethod_missing\b/n)

    def store(n)
      *is, v = n.arguments.arguments
      return unless n.block.nil? && !n.safe_navigation? && is.any?(Prism::SplatNode) && !is.any?(Prism::KeywordHashNode)
      raise GiveUp if own_store? || heredocs_in?(n) || v.is_a?(Prism::SplatNode)

      @store = true
      @edits[n] = -> { "#{PREFIX}store(#{text(n.receiver)}, [#{is.map { text(_1) }.join(", ")}], (#{text(v)}))" }
    end

    # `x[*i], = v` の、`x[*i]` が1つだけのもの。x と i は、右辺より先に読む
    def multi_store(n)
      ts = [*n.lefts, *n.rights, *(n.rest.expression if n.rest.is_a?(Prism::SplatNode))].compact
      marks = ts.select { |t| t.is_a?(Prism::IndexTargetNode) && (t.arguments&.arguments || []).any?(Prism::SplatNode) }
      return if marks.empty?

      up = @parent[n]
      raise GiveUp unless marks.size == 1 && ts.all? { |t| t.equal?(marks[0]) || t.is_a?(Prism::LocalVariableTargetNode) } && up.is_a?(Prism::StatementsNode) && !up.body.last.equal?(n)
      raise GiveUp if own_store? || heredocs_in?(n) || marks[0].block || marks[0].safe_navigation?

      m = marks[0]
      @store = true
      x, i, v = temp, temp, temp
      @edits[m] = -> { v }
      @edits[n] = -> { "#{x} = #{text(m.receiver)}; #{i} = [#{m.arguments.arguments.map { text(_1) }.join(", ")}]; #{inner(n)}; #{PREFIX}store(#{x}, #{i}, #{v})" }
    end

    # `s[0, 1] ||= v`
    def index_or(n)
      as = n.arguments&.arguments || []
      return unless as.size == 2 && as.all? { constant?(_1) } && n.block.nil? && !n.safe_navigation?
      raise GiveUp if heredocs_in?(n) || method_names.any? { |m| %i[[] []=].include?(m) }

      t = temp
      i = -> { as.map { text(_1) }.join(", ") }
      @edits[n] = -> { "(#{t} = #{text(n.receiver)}; #{t}[#{i.()}] || (#{t}[#{i.()}] = #{text(n.value)}))" }
    end

    # --- 呼び出し ---

    def call(n)
      as = n.arguments&.arguments || []
      return store(n) if n.name == :[]= && n.receiver && as.size > 1
      return remove_const(n, as) if %i[send __send__].include?(n.name) && as.size == 2
      return own_singleton(n, as) if %i[is_a? kind_of? instance_of?].include?(n.name) && as.size == 1
      return each_class(n) if n.name == :each && n.block.is_a?(Prism::BlockNode) && as.empty?
      return unflagged(n) if n.name == :ruby2_keywords && as.empty? && n.block.nil?
      return unless n.receiver.nil? || as.any?

      empty_splat(n, as)
      return if n.receiver

      case n.name
      when :catch then untagged(n) if as.empty? && n.block.is_a?(Prism::BlockNode)
      when :public
        if as.size == 1 && as[0].is_a?(Prism::DefNode) && n.block.nil? then public_def(n, as[0])
        elsif n.receiver.nil? && n.block.nil? && top_statement?(n) then public_names(n, as)
        end
      when :attr_reader, :attr_writer, :attr_accessor then core_attributes(n, as)
      when :define_method then top_method(n, as) if n.block.is_a?(Prism::BlockNode)
      end
    end

    MUTATORS = %i[<< []= push append pop shift unshift prepend insert concat clear replace delete delete_at delete_if keep_if fill send __send__ public_send].freeze

    # `f(*a, a.pop, k: 1)`。`*a` が1つでキーワードがあると、CRuby は後ろの引数を読んでから `a` の中身を読むことがある（書き方で変わる）。
    # 後ろの引数が配列を書き換えうるなら、動かすときに対象外で止める
    def late_splat(n)
      *as, kh = n.arguments&.arguments
      return unless kh.is_a?(Prism::KeywordHashNode) && as.one?(Prism::SplatNode)

      x = as.drop(as.index { _1.is_a?(Prism::SplatNode) } + 1).find { changes_arrays?(_1) } or return
      raise GiveUp if heredocs_in?(n)

      @edits[x] = -> { "(#{PREFIX}out_of_model(\"an argument that changes an Array after *x in a call with keywords\"); #{inner(x)})" }
    end

    def changes_arrays?(x)
      [x, *descendants(x)].any? do |c|
        c.is_a?(Prism::YieldNode) || c.class.name.match?(/(?:Index|LocalVariable|InstanceVariable)\w*(?:Write|Target)Node/) ||
          (c.is_a?(Prism::CallNode) && (mutator?(c) || (@nodes.grep(Prism::DefNode).any? { |d| d.name == c.name && d.body && descendants(d.body).any? { |y| y.is_a?(Prism::CallNode) && mutator?(y) } })))
      end
    end

    def mutator?(c) = MUTATORS.include?(c.name) || c.name.match?(/[a-z0-9_][!=]\z/)

    # `proc { … }.ruby2_keywords` は、`*r` を持たない Proc では何もせず、その Proc を返す
    def unflagged(n)
      r = n.receiver
      b = r.is_a?(Prism::LambdaNode) ? r : r.is_a?(Prism::CallNode) && r.receiver.nil? && r.arguments.nil? && %i[proc lambda].include?(r.name) && r.block.is_a?(Prism::BlockNode) ? r.block : return
      ps = b.parameters.is_a?(Prism::BlockParametersNode) ? b.parameters.parameters : nil
      return if n.safe_navigation? || ps&.rest || heredocs_in?(n) || (method_names & %i[ruby2_keywords proc lambda]).any?

      @edits[n] = -> { text(r) }
    end

    # `class Integer; attr_reader :tag; end`。CorePass が読む def にする
    def core_attributes(n, as)
      c = @parent[@parent[n]]
      return unless as.any? && (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.constant_path.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(c.name) && !(c.is_a?(Prism::ClassNode) && c.superclass)
      raise GiveUp unless as.all? { |a| a.is_a?(Prism::SymbolNode) && a.unescaped.match?(/\A[a-z_]\w*\z/) } && !@parent[n].body.last.equal?(n) || @parent[n].body.last.equal?(n) && @parent[@parent[c]].is_a?(Prism::ProgramNode)

      v = temp
      defs = as.map(&:unescaped).flat_map { |a| [*("def #{a} = @#{a}" unless n.name == :attr_writer), *("def #{a}=(#{v}); @#{a} = #{v}; end" unless n.name == :attr_reader)] }
      @edits[n] = -> { defs.join("; ") }
    end

    # 最後の引数の `*[]`
    def empty_splat(n, as)
      s = as.last
      return unless s.is_a?(Prism::SplatNode) && s.expression.is_a?(Prism::ArrayNode) && s.expression.elements.empty? && n.opening_loc && !n.block.is_a?(Prism::BlockArgumentNode)
      return @edits[n] = -> { overfull_text } if overfull?(n)

      from = as.size > 1 ? as[-2].location.end_offset : n.arguments.location.start_offset
      raise GiveUp if @src.byteslice(from, s.location.start_offset - from).match?(/[^\s,]/n)

      @edits[n.arguments] = -> { render(n.arguments.location.start_offset, from, as[0..-2]) }
    end

    # --- 結果に出ない文 ---

    # ほかの文の前にある文。値は使われない
    def statement?(n) = (up = @parent[n]).is_a?(Prism::StatementsNode) && !up.body.last.equal?(n)

    # `RubyVM::YJIT.simulate_oom! if defined?(RubyVM::YJIT)`。JIT の動きだけを変え、プログラムの結果は変えない
    def jit(n)
      return unless statement?(n) && n.subsequent.nil? && n.predicate.is_a?(Prism::DefinedNode) && n.predicate.value.slice == "RubyVM::YJIT" && n.statements&.body&.size == 1

      c = n.statements.body[0]
      @edits[n] = -> { "nil" } if c.is_a?(Prism::CallNode) && c.receiver&.slice == "RubyVM::YJIT" && %i[simulate_oom! code_gc enable reset_stats!].include?(c.name) && c.arguments.nil? && c.block.nil?
    end

    # `Object.send(:remove_const, :TrueClass)`。名前がほかに出てこなければ、クラスも値も変わらない
    def remove_const(n, as)
      return unless statement?(n) && @parent[@parent[n]].is_a?(Prism::ProgramNode) && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Object && n.block.nil?
      return unless as.all?(Prism::SymbolNode) && as[0].unescaped == "remove_const" && %w[TrueClass FalseClass NilClass].include?(k = as[1].unescaped)

      @edits[n] = -> { "nil" } if code.scan(/\b#{k}\b/n).size == 1 && !code.match?(/\b(?:constants|const_get|const_defined\?|eval|const_source_location)\b/n)
    end

    # --- 配列などに足した特異メソッド ---

    SEEN = /\b(?:singleton_methods?|methods|public_methods|respond_to\?|dup|clone|Marshal|singleton_class\?|singleton_method_added|method_added|send|__send__|public_send|eval|binding|undef|undef_method|remove_method|freeze)(?!\w)/n

    # `a = []; def a.f = 1` の、f をどこでも呼ばないもの
    def unused_singleton(d)
      return unless d.receiver.is_a?(Prism::LocalVariableReadNode) && top_statement?(d) && fresh?(d.receiver)

      f = d.name.to_s
      raise GiveUp if code.match?(SEEN) || !f.match?(/\A[a-z_]\w*\z/) || [Array, Hash].any? { _1.method_defined?(d.name) } || %w[initialize method_missing to_str to_ary to_hash to_proc to_int to_sym to_path to_io to_open coerce].include?(f)
      raise GiveUp if (@src.byteslice(0, d.location.start_offset) + @src.byteslice(d.location.end_offset..)).match?(/(?<![\w@$])#{f}(?!\w)/n)

      @edits[d] = -> { "nil#{lines(d)}" }
    end

    # トップレベルで1度だけ、配列・Hash・文字列のリテラルを入れた変数か
    def fresh?(v)
      writes = @nodes.select { |x| x.respond_to?(:name) && x.name == v.name && x.class.name.match?(/LocalVariable\w*(?:Write|Target)|Parameter/) }
      writes.size == 1 && writes[0].is_a?(Prism::LocalVariableWriteNode) && @parent[@parent[writes[0]]].is_a?(Prism::ProgramNode) && [Prism::ArrayNode, Prism::HashNode].include?(writes[0].value.class)
    end

    # `a.is_a?(a.singleton_class)`・`a.instance_of?(a.singleton_class)`
    def own_singleton(n, as)
      s = as[0]
      return unless n.receiver.is_a?(Prism::LocalVariableReadNode) && s.is_a?(Prism::CallNode) && s.name == :singleton_class && s.receiver.is_a?(Prism::LocalVariableReadNode) && s.arguments.nil? && s.block.nil? && n.block.nil?

      @edits[n] = -> { n.name == :instance_of? ? "false" : "true" } if s.receiver.name == n.receiver.name && fresh?(s.receiver) && method_names.none? { |m| %i[is_a? kind_of? instance_of? singleton_class].include?(m) }
    end

    # --- `[A, B].each { |k| k.class_eval("def f = 1") }` ---

    def each_class(n)
      ks = n.receiver.is_a?(Prism::ArrayNode) ? n.receiver.elements : []
      b = n.block
      return unless ks.any? && ks.all?(Prism::ConstantReadNode) && b.parameters.is_a?(Prism::BlockParametersNode) && b.body.is_a?(Prism::StatementsNode)

      ps = b.parameters.parameters
      evals = b.body.body
      return unless evals.any? { |c| c.is_a?(Prism::CallNode) && %i[class_eval module_eval].include?(c.name) }
      raise GiveUp unless top_statement?(n) && b.locals.size == 1 && ps && ps.requireds.size == 1 && ps.compact_child_nodes.size == 1 && ks.map(&:name).uniq.size == ks.size
      raise GiveUp unless evals.all? { |c| c.is_a?(Prism::CallNode) && %i[class_eval module_eval].include?(c.name) && c.block.nil? && c.receiver.is_a?(Prism::LocalVariableReadNode) && c.arguments&.arguments&.size == 1 && c.arguments.arguments[0].is_a?(Prism::StringNode) }
      raise GiveUp if heredocs_in?(n)

      @edits[n] = -> { "#{ks.map { |k| evals.map { |c| "#{k.name}.#{c.name}(#{text(c.arguments)})" }.join("; ") }.join("; ")}#{lines(n, *evals)}" }
    end

    # --- super ---

    # 必須でない引数の後ろに必須の引数がある def の、引数を書かない super。渡すのは、引数の今の値
    def written_super(n)
      d = enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)
      ps = d.parameters if d.is_a?(Prism::DefNode)
      return if ps.nil? || ps.posts.empty?
      raise GiveUp unless n.block.nil? && ps.keywords.empty? && ps.keyword_rest.nil? && ps.block.nil? && (ps.rest.nil? || ps.rest.is_a?(Prism::RestParameterNode) && ps.rest.name) && (ps.requireds + ps.posts).all?(Prism::RequiredParameterNode)

      @edits[n] = -> { "super(#{[*ps.requireds, *ps.optionals].map(&:name).push(*("*#{ps.rest.name}" if ps.rest), *ps.posts.map(&:name)).join(", ")})" }
    end

    # `def f(a, ...) = a` のように、受け取った残りの引数をどこにも渡さない `...`。`*, **` と書いても、受け取る引数は同じ
    def unused_forward(d)
      rest = d.parameters&.keyword_rest
      return unless rest.is_a?(Prism::ForwardingParameterNode) && !code.match?(/\.parameters\b/n)
      return if descendants(d).any? { |x| x.is_a?(Prism::ForwardingArgumentsNode) || x.is_a?(Prism::ForwardingSuperNode) }

      @edits[rest] = -> { "*, **" }
    end

    # `class B < A; def self.f(...) = super; end`。A の f が self を使わず、数の決まった引数だけを取るなら、`A.f(a, b)` と同じ
    def class_super(d)
      return unless d.parameters&.keyword_rest.is_a?(Prism::ForwardingParameterNode)

      ss = descendants(d).select { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) }
      return if ss.empty?

      c = @parent[@parent[d]]
      up = @nodes.grep(Prism::ClassNode).select { |x| x.constant_path.is_a?(Prism::ConstantReadNode) && c.is_a?(Prism::ClassNode) && x.name.to_s == c.superclass&.slice }
      f = up[0]&.body&.body&.find { |x| x.is_a?(Prism::DefNode) && x.name == d.name && x.receiver.is_a?(Prism::SelfNode) }
      raise GiveUp unless ss.size == 1 && up.size == 1 && f && @nodes.grep(Prism::DefNode).count { |x| x.name == d.name } == 2 && !BUILTIN[d.name]
      raise GiveUp if code.match?(/\b(?:prepend|extend|singleton_class|define_singleton_method|undef|undef_method|remove_method|alias|alias_method|caller|send|__send__|public_send|method|eval|binding|private_class_method)\b|<<\s*self/n)

      ps = f.parameters
      raise GiveUp unless ps && ps.compact_child_nodes.all?(Prism::RequiredParameterNode)
      raise GiveUp if descendants(f).any? { |x| x.is_a?(Prism::SelfNode) && !x.equal?(f.receiver) || x.is_a?(Prism::CallNode) && x.receiver.nil? || x.is_a?(Prism::YieldNode) || x.class.name.match?(/Super|InstanceVariable|ClassVariable|ConstantRead/) }

      front, last = ss[0].is_a?(Prism::SuperNode) ? [ss[0].arguments&.arguments || [], nil].then { |as, _| [as[0..-2], as[-1]] } : [[], nil]
      raise GiveUp if ss[0].is_a?(Prism::SuperNode) && !last.is_a?(Prism::ForwardingArgumentsNode) || front.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }
      raise GiveUp if descendants(d).count { |x| x.is_a?(Prism::ForwardingArgumentsNode) } > (last ? 1 : 0)

      # 数の合わない呼び出しの例外は、文面の数がずれる
      rest = ps.requireds.size - front.size
      calls = @nodes.grep(Prism::CallNode).select { |x| x.name == d.name }
      raise GiveUp unless rest >= 0 && calls.all? { |x| x.receiver.is_a?(Prism::ConstantReadNode) && x.block.nil? && !x.safe_navigation? && plain_count(x) == (x.receiver.name == c.name ? rest : ps.requireds.size) }

      names = Array.new(rest) { temp }
      @edits[d.parameters] = -> { names.empty? ? "" : names.join(", ") }
      @edits[ss[0]] = -> { "#{up[0].name}.#{d.name}(#{[*front.map { text(_1) }, *names].join(", ")})" }
    end

    # 引数の数。`*xs` やキーワードがあれば nil
    def plain_count(c)
      as = c.arguments&.arguments || []
      as.size if as.none? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].include?(a.class) }
    end

    # `catch { |t| … }`。t を、その場の `throw t` にだけ使うもの。名前で待つと、同じ catch が入れ子に動いているときに内側に届くので、
    # throw がブロックの中にあるなら、catch は1度しか通らないところに限る
    def untagged(n)
      ps = n.block.parameters
      k = ps.parameters&.requireds&.first if ps.is_a?(Prism::BlockParametersNode)
      raise GiveUp unless @nodes.grep(Prism::DefNode).none? { |d| %i[catch throw].include?(d.name) }
      raise GiveUp unless ps.nil? || k.is_a?(Prism::RequiredParameterNode) && ps.parameters.compact_child_nodes.size == 1

      once = enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::WhileNode, Prism::UntilNode, Prism::ForNode).nil?
      descendants(n.block).each do |x|
        raise GiveUp if x.is_a?(Prism::ItLocalVariableReadNode)
        next unless k && x.respond_to?(:name) && x.name == k.name && x.class.name.include?("LocalVariable")

        a = @parent[x]
        c = @parent[a] if a.is_a?(Prism::ArgumentsNode) && a.arguments[0].equal?(x)
        raise GiveUp unless c.is_a?(Prism::CallNode) && c.receiver.nil? && c.name == :throw
        raise GiveUp unless once || enclosing(c, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode).equal?(n.block)
      end
      tag = temp
      @edits[n] = -> { "catch(:#{tag}) #{text(n.block)}" }
    end

    def top_statement?(n) = @parent[@parent[n]].is_a?(Prism::ProgramNode) && !@root.statements.body.last.equal?(n)

    # トップレベルの `public def f`。どの値からも呼べる
    def public_def(n, d)
      raise GiveUp unless top_statement?(n) && d.receiver.nil?

      @edits[n] = -> { "class Object; #{text(d)}; end" }
    end

    # トップレベルの `def f` の後の `public :f` と、`public` の後の def
    def public_names(n, as)
      body = @root.statements.body
      at = body.index { _1.equal?(n) }
      ds = as.empty? ? following_defs(n, body.drop(at + 1)) : preceding_defs(as, body.first(at))
      ds.each { |d| @edits[d] = -> { "class Object; #{inner(d)}; end" } }
      @edits[n] = -> { "nil" }
    end

    def preceding_defs(as, before)
      raise GiveUp unless as.all? { |a| a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) }

      as.map do |a|
        ds = @nodes.grep(Prism::DefNode).select { |d| d.name.to_s == a.unescaped && enclosing(d, Prism::ClassNode, Prism::ModuleNode).nil? }
        # public が付くまでは private。間で呼ぶかもしれない文があれば読まない
        i = before.index { _1.equal?(ds[0]) }
        raise GiveUp unless ds.size == 1 && i && ds[0].receiver.nil? && !@edits[ds[0]] && before.drop(i).all? { |s| s.is_a?(Prism::DefNode) || s.is_a?(Prism::CallNode) && s.name == :public && s.receiver.nil? }

        ds[0]
      end
    end

    def following_defs(_, after)
      mark = ->(s) { s.is_a?(Prism::CallNode) && s.receiver.nil? && s.arguments.nil? && %i[private public].include?(s.name) }
      after = after.take_while { |s| !mark.(s) }
      ds = after.grep(Prism::DefNode).select { _1.receiver.nil? }
      names = ds.map(&:name)
      # 条件の中や、ほかのメソッドの中の def も public になる
      raise GiveUp if ds.any? { @edits[_1] } || @nodes.grep(Prism::DefNode).any? { |d| ds.none? { _1.equal?(d) } && d.receiver.nil? && enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).nil? && (names.include?(d.name) || !top_statement?(d)) }

      ds
    end

    # トップレベルの `define_method(:f) { … }`。外側の変数は、ファイルのどこでも同じ1つの変数ならグローバル変数にする
    def top_method(n, as)
      b = n.block
      ps = b.parameters
      raise GiveUp unless top_statement?(n) && as.size == 1 && (as[0].is_a?(Prism::SymbolNode) || as[0].is_a?(Prism::StringNode)) && as[0].unescaped.match?(/\A[a-z_]\w*[?!]?\z/)
      raise GiveUp unless ps.nil? || ps.is_a?(Prism::BlockParametersNode) && ps.locals.empty?
      raise GiveUp if heredocs_in?(n) || b.body && !b.body.is_a?(Prism::StatementsNode)

      inside = descendants(b)
      raise GiveUp if inside.any? { |x| OUTER.include?(x.class) || x.is_a?(Prism::ItLocalVariableReadNode) || x.is_a?(Prism::CallNode) && x.receiver.nil? && %i[block_given? binding eval local_variables __method__ proc lambda].include?(x.name) }

      own = inside.flat_map { |x| [Prism::BlockNode, Prism::LambdaNode].include?(x.class) ? x.locals : [] }
      outer = inside.select { |x| x.is_a?(Prism::LocalVariableReadNode) || x.class.name.match?(/LocalVariable\w*(?:Write|Target)/) }.map(&:name).uniq - own
      f = as[0].unescaped
      # 外側の変数も、受け手のある呼び出しもなければ、DefineMethodPass がふつうの def にする
      return if outer.empty? && @nodes.grep(Prism::CallNode).none? { |x| x.receiver && x.name.to_s == f }
      raise GiveUp if @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |x| (x.is_a?(Prism::SymbolNode) || x.is_a?(Prism::StringNode)) && !x.equal?(as[0]) && x.unescaped.b == f.b }

      outer.each { |v| shared(v) }
      list = ps&.parameters
      @edits[n] = -> { "class Object; def #{as[0].unescaped}#{"(#{text(list)})" if list}; #{text(b.body) if b.body}; end; #{lines(n, list, b.body)}end" }
    end

    # n の改行のうち、parts の文面に残らないもの
    def lines(n, *parts) = "\n".b * (n.slice.count("\n") - parts.compact.sum { _1.slice.count("\n") })

    # トップレベルの変数 v を、グローバル変数にする
    def shared(v)
      @shared ||= {}
      @shared[v] ||= begin
        raise GiveUp if @nodes.any? { |x| x.respond_to?(:locals) && !x.is_a?(Prism::ProgramNode) && x.locals.include?(v) } || code.match?(/\b(?:binding|eval|local_variables)\b/n)

        g = "$#{temp}_#{v}"
        @nodes.each do |x|
          next unless x.respond_to?(:name) && x.name == v && x.class.name.include?("LocalVariable")
          raise GiveUp if @parent[x].is_a?(Prism::ImplicitNode) || @parent[x].is_a?(Prism::MatchWriteNode)

          @edits[x] = -> { g + render(x.location.start_offset + v.to_s.bytesize, x.location.end_offset, x.compact_child_nodes) }
        end
        g
      end
    end

    # --- `$_` と `$0` ---

    # `#!ruby -n` で動かすファイルの `$_` は、読んだ行
    def global(n)
      case n.name
      when :$_ then @edits[n] = -> { "nil" } unless code.match?(READS) || @src.match?(/\A#!.*\s-/n) || @nodes.any? { |x| x.respond_to?(:name) && x.name == :$_ && !x.is_a?(Prism::GlobalVariableReadNode) }
      when :$0
        up = @parent[@parent[n]]
        @edits[up] = -> { "true" } if up.is_a?(Prism::CallNode) && up.name == :=== && up.receiver.is_a?(Prism::ConstantReadNode) && up.receiver.name == :String && method_names.none?(:===)
      end
    end
  end

  # 組み込みのクラスに足した def の中で読む `@x`。ファイルのどこにも `@x` に入れるところがなければ nil
  # （docs/decisions/2026-12-25-plain-forms.md）
  class UnsetPass < Pass
    private

    def plan
      return if code.match?(/\b(?:instance_variable_set|attr_writer|attr_accessor|attr|eval|binding|Marshal|instance_eval|instance_exec|class_eval|class_exec|define_method)\b/n)

      writes = @nodes.select { |n| n.class.name.match?(/InstanceVariable\w*(?:Write|Target)/) }
      named = writes.map(&:name)
      written = writes.reject { own_object?(_1) }.map(&:name)
      @nodes.grep(Prism::InstanceVariableReadNode).each do |n|
        next unless n.is_a?(Prism::InstanceVariableReadNode)
        next unless (c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)) && enclosing(n, Prism::DefNode) && c.constant_path.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(c.name)
        # Object や Module などのメソッドは、このファイルのクラスのオブジェクトや、クラスの値にも届く
        next if (%i[Object BasicObject Kernel Module Class Comparable Enumerable].include?(c.name) ? named : written).include?(n.name)

        d = enclosing(n, Prism::DefinedNode)
        d ? @edits[d] = -> { "nil" } : @edits[n] = -> { "nil" }
      end
    end

    # 組み込みのクラスを継承しない、このファイルのクラスの中か。その `@x` は、組み込みの値のものではない
    def own_object?(n)
      c = enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)
      c.is_a?(Prism::ClassNode) && c.superclass.nil? && c.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.name) && @nodes.grep(Prism::ClassNode).none? { |x| x.superclass && x.name == c.name }
    end
  end
end
