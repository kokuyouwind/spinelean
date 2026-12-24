# frozen_string_literal: true

module SourceRewrite
  # モジュールの本体に書いた include・extend・module_function・private・attr_reader を、意味論が読む形にする
  # （docs/decisions/2026-12-23-module-rewrite.md）。include されるモジュールとされるクラスは、どれもこのファイルに書いたものに限る。
  module ModuleForms
    # include の順やメソッドの一覧、モジュール自身の値を見せるもの
    REFLECTION = /\b(?:ancestors|included_modules|include\?|instance_methods|public_methods|singleton_methods|private_instance_methods|public_instance_methods|methods|method|instance_method|public_instance_method|define_method|define_singleton_method|method_missing|respond_to_missing\?|respond_to\?|singleton_class|instance_variables|instance_variable_get|instance_variable_set|instance_variable_defined\?|remove_instance_variable|class_eval|module_eval|instance_eval|instance_exec|class_exec|module_exec|const_get|send|__send__|public_send|prepend|undef|undef_method|remove_method|alias_method|refine|ObjectSpace|Marshal|dup|clone|Ractor|binding|eval|super_method|source_location)(?!\w)/n

    private

    def space?(n) = n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)

    def statements(n) = n.body.is_a?(Prism::StatementsNode) ? n.body.body : []

    # レシーバも引数もブロックもない `module_function` など
    def bare?(s, *names) = call?(s, *names) && s.arguments.nil?

    def call?(s, *names) = s.is_a?(Prism::CallNode) && names.include?(s.name) && s.receiver.nil? && s.block.nil?

    def arguments(s) = s.arguments&.arguments || []

    # トップレベルに1度だけ書いた、名前つきのクラス・モジュール
    def spaces
      @spaces ||= begin
        all = @nodes.select { space?(_1) }
        top = all.select { |n| @parent[@parent[n]].is_a?(Prism::ProgramNode) && n.constant_path.is_a?(Prism::ConstantReadNode) && (n.body.nil? || n.body.is_a?(Prism::StatementsNode)) }
        raise GiveUp unless all.size == top.size && top.map(&:name).uniq.size == top.size && top.none? { CORE_NAMES.include?(_1.name) }

        top.to_h { [_1.name, _1] }
      end
    end

    # 文を消した文面（改行だけ残す）
    def blank(n) = "\n" * n.slice.b.count("\n")

    def singleton_text(d)
      at = d.name_loc.start_offset
      @src.byteslice(d.location.start_offset, at - d.location.start_offset) + "self." + render(at, d.location.end_offset, d.compact_child_nodes)
    end
  end

  # `def self.included(base); base.extend(K); end` を持つモジュールの include を、`include M; extend M::K` にする
  class HookPass < Pass
    include ModuleForms

    private

    def plan
      hooks = @nodes.select { |n| n.is_a?(Prism::DefNode) && HOOKS.include?(n.name) }
      return if hooks.empty? || code.match?(REFLECTION)
      return unless hooks.all? { |d| d.name == :included && d.receiver.is_a?(Prism::SelfNode) && @parent[@parent[d]].is_a?(Prism::ModuleNode) }

      targets = hooks.to_h { |d| [@parent[@parent[d]].name, extended(d)] }
      return if targets.size != hooks.size || targets.value?(nil) || @nodes.count { |n| space?(n) && targets.key?(n.name) } != targets.size

      incs = @nodes.select { |n| n.is_a?(Prism::CallNode) && n.name == :include && arguments(n).any? { |a| a.respond_to?(:name) && targets.key?(a.name) } }
      # モジュールへの include では、フックに渡るのはモジュール
      return unless incs.all? { |c| c.receiver.nil? && arguments(c).size == 1 && @parent[@parent[c]].is_a?(Prism::ClassNode) }

      hooks.each { |d| @edits[d] = -> { blank(d) } }
      incs.each { |c| @edits[c] = -> { a = arguments(c)[0]; "#{inner(c)}; #{targets[a.name].map { |k| "extend #{a.slice}::#{k}" }.join("; ")}" } }
    end

    # フックが `base.extend(K)` だけなら、K の名前の並び。K はそのモジュールの中に書いたモジュール
    def extended(d)
      ps = d.parameters
      return nil unless ps && ps.requireds.size == 1 && ps.compact_child_nodes.size == 1 && ps.requireds[0].is_a?(Prism::RequiredParameterNode)

      own = statements(@parent[@parent[d]]).grep(Prism::ModuleNode).map(&:name)
      names = statements(d).map do |s|
        a = s.is_a?(Prism::CallNode) && s.name == :extend && s.receiver.is_a?(Prism::LocalVariableReadNode) && s.receiver.name == ps.requireds[0].name ? arguments(s) : []
        a.size == 1 && a[0].is_a?(Prism::ConstantReadNode) && own.include?(a[0].name) ? a[0].name : nil
      end
      names.empty? || names.include?(nil) ? nil : names
    end
  end

  # `class << self` の中の attr_reader・attr_accessor を def に直す。代入のメソッドは `C.x = v` の形の呼び出しごと、ふつうの名前にする
  class AccessorPass < Pass
    include ModuleForms

    private

    def plan
      attrs = @nodes.grep(Prism::SingletonClassNode).flat_map { |c| c.expression.is_a?(Prism::SelfNode) ? statements(c).select { |s| call?(s, :attr_reader, :attr_writer, :attr_accessor) } : [] }
      return if attrs.empty? || code.match?(REFLECTION)
      return unless attrs.all? { |s| arguments(s).any? && arguments(s).all?(Prism::SymbolNode) }

      writers = attrs.reject { _1.name == :attr_reader }.flat_map { |s| arguments(s).map { |a| [a.unescaped, @parent[@parent[@parent[@parent[s]]]]] } }
      @writers = writers.to_h
      # 書き込む呼び出しが、どれもそのクラス自身へのものか
      return if @writers.size != writers.size || @writers.any? { |_, k| !space?(k) }

      writes = @nodes.select { |n| @writers.key?(written(n)) }
      return unless writes.all? { |n| to_class?(n, @writers[written(n)]) }
      return if @nodes.any? { |n| (n.is_a?(Prism::DefNode) && @writers.key?(n.name.to_s.delete_suffix("=")) && n.name.end_with?("=")) || (n.is_a?(Prism::SymbolNode) && n.unescaped.end_with?("=") && @writers.key?(n.unescaped[0..-2])) }

      attrs.each { |s| @edits[s] = -> { arguments(s).flat_map { |a| accessor(s.name, a.unescaped) }.join("; ") } }
      writes.each { |n| @edits[n] = -> { write(n) } }
    end

    # n が呼ぶ代入のメソッドの名前（`x=` の x）
    def written(n)
      case n
      when Prism::CallNode then n.attribute_write? && n.name.match?(/\A\w+=\z/) ? n.name.to_s.delete_suffix("=") : nil
      when Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode, Prism::CallTargetNode then (n.respond_to?(:write_name) ? n.write_name : n.name).to_s.delete_suffix("=")
      end
    end

    def to_class?(n, k)
      return false if n.is_a?(Prism::CallTargetNode) || heredocs_in?(n) || n.safe_navigation?
      return n.receiver.name == k.name && @nodes.count { |x| space?(x) && x.name == k.name } == 1 if n.receiver.is_a?(Prism::ConstantReadNode)
      return false unless n.receiver.is_a?(Prism::SelfNode) || n.receiver.nil?

      d = enclosing(n, Prism::DefNode)
      !d.nil? && singleton_def?(d) && enclosing(d, Prism::ClassNode, Prism::ModuleNode).equal?(k)
    end

    def accessor(kind, x)
      (kind == :attr_writer ? [] : ["def #{x}; @#{x}; end"]) + (kind == :attr_reader ? [] : ["def #{PREFIX}set_#{x}(v); @#{x} = v; end"])
    end

    def write(n)
      r = text(n.receiver)
      x = written(n)
      return "#{r}.#{PREFIX}set_#{x}(#{text(n.arguments.arguments[0])})" if n.is_a?(Prism::CallNode)

      v = "(#{text(n.value)})"
      case n
      when Prism::CallOrWriteNode then "(#{r}.#{x} || #{r}.#{PREFIX}set_#{x}(#{v}))"
      when Prism::CallAndWriteNode then "(#{r}.#{x} && #{r}.#{PREFIX}set_#{x}(#{v}))"
      else "#{r}.#{PREFIX}set_#{x}(#{r}.#{x} #{n.binary_operator} #{v})"
      end
    end
  end

  # モジュールのメソッドと、Enumerable を include するクラスの each の `&b` を、yield に直す。
  #
  #   def each(&b) = @xs.each(&b)      def each = @xs.each { |x| yield(x) }
  #   def f(&b) = b.call(1)            def f = yield(1)
  class YieldPass < Pass
    include ModuleForms

    # 値を1つずつブロックに渡す組み込みのメソッド
    ONE = %i[each map collect select filter reject each_entry times upto downto step reverse_each flat_map each_char each_line each_byte each_key each_value find detect any? all? none? count sum sort_by min_by max_by group_by partition filter_map take_while drop_while each_index].freeze

    private

    def plan
      # 引数の並びを見せるもの
      return if code.match?(/\b(?:parameters|binding|eval|local_variables|define_method|instance_method|source_location)\b/n)
      # ブロックを引数にとると見えるもの、ブロックの self を変えるもの、block_given? のないオブジェクト
      return if code.match?(/\b(?:instance_eval|instance_exec|class_eval|class_exec|module_eval|module_exec|define_singleton_method|BasicObject)\b/n) || (code.match?(/\bmethod\(/n) && code.match?(/\binspect\b/n))

      # `xs.each(&b)` は、b の引数の数や、値をいくつ渡すかで動きが変わる
      # `each_with_index.map(&b)` の b には値が2つ渡る
      pairs = @nodes.any? { |n| n.is_a?(Prism::CallNode) && n.block.nil? && %i[each_with_index with_index each_with_object with_object].include?(n.name) }
      # Hash の select などは、キーと値の2つを渡す
      @hashes = @nodes.any?(Prism::HashNode) || code.match?(/\b(?:Hash|to_h|group_by|tally|ENV)\b/n)
      @counted = pairs || code.match?(/\b(?:lambda|curry|Proc|proc)\b|->/n) || @nodes.any? { |n| n.is_a?(Prism::YieldNode) && arguments(n).size != 1 }

      @nodes.grep(Prism::DefNode).each do |d|
        b = d.parameters&.block
        next unless b&.name

        uses = descendants(d).select { |n| n.respond_to?(:name) && n.class.name.include?("LocalVariable") && n.name == b.name }
        next if descendants(d).any? { |n| n.is_a?(Prism::DefNode) && !n.equal?(d) || n.is_a?(Prism::ForwardingSuperNode) || n.is_a?(Prism::SuperNode) }
        next unless uses.all? { |u| u.is_a?(Prism::LocalVariableReadNode) && rewritable?(u) }
        # ブロックがあるかを聞くだけなら、`yield` はそのまま残る
        passed = uses.select { |u| @parent[u].is_a?(Prism::BlockArgumentNode) }
        given = blocks_given?(d, b)
        next unless uses.all? { |u| asked?(u) } && yields?(d) || (target?(d) && (given || uses.all? { |u| asked?(u) || passed.include?(u) }) && !(@counted && passed.any? { |u| !own_call?(@parent[@parent[u]]) }))

        uses.each { |u| rewrite(u, given) }
        ps = d.parameters
        @edits[ps] = -> { others = ps.compact_child_nodes - [b]; others.empty? ? "" : render(ps.location.start_offset, others.last.location.end_offset, others) }
      end
    end

    def target?(d)
      m = @parent[@parent[d]]
      return true if m.is_a?(Prism::ModuleNode) || (m.is_a?(Prism::ClassNode) && d.receiver.is_a?(Prism::SelfNode))

      m.is_a?(Prism::ClassNode) && d.name == :each && statements(m).any? { |s| call?(s, :include) && arguments(s).any? { |a| a.is_a?(Prism::ConstantReadNode) && a.name == :Enumerable } }
    end

    def yields?(d) = !d.body.nil? && descendants(d.body).any? { |n| n.is_a?(Prism::YieldNode) || (n.is_a?(Prism::CallNode) && n.receiver.nil? && n.name == :block_given?) }

    # ブロックがあるかを聞くだけの使い方か
    def asked?(u)
      par = @parent[u]
      par.is_a?(Prism::CallNode) ? par.name == :nil? : !par.is_a?(Prism::BlockArgumentNode)
    end

    # ブロックなしの呼び出しがないか、ブロックがなければ先に戻る。asked は調べている途中の def の名前
    def blocks_given?(d, b, asked = [])
      first = statements(d).first
      guarded = first.is_a?(Prism::UnlessNode) || first.is_a?(Prism::IfNode) ? first.slice.b.match?(/\A\s*return\b.*\bunless (?:block_given\?|#{b.name})\z/n) : false
      return true if guarded || asked.include?(d.name)

      @nodes.none? { |n| (n.is_a?(Prism::CallNode) && n.name == d.name && !block_shown?(n, asked + [d.name])) || (n.is_a?(Prism::SymbolNode) && n.unescaped == d.name.to_s) }
    end

    # ブロックを渡すことが文面から決まるか。`&x` の x は nil かもしれないので、いつもブロックを渡されるメソッドの `&x` だけ
    def block_shown?(c, asked)
      return !c.block.nil? unless c.block.is_a?(Prism::BlockArgumentNode)

      x = c.block.expression
      return x.is_a?(Prism::SymbolNode) || x.is_a?(Prism::LambdaNode) unless x.is_a?(Prism::LocalVariableReadNode)

      d = enclosing(c, Prism::DefNode)
      b = d&.parameters&.block
      return false unless b && b.name == x.name && descendants(d).none? { |n| n.respond_to?(:name) && n.name == x.name && !n.equal?(b) && n.class.name.match?(/LocalVariable(?!Read)|Parameter/) }

      blocks_given?(d, b, asked)
    end

    def rewritable?(u)
      par = @parent[u]
      case par
      when Prism::BlockArgumentNode
        c = @parent[par]
        return false unless c.is_a?(Prism::CallNode) && !heredocs_in?(c) && !c.safe_navigation?

        own_call?(c) ? !own_count.nil? : ONE.include?(c.name) && !(@hashes && %i[select filter reject].include?(c.name)) && c.receiver && !c.receiver.is_a?(Prism::SelfNode)
      when Prism::CallNode
        par.receiver&.equal?(u) && ((par.name == :call && par.block.nil? && arguments(par).none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) } && !par.safe_navigation?) || (par.name == :nil? && arguments(par).empty?))
      when Prism::IfNode, Prism::UnlessNode then par.predicate.equal?(u)
      else false
      end
    end

    # このファイルの def だけに届く呼び出しか（組み込みのメソッドにない名前）
    def own_call?(c) = !BUILTIN[c.name] && @nodes.any? { |n| n.is_a?(Prism::DefNode) && n.name == c.name }

    # このファイルのメソッドがブロックに渡す値の数。どこでも同じでなければ nil
    def own_count
      return @own_count if defined?(@own_count)

      blocks = @nodes.grep(Prism::DefNode).filter_map { |d| d.parameters&.block&.name }
      gives = @nodes.select { |n| n.is_a?(Prism::YieldNode) || (n.is_a?(Prism::CallNode) && n.name == :call && n.receiver.is_a?(Prism::LocalVariableReadNode) && blocks.include?(n.receiver.name)) }
      others = @nodes.any? { |n| n.is_a?(Prism::BlockArgumentNode) && n.expression.is_a?(Prism::LocalVariableReadNode) && blocks.include?(n.expression.name) && @parent[n].is_a?(Prism::CallNode) && !own_call?(@parent[n]) }
      sizes = gives.map { |n| arguments(n).any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) } ? nil : arguments(n).size }
      sizes << 1 if others
      @own_count = sizes.uniq.size == 1 ? sizes[0] : nil
    end

    def rewrite(u, given)
      par = @parent[u]
      case par
      when Prism::BlockArgumentNode
        c = @parent[par]
        xs = Array.new(own_call?(c) ? own_count : 1) { temp }
        block = xs.empty? ? "{ yield }" : "{ |#{xs.join(", ")}| yield(#{xs.join(", ")}) }"
        @edits[c] = lambda do
          call = "#{render(c.location.start_offset, c.arguments ? c.arguments.location.end_offset : c.message_loc.end_offset, [c.receiver, c.arguments].compact)}#{")" if c.arguments && c.opening_loc}"
          # ブロックなしで呼ばれうるなら、ブロックも渡さない
          call = "#{render(c.location.start_offset, c.message_loc.end_offset, [c.receiver].compact)}(#{text(c.arguments)})" if c.arguments && !c.opening_loc && !c.name.end_with?("=")
          given ? "#{call} #{block}" : "(block_given? ? #{call} #{block} : #{call})"
        end
      when Prism::CallNode
        @edits[par] = par.name == :nil? ? -> { "(!block_given?)" } : -> { arguments(par).empty? ? "(yield)" : "yield(#{arguments(par).map { |a| text(a) }.join(", ")})" }
      else @edits[u] = -> { "block_given?" }
      end
    end
  end

  # モジュールの中の include をクラスの側に移し、extend・module_function・`extend self` を `def self.f` に、attr_reader を def に直す
  class ModulePass < Pass
    include ModuleForms
    include OneLine

    private

    def plan
      return if @nodes.none?(Prism::ModuleNode) || code.match?(REFLECTION) || @nodes.grep(Prism::DefNode).any? { HOOKS.include?(_1.name) }

      @mixed = @nodes.select { |n| n.is_a?(Prism::CallNode) && %i[include extend].include?(n.name) }
      # include・extend は、クラス・モジュールの本体に直接書いた、このファイルのモジュールのものだけ
      return unless @mixed.all? { |c| mixin?(c) }

      flatten_includes
      extend_modules
      spaces.each_value { |m| m.is_a?(Prism::ModuleNode) ? module_body(m) : hide(m) }
    rescue GiveUp
      @edits.clear
    end

    def mixin?(c)
      host = @parent[@parent[c]]
      host = nil if host.is_a?(Prism::BlockNode) && !struct_block?(host)
      return false unless c.receiver.nil? && c.block.nil? && (space?(host) || host.is_a?(Prism::BlockNode)) && arguments(c).any?

      arguments(c).all? do |a|
        next c.name == :extend && host.is_a?(Prism::ModuleNode) && arguments(c).size == 1 if a.is_a?(Prism::SelfNode)

        a.is_a?(Prism::ConstantReadNode) && (spaces[a.name].is_a?(Prism::ModuleNode) || (c.name == :include && %i[Comparable Enumerable].include?(a.name)))
      end
    end

    def struct_block?(b)
      c = @parent[b]
      c.is_a?(Prism::CallNode) && c.receiver.is_a?(Prism::ConstantReadNode) && { new: :Struct, define: :Data }[c.name] == c.receiver.name
    end

    # n の本体の include の、include する順に並べたモジュールの名前
    def included(n)
      statements(n).select { call?(_1, :include) }.flat_map { |c| arguments(c).reverse.map(&:name) }
    end

    # m を include すると入るモジュールの、遠い方からの並び
    def chain(m, seen = [])
      raise GiveUp if seen.include?(m)
      return [m] unless spaces[m]

      (included(spaces[m]).flat_map { chain(_1, seen + [m]) } + [m]).uniq
    end

    # `module A; include B; end; class C; include A; end` は `class C; include B; include A; end`
    def flatten_includes
      nested = spaces.values.grep(Prism::ModuleNode).select { included(_1).any? }
      return if nested.empty?
      # モジュールどうしの関係を見る書き方（`A < B`・`A.name` など）と、extend したときの並びは扱わない
      raise GiveUp if @mixed.any? { |c| c.name == :extend && arguments(c).any? { |a| a.is_a?(Prism::SelfNode) ? nested.include?(@parent[@parent[c]]) : nested.map(&:name).include?(a.name) } }
      raise GiveUp if nested.any? { |m| borrowed_constant?(m) }

      nested.each { |m| statements(m).each { |c| @edits[c] = -> { "" } if call?(c, :include) } }
      @mixed.each do |c|
        host = @parent[@parent[c]]
        next if c.name == :extend || host.is_a?(Prism::ModuleNode)

        list = arguments(c).reverse.flat_map { chain(_1.name) }.uniq
        # 前の include と、上のクラスにすでに入っているものは入らない
        before = statements(host).take_while { !_1.equal?(c) }.select { call?(_1, :include) }.flat_map { |x| arguments(x).reverse.flat_map { |a| chain(a.name) } }
        list -= before + (host.is_a?(Prism::ClassNode) ? inherited_modules(host) : [])
        @edits[c] = -> { list.map { "include #{_1}" }.join("; ") } unless list == arguments(c).map(&:name) && list.size == 1
      end
    end

    # モジュール m が include で得た定数を、m の中か `m::K` で読んでいるか（include をクラスの側に移すと見えなくなる）
    def borrowed_constant?(m)
      names = (chain(m.name) - [m.name]).filter_map { spaces[_1] }.flat_map { statements(_1).grep(Prism::ConstantWriteNode).map(&:name) }
      return false if names.empty?

      descendants(m).any? { |n| n.is_a?(Prism::ConstantReadNode) && names.include?(n.name) } ||
        @nodes.any? { |n| n.is_a?(Prism::ConstantPathNode) && names.include?(n.name) && n.parent.is_a?(Prism::ConstantReadNode) && n.parent.name == m.name }
    end

    def inherited_modules(k)
      s = k.superclass
      return [] unless s.is_a?(Prism::ConstantReadNode) && spaces[s.name].is_a?(Prism::ClassNode)

      included(spaces[s.name]).flat_map { chain(_1) } + inherited_modules(spaces[s.name])
    end

    # `extend M` は、M の def を `def self.f` にして並べる
    def extend_modules
      @mixed.each do |c|
        next unless c.name == :extend && !arguments(c)[0].is_a?(Prism::SelfNode)

        host = @parent[@parent[c]]
        raise GiveUp unless space?(host) && arguments(c).size == 1 && @nodes.none? { |n| n.is_a?(Prism::ClassNode) && n.superclass.is_a?(Prism::ConstantReadNode) && n.superclass.name == host.name && host.is_a?(Prism::ClassNode) }

        m = spaces[arguments(c)[0].name]
        defs = statements(m)
        raise GiveUp unless defs.all? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? && descendants(d).none? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) || x.class.name.include?("Constant") && !spaces[x.name] && !CORE_NAMES.include?(x.name) } }

        # 値として見える M（`M === C` など）と、M のメソッドへの super
        raise GiveUp if @nodes.any? { |n| n.is_a?(Prism::ConstantReadNode) && n.name == m.name && !@mixed.include?(@parent[@parent[n]]) && !m.constant_path.equal?(n) }
        raise GiveUp if @nodes.any? { |x| (x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode)) && defs.map(&:name).include?(enclosing(x, Prism::DefNode)&.name) }

        # 自分で定義した def self.f が先に見つかる。ほかの extend と重なる名前は扱わない
        own = statements(host).select { |d| d.is_a?(Prism::DefNode) && d.receiver }.map(&:name)
        other = @mixed.select { |x| x.name == :extend && !x.equal?(c) && @parent[@parent[x]].equal?(host) && !arguments(x)[0].is_a?(Prism::SelfNode) }.flat_map { |x| statements(spaces[arguments(x)[0].name]).grep(Prism::DefNode).map(&:name) }
        raise GiveUp if (defs.map(&:name) & other).any?

        lines = defs.reject { own.include?(_1.name) }.map { |d| one_line(d, singleton: true) or raise GiveUp }
        @edits[c] = -> { lines.join("; ") }
      end
    end

    def module_body(m)
      stmts = statements(m)
      mixed = @mixed.any? { |c| arguments(c).any? { |a| a.is_a?(Prism::ConstantReadNode) && a.name == m.name } }
      if stmts.any? { |s| call?(s, :module_function) || (call?(s, :extend) && arguments(s)[0].is_a?(Prism::SelfNode)) }
        raise GiveUp if mixed

        own_functions(m, stmts)
      else
        stmts.each { |s| reader(s) if call?(s, :attr_reader) }
      end
      hide(m)
    end

    # module_function と `extend self` の def を `def self.f` に
    def own_functions(m, stmts)
      all = stmts.find { |s| call?(s, :extend) }
      from = nil
      picked = stmts.flat_map do |s|
        from = s.name == :module_function if bare?(s, :module_function, :private, :public, :protected)
        next arguments(s).map { |a| a.is_a?(Prism::SymbolNode) ? a.unescaped.to_sym : raise(GiveUp) } if call?(s, :module_function) && s.arguments

        s.is_a?(Prism::DefNode) && s.receiver.nil? && (all || from) ? [s.name] : []
      end
      defs = stmts.select { |s| s.is_a?(Prism::DefNode) && s.receiver.nil? && picked.include?(s.name) }
      names = stmts.grep(Prism::DefNode).map(&:name)
      # if の中などの def は、いつ定義されるかが決まらない
      raise GiveUp if descendants(m).grep(Prism::DefNode).size != names.size
      raise GiveUp if names.uniq.size != names.size || (picked - defs.map(&:name)).any? || defs.any? { |d| descendants(d).any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) } }

      stmts.each { |s| @edits[s] = -> { blank(s) } if call?(s, :module_function) || (all && s.equal?(all)) }
      defs.each { |d| @edits[d] = -> { singleton_text(d) } }
    end

    def reader(s)
      raise GiveUp unless arguments(s).all?(Prism::SymbolNode)

      @edits[s] = -> { arguments(s).map { |a| "def #{a.unescaped} = @#{a.unescaped}" }.join("; ") }
    end

    # private・protected は、その名前をほかのオブジェクトへの呼び出しに使わなければ、あってもなくても同じに動く
    def hide(m)
      state = false
      names = []
      drop = []
      statements(m).each do |s|
        if bare?(s, :private, :protected, :public)
          state = s.name != :public
          drop << [s, nil]
        elsif call?(s, :private, :protected, :public, :private_class_method, :public_class_method)
          as = arguments(s)
          if as.size == 1 && as[0].is_a?(Prism::DefNode) then drop << [s, as[0]]
          elsif as.all?(Prism::SymbolNode) then drop << [s, nil]
          else return
          end
          names.concat(as.map { |a| a.is_a?(Prism::DefNode) ? a.name : a.unescaped.to_sym }) unless s.name.start_with?("public")
        elsif state
          names << s.name if s.is_a?(Prism::DefNode) && s.receiver.nil?
          names.concat(arguments(s).grep(Prism::SymbolNode).flat_map { [_1.unescaped.to_sym, :"#{_1.unescaped}="] }) if call?(s, :attr_reader, :attr_writer, :attr_accessor)
        end
      end
      # クラスの引数なしの private だけなら、そのまま読める
      return if drop.empty? || (m.is_a?(Prism::ClassNode) && drop.all? { |s, _| bare?(s, :private) })
      return if @nodes.any? { |n| n.is_a?(Prism::CallNode) && n.receiver && !n.receiver.is_a?(Prism::SelfNode) && names.include?(n.name) }
      # 演算子の名前や、組み込みのメソッドが呼ぶ名前（`initialize`・`to_s`・`each` など）は、呼び出しが文面に出ない
      return if names.any? { |x| BUILTIN[x] && x != :initialize || !x.match?(/\A\w+[?!=]?\z/) } || @nodes.any? { |n| n.is_a?(Prism::SymbolNode) && names.include?(n.unescaped.to_sym) && !drop.any? { |s, _| descendants(s).include?(n) } }

      drop.each { |s, d| @edits[s] = d ? -> { text(d) } : -> { blank(s) } }
    end
  end

  # 上にクラスを書いていないクラスの initialize の `super()` は何もしない
  class RootInitPass < Pass
    private

    def plan
      return if code.match?(/\b(?:include|prepend|extend|instance_method|define_method)\b|class (?:Object|BasicObject)\b/n)

      @nodes.grep(Prism::SuperNode).each do |n|
        d = enclosing(n, Prism::DefNode)
        c = d && owner_class(d)
        next unless d&.name == :initialize && d.receiver.nil? && c && n.arguments.nil? && n.block.nil?
        next unless @nodes.none? { |k| k.is_a?(Prism::ClassNode) && k.name == c.name && k.superclass }

        @edits[n] = -> { "nil" }
      end
    end
  end

  # クラス・モジュール自身のインスタンス変数を、グローバル変数にする。本体の最初の代入は、書いた値のときだけ、定義の前に出す
  class SelfStatePass < Pass
    include ModuleForms

    private

    def plan
      ivars = @nodes.select { |n| StatementPass::IVARS.any? { n.is_a?(_1) } }
      return if ivars.empty? || @src.include?("freeze") || code.match?(REFLECTION) || @nodes.any? { |n| n.is_a?(Prism::DefNode) && n.name == :inspect && n.receiver }

      ivars.group_by { |n| owner(n) }.each { |m, ns| state(m, ns) if m }
    rescue GiveUp
      @edits.clear
    end

    # n の self が、トップレベルのクラス・モジュールそのものなら、そのノード
    def owner(n)
      d = enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)
      return spaces[d.name].equal?(d) ? d : nil if space?(d)
      return nil unless d.is_a?(Prism::DefNode) && d.receiver.is_a?(Prism::SelfNode)

      m = @parent[@parent[d]]
      space?(m) && spaces[m.name].equal?(m) ? m : nil
    end

    def state(m, ns)
      # 下のクラスは自分のインスタンス変数を持ち、上のクラスのメソッドがそれを読み書きする
      return if m.is_a?(Prism::ClassNode) && (inherited?(m.name) || (m.superclass.is_a?(Prism::ConstantReadNode) && spaces.key?(m.superclass.name)))
      # ほかのモジュールのメソッドや attr_reader が、同じインスタンス変数を読み書きする
      return if statements(m).any? { |s| call?(s, :extend, :module_function) } || @nodes.any?(Prism::SingletonClassNode)
      return if ns.any? { |n| enclosing(n, Prism::DefinedNode) }

      body, inside = ns.partition { |n| enclosing(n, Prism::DefNode).nil? }
      return unless body.all? { |n| n.is_a?(Prism::InstanceVariableWriteNode) && @parent[@parent[n]].equal?(m) && constant?(n.value) }
      return if body.map(&:name).uniq.size != body.size

      name = ->(n) { "$#{PREFIX}si_#{m.name}_#{n.name.to_s.delete_prefix("@")}" }
      body.each { |n| @edits[n] = -> { blank(n) } }
      inside.each { |n| @edits[n] = -> { name.(n).b + render(n.location.start_offset + n.name.to_s.bytesize, n.location.end_offset, n.compact_child_nodes) } }
      return if body.empty?

      # 値は定義の前の行に足すので、何行かにわたる値は扱わない
      raise GiveUp if body.any? { |n| n.value.slice.include?("\n") }

      @edits[m] = -> { body.map { |n| "#{name.(n)} = #{text(n.value)}; " }.join.b + inner(m) }
    end
  end
end
