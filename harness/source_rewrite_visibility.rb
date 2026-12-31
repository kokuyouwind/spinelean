# frozen_string_literal: true

require_relative "source_rewrite_method_table"

module SourceRewrite
  # `private`・`protected`・`public`・`private_class_method` を消し、断られる呼び出しを NoMethodError を起こす式に書き換える
  # （docs/decisions/2026-12-24-visibility.md）。意味論のメソッドには可視性がない。
  #
  #   class C                                    class C
  #     def same?(o) = v == o.v                    def same?(o) = v == o.v
  #     protected attr_reader :v                   attr_reader :v
  #   end                                        end
  #   x.v                                        ((t = x).is_a?(C) ? raise(NoMethodError, "protected method 'v' called for …") : t.v)
  #
  # 断られるかどうかは、受け手のクラスと、`protected` なら呼ぶ側の self のクラスで決まる。文面からいつも通るとわかる呼び出しは、そのまま残す。
  #
  # 動く途中で可視性が変わるファイル（使った後に開き直して `private :f` と書くなど）は、クラスとメソッドの組ごとに、いまの可視性を入れる
  # グローバル変数を足し、呼び出しのところで変数を見る（docs/decisions/2026-12-28-class-body-forms.md）。
  #
  #   class C; private :f; end; x.f        class C; end; $__sr_vis_1 = :private; … $__sr_vis_1 && t.is_a?(C) ? $__sr_vis_1 == :private : …
  class VisibilityPass < Pass
    include MethodTable
    include CoreFacts

    MARKS = %i[private protected public].freeze
    CLASS_MARKS = %i[private_class_method public_class_method].freeze
    ATTRS = { attr: [""], attr_reader: [""], attr_accessor: ["", "="], attr_writer: ["="] }.freeze
    # 可視性を見ずに、名前の値からメソッドを呼ぶもの
    IGNORING = %i[send __send__].freeze
    # 本体が後で動くもの
    LATER = [Prism::DefNode, Prism::BlockNode, Prism::LambdaNode].freeze
    # Ruby が中で呼ぶか尋ねる名前。可視性で動きが変わりうる
    IMPLICIT = (UNWRITTEN - %i[initialize new size length name key?]).freeze
    # そのうち、Ruby が中で呼ぶときに可視性を見ない（`rb_check_funcall`）変換のメソッド。`[] == x` と `"" == x` と `{} == x` だけは、
    # 見えるかを尋ねてから `x == …` を呼ぶ
    CONVERSIONS = %i[to_str to_ary to_hash to_int to_a to_sym to_proc to_path].freeze
    # `shown?` のうち、可視性を見せないもの
    BLIND = %i[method instance_exec instance_eval].freeze
    MISSING = %i[method_missing respond_to_missing?].freeze

    # そのクラス・モジュール owner が、メソッドを可視性 vis で持つ。動く途中で変わるファイルでは、flag がいまの可視性を入れる
    # グローバル変数（まだ定義していなければ nil）、kinds がなりうる可視性、vis は最後のもの
    Entry = Struct.new(:owner, :vis, :flag, :kinds) do
      def refusing? = flag ? kinds != [:public] : vis != :public
    end

    # 文面の順だけでは、呼び出しのときの可視性が決まらない
    class Changing < GiveUp; end

    private

    def plan
      read_marks
      hidden_inits if @edits.empty? && instance_of?(VisibilityPass)
    end

    def init_alias?(n)
      n.is_a?(Prism::AliasMethodNode) ? n.old_name.slice.delete_prefix(":") == "initialize" : n.is_a?(Prism::CallNode) && n.name == :alias_method && names_of(arguments(n))&.last&.to_sym == :initialize
    end

    # `alias f initialize` の f は private。可視性を書き下せなかったファイルでは、外からの呼び出しで止める
    def hidden_inits
      names = @nodes.of(Prism::AliasMethodNode, Prism::CallNode).select { init_alias?(_1) }.map { |n| (n.is_a?(Prism::CallNode) ? names_of(arguments(n)).first : n.new_name.slice.delete_prefix(":")).to_sym }
      return if names.empty?

      @nodes.grep(Prism::CallNode).each do |n|
        outside = names.include?(n.name) && n.receiver && !n.receiver.is_a?(Prism::SelfNode)
        asked = %i[respond_to? public_send].include?(n.name) && names_of(arguments(n).first(1))&.any? { |m| names.include?(m.to_sym) }
        next unless outside || asked || n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression.is_a?(Prism::SymbolNode) && names.include?(n.block.expression.unescaped.to_sym)

        @edits[n] = -> { "#{PREFIX}out_of_model(\"a call of a copy of initialize\")".b + blank(n) }
      end
    end

    def read_marks
      @marks = @nodes.grep(Prism::CallNode).select { |n| n.receiver.nil? && (MARKS + CLASS_MARKS).include?(n.name) }
      return if @marks.empty? && @nodes.of(Prism::AliasMethodNode, Prism::CallNode).none? { init_alias?(_1) } || shown? || helpers_redefined? || missing_method?
      # クラスの本体の `private_class_method :f` は、トップレベルに同じ名前の def があっても Module のもの
      return if @nodes.grep(Prism::DefNode).any? { |d| (MARKS + CLASS_MARKS + HOOK_DEFS + %i[class respond_to?]).include?(d.name) && !(CLASS_MARKS.include?(d.name) && d.receiver.nil? && @parent[@parent[d]].is_a?(Prism::ProgramNode)) }

      begin
        rewrite(false)
      rescue Changing
        @edits.clear
        rewrite(true)
      end
    rescue GiveUp
      @edits.clear
    end

    # flags: 可視性をグローバル変数に入れて、呼び出しのところで見る
    def rewrite(flags)
      @flags = flags
      @raises = false
      @steps = []
      @used = {}
      # 名前から、それを持つクラス・モジュールの並び。@singles はクラスの関数
      @entries, @singles = Array.new(2) { Hash.new { |h, m| h[m] = [] } }
      @read = {}.compare_by_identity
      spaces.each { |name, cs| cs.each { |c| read_body(name, c) } }
      raise GiveUp unless @marks.all? { @read[_1] }

      @entries.select! { |_, es| es.any?(&:refusing?) }
      @singles.select! { |_, es| es.any?(&:refusing?) }
      check_names
      raise GiveUp if defined_later? || scattered? || copied?
      raise Changing if !flags && (hidden_later? || shown_later?)
      # RespondPass の関数は、文面の最後の可視性で答えを決めている
      raise GiveUp if flags && code.include?("#{PREFIX}responds")
      # `defined?` の中は書き換えられず、可視性で答えが変わる
      raise GiveUp if @nodes.grep(Prism::DefinedNode).any? { |d| descendants(d).any? { |n| n.is_a?(Prism::CallNode) && (@entries.key?(n.name) || @singles.key?(n.name)) } }
      @nodes.each { |n| site(n) }
      # クラスの引数のない private だけなら読めるが、`respond_to?` と一緒には読めない（RespondPass の関数は、見えないものを先に答えている）
      return if @edits.empty? && !code.include?("#{PREFIX}responds_by_table") && @marks.all? { |n| n.name == :private && arguments(n).empty? && enclosing(n, *HOMES).is_a?(Prism::ClassNode) }

      # 前の段が足した関数は、書き換えた文面と同じメッセージから名前と受け手を読む
      raise GiveUp if @raises && error_parts_read?(added: false)
      @marks.each { |n| unmark(n) }
      set_flags
    end

    HOMES = [Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode].freeze

    # 見えないことのある名前の def が、条件の中や式の途中にあるか。動いたかどうかで、どの def の可視性になるかが変わる
    def scattered?
      @nodes.grep(Prism::DefNode).any? do |d|
        # `private` の後の def は、条件の中でも private になる
        next false unless @entries.key?(d.name) || @singles.key?(d.name) || @marks.any? { |n| n.name != :public && arguments(n).empty? && enclosing(n, *HOMES).equal?(enclosing(d, *HOMES)) }

        s = d
        s = @parent[@parent[s]] while @parent[s].is_a?(Prism::ArgumentsNode) && @parent[@parent[s]].then { _1.is_a?(Prism::CallNode) && _1.receiver.nil? }
        !(@parent[s].is_a?(Prism::StatementsNode) && [Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::ProgramNode].include?(@parent[@parent[s]].class))
      end
    end

    # `module_function` のメソッドは、include したクラスでは private。その名前を `public :f` などで変えるか
    def copied?
      return false unless code.match?(/\bmodule_function\b/n)

      named = @marks.flat_map { |n| arguments(n).any? { |a| a.is_a?(Prism::DefNode) } ? [] : names_of(arguments(n)) || raise(GiveUp) }.map(&:to_sym)
      @nodes.grep(Prism::ModuleNode).any? { |m| descendants(m).then { |ns| ns.any? { |n| n.is_a?(Prism::CallNode) && n.name == :module_function } && ns.any? { |n| n.is_a?(Prism::DefNode) && named.include?(n.name) } } }
    end

    # 可視性や self を見せるものか。`method(:f)` は可視性を見ず、`instance_exec` の中の `protected` は動くときの self で決める
    def shown?
      super && @nodes.any? do |n|
        name = case n
               when Prism::CallNode, Prism::DefNode, Prism::ConstantReadNode then n.name
               when Prism::SymbolNode, Prism::StringNode then n.unescaped
               end
        name && name.to_s.b.match?(/\A#{SHOWN}\z/n) && !(BLIND.include?(name.to_sym) && n.is_a?(Prism::CallNode)) && !(MISSING.include?(name.to_sym) && n.is_a?(Prism::DefNode))
      end
    end

    # 断られた呼び出しが、`method_missing` に行きうるか
    def missing_method?
      found = @nodes.grep(Prism::DefNode).select { MISSING.include?(_1.name) }
      return false if found.empty?

      owners = found.map { |d| enclosing(d, Prism::ClassNode, Prism::ModuleNode)&.name }
      return true if owners.any? { |k| !spaces[k] || CORE_NAMES.include?(k) } || @nodes.grep(Prism::CallNode).any? { |n| n.name == :extend }

      marked = @marks.map { |n| enclosing(n, Prism::ClassNode, Prism::ModuleNode)&.name }
      spaces.each_key.any? { |k| line = [k, *ups(k)]; (line & owners).any? && (line & marked).any? }
    end

    # 可視性の変わるところで、変数に入れる。本体で何も動かないクラスなら、本体の後でまとめて入れる
    def set_flags
      @steps.group_by { |_, c,| c }.each_value do |steps|
        c = steps[0][1]
        next add_after(c, steps.to_h { |_, _, e, vis| [e.flag, vis] }) if quiet_marks?(c)
        # モジュールの本体の文は、もう外に出してある
        raise GiveUp if c.is_a?(Prism::ModuleNode)

        steps.group_by(&:first).each { |s, ss| add_after(s, ss.to_h { |_, _, e, vis| [e.flag, vis] }) }
      end
    end

    def add_after(n, values)
      raise GiveUp if heredocs_in?(n)

      used = values.select { |flag, _| @used[flag] }
      return if used.empty?

      old = @edits[n]
      @edits[n] = -> { (old ? instance_exec(&old) : inner(n)) + used.map { |flag, vis| "; #{flag} = :#{vis}" }.join.b }
    end

    # 開き直した本体が private などを付ける前に、そのクラスのメソッドを呼びうるか。上のクラスの公開のメソッドが、そこまでは呼べる
    def hidden_later?
      # 組み込みのクラスの new は、初めて開く前から呼べる
      return true if spaces.any? { |k, (first, *)| CORE_NAMES.include?(k) && @singles[:new].any? { _1.owner == k } && moving_between?(nil, first) }

      spaces.any? do |_, (first, *again)|
        again.any? do |c|
          inside = descendants(c)
          hidden = inside.select { |n| @marks.include?(n) && !%i[public public_class_method].include?(n.name) }
          names = hidden.flat_map { |n| names_of(arguments(n)) } | inside.grep(Prism::DefNode).map(&:name)
          next if hidden.empty?
          # ほかに定義がなければ、それまでも呼べない。前に呼ぶところがあれば、断る文面が違う（undefined method）
          next if @nodes.of(Prism::DefNode).none? { |d| names.include?(d.name) && !inside.include?(d) && (@entries.key?(d.name) || @singles.key?(d.name)) } &&
                  @nodes.of(Prism::CallNode, Prism::SymbolNode).none? { |n| n.location.start_offset < c.location.start_offset && names.include?(n.is_a?(Prism::CallNode) ? n.name : n.unescaped.to_sym) }

          moving_between?(first, c)
        end
      end
    end

    # 上のクラスでは見えないメソッドを、開き直した本体で定義し直す前に呼びうるか。そこまでは、上のクラスのものが断る
    def shown_later?
      spaces.any? do |name, (first, *again)|
        next if again.empty?

        above = ups(name)
        ms = [@entries, @singles].flat_map { |t| t.select { |_, es| es.any? { |e| e.owner == name } && es.any? { |e| above.include?(e.owner) && e.vis != :public } }.keys }
        next if ms.empty?

        again.any? do |c|
          mine = descendants(c).any? { |n| ms.include?(n.is_a?(Prism::DefNode) ? n.name : n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode) ? n.unescaped.b.to_sym : nil) }
          mine && moving_between?(first, c)
        end
      end
    end

    # トップレベルの a と b の間に、何かを動かす文があるか
    def moving_between?(a, b)
      @nodes.of(Prism::ProgramNode).first.statements.body.any? { |s| s.location.start_offset.between?(a&.location&.end_offset || 0, b.location.start_offset - 1) && !still_statement?(s) }
    end

    def still_statement?(s) = [Prism::DefNode, Prism::ClassNode, Prism::ModuleNode].include?(s.class) || quiet?(s)

    # `def f = A.class_eval { def g = 1 }` のように、メソッドやブロックの中で定義し直すと、その後は可視性が変わる
    def defined_later?
      @nodes.any? do |n|
        names = case n
                when Prism::DefNode then [n.name] if n.receiver.nil?
                when Prism::CallNode then names_of(arguments(n)) if ATTRS[n.name] || %i[define_method alias_method].include?(n.name)
                end
        names&.any? { |m| @entries.key?(m) || @entries.key?(:"#{m}=") } && LATER.include?(enclosing(n, *LATER, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).class)
      end
    end

    # --- 可視性を読む ---

    def read_body(name, c)
      default = :public
      changed = false
      body_of(c).each do |s|
        @at = [s, c]
        case s
        when Prism::SingletonClassNode
          raise GiveUp if descendants(s).any? { |n| @marks.include?(n) } && !s.expression.is_a?(Prism::SelfNode)
          inner = :public
          body_of(s).each { |x| inner = member(@singles, name, x, inner) }
        when Prism::CallNode
          if CLASS_MARKS.include?(s.name)
            @read[s] = changed = true
            marked(s).each { |m| record(@singles, name, m, s.name == :private_class_method ? :private : :public, mark: true) }
          else
            changed = true if MARKS.include?(s.name) && arguments(s).any? { !_1.is_a?(Prism::DefNode) }
            default = member(@entries, name, s, default)
          end
        when Prism::DefNode
          s.receiver ? record(@singles, name, s.name, :public) : (default = member(@entries, name, s, default))
        else default = member(@entries, name, s, default)
        end
      end
      # 定義してから可視性を変えるまでに、呼ばれうる
      raise Changing if changed && !@flags && !quiet_marks?(c)
    end

    def quiet_marks?(c) = body_of(c).all? { |s| quiet?(s) || (s.is_a?(Prism::CallNode) && CLASS_MARKS.include?(s.name)) || s.is_a?(Prism::SingletonClassNode) }

    # 本体の文 s を読み、その後の既定の可視性を返す
    def member(table, name, s, default)
      case s
      when Prism::DefNode
        raise GiveUp if s.receiver && table.equal?(@singles)
        record(table, name, s.name, default) if s.receiver.nil?
      when Prism::AliasMethodNode
        names = [s.new_name, s.old_name].map { |x| x.respond_to?(:unescaped) ? x.unescaped.to_sym : raise(GiveUp) }
        names[1] == :initialize ? copied_init(table, name, s, names[0]) : aliased(table, name, *names)
      when Prism::CallNode
        return default if s.receiver
        return mark(table, name, s, default) if MARKS.include?(s.name)

        if ATTRS[s.name]
          (names_of(arguments(s)) || raise(GiveUp)).each { |m| ATTRS[s.name].each { |x| record(table, name, :"#{m}#{x}", default) } }
        elsif s.name == :alias_method
          aliased(table, name, *(names_of(arguments(s)) || raise(GiveUp)))
        elsif s.name == :module_function && @marks.any? { |n| enclosing(n, Prism::ModuleNode, Prism::ClassNode).equal?(enclosing(s, Prism::ModuleNode, Prism::ClassNode)) }
          raise GiveUp
        end
      end
      default
    end

    def mark(table, name, s, default)
      @read[s] = true
      return s.name if arguments(s).empty?

      marked(s).each { |m| record(table, name, m, s.name, mark: true) }
      default
    end

    # `private def f`・`private :f, :g`・`private attr_reader :f`・`private %i[f g]` の名前
    def marked(s)
      raise GiveUp if s.block || arguments(s).empty?

      arguments(s).flat_map do |a|
        case a
        when Prism::DefNode then a.receiver && MARKS.include?(s.name) ? raise(GiveUp) : [a.name]
        when Prism::SymbolNode, Prism::StringNode then names_of([a])
        when Prism::ArrayNode then a.elements.empty? ? [] : names_of(a.elements) || raise(GiveUp)
        when Prism::CallNode
          raise GiveUp unless a.receiver.nil? && ATTRS[a.name] && MARKS.include?(s.name)
          (names_of(arguments(a)) || raise(GiveUp)).flat_map { |m| ATTRS[a.name].map { |x| :"#{m}#{x}" } }
        else raise GiveUp
        end
      end
    end

    def record(table, name, m, vis, mark: false)
      return if m == :initialize && table.equal?(@entries) && vis != :public
      raise GiveUp if m == :initialize && mark
      return record_step(table, name, m, vis, mark) if @flags

      own = table[m].find { _1.owner == name }
      if own.nil?
        # 上のクラスから来るメソッドの可視性だけを変える形
        raise Changing if mark && !defined_here?(table, name, m) && !(m == :new && table.equal?(@singles))
        return table[m] << Entry.new(name, vis)
      end
      # 開き直して変える形は、前の可視性で呼ばれたかもしれない
      raise Changing if own.vis != vis && spaces[name].size > 1
      own.vis = vis
    end

    def record_step(table, name, m, vis, mark)
      own = table[m].find { _1.owner == name }
      if own.nil?
        raise GiveUp if mark && !defined_here?(table, name, m) && !(m == :new && table.equal?(@singles)) && !inherited_already?(table, name, m)

        own = Entry.new(name, vis, "$#{PREFIX}vis_#{@counter.n += 1}", [])
        table[m] << own
      end
      own.vis = vis
      own.kinds |= [vis]
      @steps << [*@at, own, vis]
    end

    # `private :f` を書いたところまでに、上のクラスか extend したモジュールが f を定義しているか（なければ NameError）
    def inherited_already?(table, name, m)
      above = ups(name)
      made = @steps.any? { |s, _, e, _| above.include?(e.owner) && table[m].any? { _1.equal?(e) } && s.location.start_offset < @at[0].location.start_offset }
      return made if made || table.equal?(@entries)

      above.any? { |k| spaces[k]&.first.is_a?(Prism::ModuleNode) && spaces[k].any? { |c| c.location.start_offset < @at[0].location.start_offset && body_of(c).any? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? && d.name == m } } }
    end

    # `private def f`・`private attr_reader :f` は、印の中で定義する
    def defined_here?(table, name, m)
      spaces[name].any? do |c|
        body_of(c).any? do |s|
          single = table.equal?(@singles)
          s.is_a?(Prism::CallNode) && s.receiver.nil? && (MARKS + CLASS_MARKS).include?(s.name) && arguments(s).any? do |a|
            a.is_a?(Prism::DefNode) && a.name == m && !a.receiver.nil? == (single && CLASS_MARKS.include?(s.name)) ||
              a.is_a?(Prism::CallNode) && ATTRS[a.name]&.any? { |x| names_of(arguments(a))&.include?(m.to_s.delete_suffix(x).to_sym) && m.to_s.end_with?(x) }
          end || s.is_a?(Prism::SingletonClassNode) && single && body_of(s).any? { |x| x.is_a?(Prism::CallNode) && MARKS.include?(x.name) && arguments(x).any? { _1.is_a?(Prism::DefNode) && _1.name == m } }
        end
      end
    end

    # `alias f initialize` の f は private。`public :f` で見えるようにできるよう、initialize と同じ本体の def に書き下す
    def copied_init(table, name, s, new)
      # RespondPass は、別名の可視性を読むだけ
      raise GiveUp unless instance_of?(VisibilityPass) && table.equal?(@entries) && new.match?(/\A[a-z_]\w*[?!]?\z/) && new != :initialize

      inits = spaces[name].flat_map { |c| body_of(c) }.select { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? && d.name == :initialize }
      d = inits[0]
      raise GiveUp unless inits.one? && @parent[d].equal?(@parent[s]) && d.location.start_offset < s.location.start_offset && !heredocs_in?(d)
      # 上のクラスの呼び先と、メソッドの名前は、別名の中でも initialize のもの
      raise GiveUp if descendants(d).any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) || x.is_a?(Prism::DefNode) && !x.equal?(d) || x.is_a?(Prism::CallNode) && %i[__method__ caller caller_locations binding].include?(x.name) }

      record(table, name, new, :private)
      @edits[s] = -> { one_line("def #{new}".b + render(d.name_loc.end_offset, d.location.end_offset, d.compact_child_nodes)) }
    end

    def aliased(table, name, new, old)
      from = table[old].find { _1.owner == name }
      # `alias f initialize` の f は private で、書き換えた後の CRuby でも private のまま
      raise GiveUp if old == :initialize
      raise GiveUp if from.nil? && ups(name).any? { |k| table[old].any? { _1.owner == k && _1.vis != :public } }

      record(table, name, new, from ? from.vis : :public)
    end

    # --- 書き換えてよいか ---

    # RespondPass・RecordAliasPass が名前を変えたメソッドは、元の名前で知らせる
    def asked(m) = { RespondPass::OWN => "respond_to?", RecordAliasPass::AT => "[]", RecordAliasPass::OWN_NEW => "new" }.fetch(m.to_s, m)

    def hidden?(m) = @entries.key?(m) || @singles.key?(m)

    # `private_class_method :new` だけを足した組み込みのクラスか。リテラルも組み込みのメソッドも、`new` を名前では呼ばない
    def maker_only?(k)
      @entries.each_value.none? { |es| es.any? { _1.owner == k } } && @singles.all? { |m, es| m == :new || es.none? { _1.owner == k } } &&
        @nodes.grep(Prism::ClassNode).none? { |c| c.superclass&.slice&.delete_prefix("::") == k.to_s } && @nodes.grep(Prism::DefNode).none? { |d| d.name.start_with?(PREFIX) && descendants(d).any? { |x| x.is_a?(Prism::CallNode) && x.name == :new && x.receiver&.slice == k.to_s } }
    end

    MIXED = %i[Enumerable Comparable].freeze

    # Enumerable・Comparable に足した公開のメソッドと、名前が同じだけの private のメソッドか。断るクラスの上に組み込みのクラスがなければ、
    # どちらが先に見つかるかは、文面の include で決まる
    def shared_name?(k)
      MIXED.include?(k) && @singles.each_value.none? { |es| es.any? { _1.owner == k } } &&
        @entries.each_value.select { |es| es.any? { _1.owner == k } }.all? { |es| es.all? { |e| e.owner == k ? !e.refusing? : MIXED.include?(e.owner) || own_line?(e.owner) } }
    end

    def refusing_module? = (@entries.values + @singles.values).flatten.any? { |e| spaces[e.owner][0].is_a?(Prism::ModuleNode) && !(MIXED.include?(e.owner) && !e.refusing?) }

    def check_names
      names = @entries.keys + @singles.keys
      names -= CONVERSIONS if @nodes.grep(Prism::DefNode).none? { %i[== <=>].include?(_1.name) } && !code.match?(/\b(?:alias|alias_method|define_method|def_delegators?|delegate)\b[^;\n]*(?:==|<=>)/n)
      raise GiveUp if names.any? { |m| (IMPLICIT.include?(m) || !m.match?(/\A[A-Za-z_]\w*[?!=]?\z/)) && !unasked?(m) }
      raise GiveUp if @entries.key?(:new) || @nodes.grep(Prism::CallNode).any? { |n| %i[public_send respond_to? to_proc].include?(n.name) && !names_of(arguments(n).first(1)) && !added?(n) }
      # 定義を取り消すと、上のクラスの可視性に戻る。`respond_to?` などの別名は、名前では見つからない
      raise GiveUp if @nodes.any? { |n| n.is_a?(Prism::UndefNode) || n.is_a?(Prism::CallNode) && %i[remove_method undef_method].include?(n.name) || (old = aliased_name(n)) && (NAMED + %i[is_a?]).include?(old) }
      # 組み込みのクラスに足した private は、リテラルからの呼び出しも断られる。モジュールから入ることもある
      owners = (@entries.values + @singles.values).flatten.map(&:owner)
      raise GiveUp if owners.any? { CORE_NAMES.include?(_1) && !maker_only?(_1) && !shared_name?(_1) } || spaces.each_key.any? { CORE_NAMES.include?(_1) } && refusing_module?
      # extend は、クラスの値にモジュールのメソッドを持たせる
      raise GiveUp if @entries.values.flatten.any? { |e| spaces[e.owner][0].is_a?(Prism::ModuleNode) } && @nodes.grep(Prism::CallNode).any? { |n| n.name == :extend }
      raise GiveUp if @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |n| (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && n.unescaped.valid_encoding? && hidden?(n.unescaped.to_sym) && !harmless?(n) }

      @entries.each_value do |es|
        es.combination(2) do |a, b|
          next if a.vis == b.vis && a.vis != :protected || related?(a.owner, b.owner)

          # どちらが先に見つかるかが、並びで決まる
          raise GiveUp if spaces.each_key.any? { |k| line = [k, *ups(k)]; line.include?(a.owner) && line.include?(b.owner) }
        end
      end
    end

    # Ruby が中で呼んでも、可視性で動きが変わらない名前か。`case`・`grep`・`rescue` の `===` は、private でも呼ばれる。
    # `step` を中で呼ぶのは、組み込みの Range と数の Enumerator だけ
    def unasked?(m)
      return !@singles.key?(m) && @nodes.grep(Prism::CallNode).none? { |n| n.name == :=== } if m == :===

      m == :step && (@entries[m] + @singles[m]).all? { |e| own_line?(e.owner) }
    end

    # 組み込みのクラスを継承していないか（Object と、値を並べるだけのモジュールは別）
    def own_line?(k) = [k, *ups(k)].all? { |u| spaces.key?(u) && !CORE_NAMES.include?(u) || MIXED.include?(u) || u == :Object }

    def aliased_name(n)
      old = n.is_a?(Prism::AliasMethodNode) ? n.old_name : (n.is_a?(Prism::CallNode) && n.name == :alias_method ? arguments(n)[1] : nil)
      old.unescaped.to_sym if old.respond_to?(:unescaped)
    end

    def related?(a, b) = ups(a).include?(b) || ups(b).include?(a)

    # 名前の値 n から、可視性を見る呼び出しが起きないか
    def harmless?(n)
      up = @parent[n]
      return true if up.is_a?(Prism::AssocNode) && up.key.equal?(n) || up.is_a?(Prism::AliasMethodNode) || up.is_a?(Prism::BlockArgumentNode) && walked?(up)

      up = @parent[up] if up.is_a?(Prism::ArrayNode)
      call = @parent[up] if up.is_a?(Prism::ArgumentsNode)
      return true if call.is_a?(Prism::CallNode) && (MARKS + CLASS_MARKS + ATTRS.keys + IGNORING + %i[alias_method respond_to? method]).include?(call.name)
      return true if call.is_a?(Prism::CallNode) && call.name == :public_send && arguments(call)[0].equal?(n)

      # 動的な public_send・respond_to?・to_proc は、もう断ってある
      call.is_a?(Prism::CallNode) && NAMED.include?(call.name) ? false : !(@named_calls ||= named_calls?)
    end

    # 値の Symbol の名前のメソッドを呼びうるもの（`&b` の b が、受け取ったブロックでないもの。`inject(op)`）
    def named_calls?
      blocks = @nodes.grep(Prism::BlockParameterNode).filter_map(&:name)
      @nodes.of(Prism::BlockArgumentNode, Prism::CallNode).any? do |n|
        case n
        when Prism::BlockArgumentNode then hidden_block?(n.expression, blocks) && !walked?(n)
        when Prism::CallNode then %i[inject reduce enum_for to_enum].include?(n.name) && arguments(n).any? { |a| !a.is_a?(Prism::SymbolNode) && !a.is_a?(Prism::IntegerNode) }
        end
      end
    end

    # 要素を1つずつブロックに渡すもの
    WALKS = %i[map collect sort_by group_by partition min_by max_by sum find detect].freeze
    # 1度に2つ以上の値を渡しうるもの
    SEVERAL = /\b(?:Enumerable|Enumerator|enum_for|to_enum|each_with_index|each_with_object|with_index|with_object|each_pair|each_entry|zip)\b/n

    # `xs.map(&:f)` の `&:f`。値を1つずつ渡すので、`{ |x| x.f }` と同じ
    def walked?(b)
      call = @parent[b]
      b.expression.is_a?(Prism::SymbolNode) && call.is_a?(Prism::CallNode) && WALKS.include?(call.name) && call.receiver && call.arguments.nil? && !hidden?(call.name) &&
        !method_names.include?(call.name) && !code.match?(SEVERAL) && @nodes.grep(Prism::YieldNode).none? { |y| y.arguments && (y.arguments.arguments.size > 1 || y.arguments.arguments.any?(Prism::SplatNode)) }
    end

    # `xs.map(&:f)` を `xs.map { |x| x.f }` にして、断られる呼び出しなら例外にする
    def refuse_block(b)
      m = b.expression.unescaped.to_sym
      return if !hidden?(m) || @parent[b].is_a?(Prism::SuperNode)

      n = @parent[b]
      raise GiveUp unless m.match?(/\A[a-z_]\w*[?!]?\z/) && walked?(b) && !heredocs_in?(n)
      list = everywhere { [instance_check(b, m, "x"), single_check(b, m, "x")].compact }
      return if list.empty?

      ready(n, list)
      t = temp
      @raises = true
      @edits[n] = -> { render(n.location.start_offset, n.message_loc.end_offset, [n.receiver]) + " { |#{t}| #{guarded(everywhere { [instance_check(b, m, t), single_check(b, m, t)].compact }, "#{t}.#{m}")} }".b }
    end

    def hidden_block?(e, blocks)
      return hidden?(e.unescaped.to_sym) if e.is_a?(Prism::SymbolNode)

      !(e.nil? || e.is_a?(Prism::LambdaNode) || (e.is_a?(Prism::LocalVariableReadNode) && blocks.include?(e.name)))
    end

    # --- 呼び出し ---

    def site(n)
      if n.is_a?(Prism::CallNode)
        return (answer(n) unless added?(n)) if n.name == :respond_to?
        return refuse_send(n) if n.name == :public_send && (m = names_of(arguments(n).first(1))) && hidden?(m[0])
        return if n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) || !hidden?(n.name)

        refuse(n)
      elsif n.is_a?(Prism::BlockArgumentNode)
        refuse_block(n) if n.expression.is_a?(Prism::SymbolNode)
      elsif n.respond_to?(:read_name) && n.respond_to?(:write_name)
        return if n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)

        update(n) if [n.read_name, n.write_name].any? { |m| hidden?(m) && !checks(n, m, "x").empty? }
      elsif n.is_a?(Prism::CallTargetNode)
        raise GiveUp if !n.receiver.is_a?(Prism::SelfNode) && hidden?(n.name) && !checks(n, n.name, "x").empty?
      end
    end

    # 呼び出し n が断られる条件と、メッセージの並び。t は受け手を入れた変数
    def checks(n, m, t)
      r = n.receiver
      return [] if constant?(r) || r.is_a?(Prism::ArrayNode) || r.is_a?(Prism::HashNode) || r.is_a?(Prism::InterpolatedStringNode)
      return class_checks(n, m, r.name) if r.is_a?(Prism::ConstantReadNode) && spaces[r.name]
      return [] if r.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(r.name)
      return [] if r.is_a?(Prism::ConstantPathNode) && r.slice.match?(/\AEnumerator::\w+\z/)

      [instance_check(n, m, t), single_check(n, m, t)].compact
    end

    # クラスの名前から呼ぶ
    def class_checks(n, m, k)
      cond, word = single_refusal(n, m, k)
      return [] if cond.nil?
      raise GiveUp if named_class?

      [[cond, "#{word} method '#{asked(m)}' called for #{spaces[k].first.is_a?(Prism::ModuleNode) ? "module" : "class"} #{k}"]]
    end

    # クラス k の関数 m を持つもの。近いほうから
    def single_entries(m, k)
      return [] unless @singles.key?(m)

      [k, *ups(k).select { |u| spaces[u]&.first.is_a?(Prism::ClassNode) }].uniq.filter_map { |c| @singles[m].find { _1.owner == c } }
    end

    # クラス k の関数 m の呼び出し n が断られる条件と、メッセージに書く可視性。断られないなら nil
    def single_refusal(n, m, k)
      es = single_entries(m, k)
      unless @flags
        e = es.first or return nil
        cond = e.vis == :public ? nil : e.vis == :private ? "true" : outside_class(n, e.owner)
        return cond && [cond, e.vis]
      end
      return nil if es.none?(&:refusing?)

      es = es[0..es.rindex(&:refusing?)]
      conds = es.map { |e| single_flag(n, e) }
      return nil if conds.none?

      kinds = es.flat_map(&:kinds).uniq - [:public]
      raise GiveUp if kinds.size > 1 && es.size > 1

      cond = es.zip(conds)[0..-2].reverse.reduce(conds[-1] || "false") { |rest, (e, c)| "(#{use(e)} ? #{c || "false"} : #{rest})" }
      [cond, kinds.size > 1 ? "\#{#{es[0].flag}}" : kinds[0]]
    end

    # e の可視性がいま断るものである条件
    def single_flag(n, e)
      out = outside_class(n, e.owner) if e.kinds.include?(:protected)
      parts = [("#{use(e)} == :private" if e.kinds.include?(:private)), ("#{use(e)} == :protected#{" && #{out}" unless out == "true"}" if out)].compact
      parts.empty? ? nil : parts.size == 1 ? parts[0] : "(#{parts.join(" || ")})"
    end

    # 呼ぶ側の self が、protected のクラスの関数を持つ owner（か、それを継承したクラス）でない条件。いつも owner なら nil
    def outside_class(n, owner)
      return "true" if @everywhere

      d = enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)
      if d && !d.is_a?(Prism::DefNode) && code.match?(/\b(?:instance|class|module)_(?:exec|eval)\b|\bdefine_(?:singleton_)?method\b/n)
        raise GiveUp if spaces.each_key.any? { |k| k != owner && ups(k).include?(owner) }

        return "!(#{owner} == self)"
      end
      d = enclosing(n, Prism::DefNode)
      c = enclosing(d || n, Prism::ClassNode, Prism::ModuleNode)
      return "true" if d && !singleton_def?(d) && c
      if c.nil?
        # トップレベルの def は、どのクラスの中からも呼べる
        raise GiveUp if d && (@nodes.grep(Prism::CallNode).any? { |x| x.name == d.name && enclosing(x, Prism::ClassNode, Prism::ModuleNode) } || code.match?(/\b(?:method|send|__send__)\b/n))
        return "true"
      end
      raise GiveUp unless spaces[c.name]&.any? { _1.equal?(c) }
      return nil if [c.name, *ups(c.name)].include?(owner)
      # 継承したクラスから呼べば、self が owner になりうる
      raise GiveUp if d && ups(owner).include?(c.name)

      "true"
    end

    def use(e)
      @used[e.flag] = true
      e.flag
    end

    # クラスの name・to_s を、このファイルが定義しているか
    def named_class?
      words = %i[to_s inspect name]
      @nodes.of(Prism::DefNode, Prism::SymbolNode).any? do |d|
        next words.include?(d.unescaped.to_sym) && enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).is_a?(Prism::SingletonClassNode) if d.is_a?(Prism::SymbolNode)

        words.include?(d.name) && (d.receiver || @parent[@parent[d]].is_a?(Prism::SingletonClassNode) || code.match?(/\bextend\b/n))
      end
    end

    def single_check(n, m, t)
      found = spaces.each_key.filter_map { |k| (cond, word = single_refusal(n, m, k)) && [k, cond, word] }
      return nil if found.empty?

      ks = found.map(&:first)
      words = found.map(&:last).uniq
      # 文面のクラスの名前は、書き換えた to_s を呼ばない
      # `Class.new` のクラスは、番地を表示する
      raise GiveUp if words.size > 1 || named_class? || ks.any? { _1.start_with?("Class#{PREFIX}") || spaces[_1].first.is_a?(Prism::ModuleNode) }

      [found.map { |k, cond, _| cond == "true" ? "#{k} == #{t}" : @flags ? "#{cond} && #{k} == #{t}" : "#{k} == #{t} && #{cond}" }.join(" || "), "#{words[0]} method '#{asked(m)}' called for class \#{#{shown(t)}}", ks]
    end

    # 値 t のクラスが、いま e の可視性でメソッドを持つか
    def seen(e, t) = e.flag ? "#{use(e)} && #{t}.is_a?(#{e.owner})" : "#{t}.is_a?(#{e.owner})"

    # e が見つかったときに断る条件。断らないなら nil
    def refusal(n, e)
      return nil unless e.refusing?
      return e.vis == :private ? "true" : outside(n, e.owner) unless e.flag

      out = outside(n, e.owner) if e.kinds.include?(:protected)
      parts = [("#{use(e)} == :private" if e.kinds.include?(:private)), ("#{use(e)} == :protected#{" && #{out}" unless out == "true"}" if out)].compact
      parts.empty? ? nil : "(#{parts.join(" || ")})"
    end

    def instance_check(n, m, t)
      return nil unless @entries.key?(m)

      # 近いほうの定義から
      es = @entries[m].sort_by { |e| [MIXED.include?(e.owner) ? 1 : 0, -@entries[m].count { |o| ups(e.owner).include?(o.owner) }] }
      bad = es.map { |e| refusal(n, e) }
      return nil if bad.none?

      es, bad = es[0..bad.rindex { _1 }], bad[0..bad.rindex { _1 }]
      named = es.zip(bad).filter_map { |e, b| e if b }
      words = named.map { |e| e.flag || "\"#{e.vis}\"" }
      vis = words.uniq.size > 1 ? "\#{#{named[0..-2].zip(words).map { |e, w| "#{seen(e, t)} ? #{w} : " }.join}#{words[-1]}}" : @flags ? "\#{#{words[0]}}" : named[0].vis
      cond = es.zip(bad).reverse.reduce(nil) do |rest, (e, b)|
        is = seen(e, t)
        next(b == "true" ? is : "#{is} && #{b}") if rest.nil?

        "(#{is} ? #{b || "false"} : #{rest})"
      end
      [cond, "#{vis} method '#{asked(m)}' called for an instance of \#{#{shown("#{t}.class")}}", @flags ? [] : es.map(&:owner)]
    end

    # 呼ぶ側の self が、protected のメソッドを持つ owner でない条件。いつも owner なら nil
    def outside(n, owner)
      return "true" if @everywhere
      # ブロックの中の self は、instance_exec で替わりうる
      return "!self.is_a?(#{owner})" if code.match?(/\binstance_(?:exec|eval)\b/n) && enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode).then { |x| x && !x.is_a?(Prism::DefNode) }

      d = enclosing(n, Prism::DefNode)
      c = d ? @parent[@parent[d]] : nil
      c = enclosing(c, Prism::ClassNode, Prism::ModuleNode) if @marks.include?(c)
      return "true" if d.nil?
      if c.is_a?(Prism::ProgramNode)
        # トップレベルの def は、どのクラスの中からも呼べる
        raise GiveUp if @nodes.grep(Prism::CallNode).any? { |x| x.name == d.name && enclosing(x, Prism::ClassNode, Prism::ModuleNode) } || code.match?(/\b(?:method|send|__send__)\b/n)
        return "true"
      end
      return "true" if singleton_def?(d) && enclosing(d, Prism::ClassNode, Prism::ModuleNode)
      raise GiveUp unless space?(c) && spaces[c.name]&.any? { _1.equal?(c) }

      [c.name, *ups(c.name)].include?(owner) ? nil : "!self.is_a?(#{owner})"
    end

    def refuse(n)
      list = checks(n, n.name, "x")
      return if list.empty?

      raise GiveUp if n.safe_navigation? || heredocs_in?(n)
      ready(n, list)
      t = temp
      given_block = temp if converted_block?(n.block)
      @raises = true
      @edits[n] = lambda do
        r = n.receiver
        rest = [n.arguments, n.block].compact
        from = r.location.end_offset
        call = render(from, n.location.end_offset, rest)
        as = arguments(n).reject { read_only?(_1) }
        passed = n.block.expression if n.block.is_a?(Prism::BlockArgumentNode)
        as << passed unless passed.nil? || read_only?(passed) || given_block
        raise GiveUp if [*as, passed].compact.any? { |a| a.slice.include?("\n") }
        given = as.map { |a| a.is_a?(Prism::KeywordHashNode) ? "{ ".b + text(a) + " }".b : text(a) }
        # 断られる前に to_proc を呼ばれる値は、意味論の対象外
        given << "((#{given_block} = (".b + text(passed) + ")).nil? || Proc === #{given_block} || Symbol === #{given_block} ? 0 : #{PREFIX}out_of_model(\"&v of a value that is not a Proc in a refused call\"))".b if given_block
        given = given.empty? ? "" : "[#{given.join(", ".b)}]; ".b
        out = "#{t}".b + call
        checks(n, n.name, t).reverse.each do |cond, message, _|
          refused = "(#{given.dup.force_encoding(@enc)}raise(NoMethodError, \"#{message}\"))".b
          return refused if cond == "true"

          out = "(#{cond}) ? ".b + refused + " : ".b + out
        end
        # 変数を先に見る条件では、受け手を入れる式まで届かないことがある
        next "(#{t} = ".b + text(r) + "; ".b + out + ")".b if @flags

        "(".b + out.sub(t.b, "(#{t} = ".b + text(r) + ")".b) + ")".b
      end
    end

    # `&v` の v が、断られる前に to_proc を呼ばれる値か（Proc でないと TypeError）かもしれないか
    def converted_block?(b)
      e = b.expression if b.is_a?(Prism::BlockArgumentNode)
      !(e.nil? || e.is_a?(Prism::SymbolNode) || e.is_a?(Prism::LambdaNode) || e.is_a?(Prism::NilNode) || e.is_a?(Prism::LocalVariableReadNode) && bindings(e)&.all?(Prism::BlockParameterNode))
    end

    # `public_send(:f, 1)` は、self からでも private と protected のメソッドを断る
    def refuse_send(n)
      m = names_of(arguments(n).first(1))[0]
      rest = arguments(n).drop(1)
      r = n.receiver
      raise GiveUp if n.safe_navigation? || (n.block && !n.block.is_a?(Prism::BlockNode)) || heredocs_in?(n) || n.slice.include?("\n") || rest.any? { |a| a.is_a?(Prism::ForwardingArgumentsNode) || a.is_a?(Prism::SplatNode) && !(rest.one? && a.expression.is_a?(Prism::LocalVariableReadNode)) || a.is_a?(Prism::KeywordHashNode) }
      raise GiveUp if r.nil? && !enclosing(n, Prism::DefNode)

      list = everywhere { r.nil? || r.is_a?(Prism::SelfNode) ? [instance_check(n, m, "x"), single_check(n, m, "x")].compact : checks(n, m, "x") }
      return if list.empty?

      ready(n, list)
      t = temp
      vs = rest.map { temp }
      @raises = true
      @edits[n] = lambda do
        now = everywhere { r.nil? || r.is_a?(Prism::SelfNode) ? [instance_check(n, m, t), single_check(n, m, t)].compact : checks(n, m, t) }
        head = ["#{t} = ".b + (r ? text(r) : "self".b), *vs.zip(rest).map { |v, a| "#{v} = ".b + text(a) }].join("; ".b)
        "(".b + head + "; ".b + guarded(now, "#{t}.#{m}(#{vs.zip(rest).map { |v, a| a.is_a?(Prism::SplatNode) ? "*#{v}" : v }.join(", ")})".b + (n.block ? " ".b + text(n.block) : "".b)) + ")".b
      end
    end

    # protected のメソッドを、呼ぶ側がどこでも断るものとして調べる
    def everywhere
      @everywhere = true
      yield
    ensure
      @everywhere = false
    end

    # `o.v ||= e`・`o.v += e`
    def update(n)
      raise GiveUp if n.safe_navigation? || heredocs_in?(n) || n.slice.include?("\n")

      [n.read_name, n.write_name].each { |m| ready(n, checks(n, m, "x")) }
      t, v = temp, temp
      @raises = true
      @edits[n] = lambda do
        read = guarded(checks(n, n.read_name, t), "#{t}.#{n.read_name}")
        write = ->(e) { "(#{v} = ".b + e + "; ".b + guarded(checks(n, n.write_name, t), "#{t}.#{n.read_name} = #{v}") + ")".b }
        value = "(".b + text(n.value) + ")".b
        out = case n
              when Prism::CallOrWriteNode then read + " || ".b + write[value]
              when Prism::CallAndWriteNode then read + " && ".b + write[value]
              else write[read + " #{n.binary_operator} ".b + value]
              end
        "(#{t} = ".b + text(n.receiver) + "; ".b + out + ")".b
      end
    end

    def guarded(list, call)
      "(#{list.map { |cond, message, _| "#{cond} ? raise(NoMethodError, \"#{message}\") : " }.join}#{call})".b
    end

    # 条件に書くクラスが、呼び出しの動くときには全部できているか
    def ready(n, list)
      ks = list.flat_map { _1[2] || [] }
      return if ks.empty?

      last = tops.rindex { |s| space?(s) && ks.include?(s.name) && spaces[s.name][0].equal?(s) }
      return if n.location.start_offset > tops[last].location.end_offset
      # クラスの名前は本体の前にできるので、本体で何も動かなければ、その中の def が動くときにはできている
      return if n.location.start_offset > tops[last].location.start_offset && still_body?(tops[last])

      raise(@flags ? GiveUp : Changing) unless tops[0..last].all? { quiet?(_1) || space?(_1) && still_body?(_1) }
    end

    def still_body?(c) = quiet_marks?(c) || body_of(c).all? { |s| still_member?(s) }

    # このファイルのメソッドを動かさない、本体の文か。`def f = 1 if ARGV.empty?` のような条件つきの定義も数える
    def still_member?(s)
      return quiet?(s) || s.is_a?(Prism::CallNode) && s.receiver.nil? && CLASS_MARKS.include?(s.name) && arguments(s).all? { quiet?(_1) } unless s.is_a?(Prism::IfNode) || s.is_a?(Prism::UnlessNode)

      asked = descendants(s.predicate)
      asked.grep(Prism::CallNode).all? { |x| x.receiver && !method_names.include?(x.name) && still_receiver?(x.receiver) } && asked.none? { |x| x.is_a?(Prism::YieldNode) || x.class.name.match?(/Super|Write|Interpolated/) } &&
        [s.statements, s.is_a?(Prism::IfNode) ? s.subsequent : s.else_clause].compact.all? { |x| (x.is_a?(Prism::ElseNode) ? x.statements&.body.to_a : x.is_a?(Prism::StatementsNode) ? x.body : [x]).all? { |y| still_member?(y) } }
    end

    # 条件に書く、起動したときの引数・環境変数と、値の決まった式
    def still_receiver?(r) = constant?(r) || r.is_a?(Prism::ConstantReadNode) && %i[ARGV ENV].include?(r.name) || r.is_a?(Prism::CallNode)

    # RespondPass が足した関数の中か。見えないメソッドは、もう答えから除いてある
    def added?(n) = enclosing(n, Prism::DefNode)&.name&.start_with?("#{PREFIX}responds") || false

    # `x.respond_to?(:f)` は、f が public でなければ false
    def answer(n)
      m = names_of(arguments(n).first(1))&.first or raise GiveUp
      return unless hidden?(m)
      raise GiveUp if arguments(n).size != 1 || n.safe_navigation? || n.slice.include?("\n")

      r = n.receiver
      if r.is_a?(Prism::ConstantReadNode) && spaces[r.name]
        cond = everywhere { single_refusal(n, m, r.name)&.first }
        return @edits[n] = -> { cond.nil? ? n.slice : cond == "true" ? "false" : "(#{cond} ? false : #{n.slice})" }
      end

      es = (@entries.key?(m) ? @entries[m] : []).sort_by { |e| [MIXED.include?(e.owner) ? 1 : 0, -@entries[m].count { |o| ups(e.owner).include?(o.owner) }] }
      single = everywhere { single_check(n, m, "x") }
      raise GiveUp if single && es.any?
      es.each { use(_1) if _1.flag }
      ready(n, [["", "", (@flags ? [] : es.map(&:owner)) + (single ? single[2] : [])]])
      t = temp
      @edits[n] = lambda do
        head = "#{t} = #{r ? text(r).dup.force_encoding(@enc) : "self"}"
        rest = "#{t}.respond_to?(:#{m})"
        next "(#{head}; #{everywhere { single_check(n, m, t) }[0]} ? false : #{rest})" if single

        "(#{head}; #{es.map { |e| "#{seen(e, t)} ? #{e.flag ? "#{e.flag} == :public" : e.vis == :public} : " }.join}#{rest})"
      end
    end

    # --- 印を消す ---

    def unmark(n)
      kept = arguments(n).select { |a| a.is_a?(Prism::DefNode) || a.is_a?(Prism::CallNode) }
      @edits[n] = -> { kept.map { text(_1) }.join("; ".b).then { |s| s + "\n" * (n.slice.b.count("\n") - s.count("\n")) } }
    end
  end
end
