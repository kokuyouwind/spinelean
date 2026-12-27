# frozen_string_literal: true

require_relative "source_rewrite_core_facts"
require_relative "source_rewrite_dispatch"

module SourceRewrite
  # 組み込みの例外クラスの initialize の置き換えを、文面を計算する関数にする（docs/decisions/2026-12-27-core-reopen-forms.md）。
  #
  #   class ArgumentError                          def __sr_init_ArgumentError_1(m = nil) = __sr_init("A:#{m}")
  #     def initialize(m = nil) = super("A:#{m}")
  #   end
  #   raise ArgumentError, "x"                     raise ArgumentError.new(__sr_init_ArgumentError_1("x"))
  #   rescue => e                                  rescue => e; e = __sr_ran(e)
  #
  # 組み込みの initialize は受け取った文面を覚えるだけなので、先に計算した文面を渡しても同じ例外になる。組み込みの操作が投げる例外でも、CRuby は
  # 文面1つで initialize を呼ぶ。こちらは捕まえたところで文面を計算し直す（`__sr_ran`）。自分で投げた例外かは `$__sr_own` で見分ける。
  # KeyError・NameError・NoMethodError は、組み込みの操作が initialize を呼ばずに作るので、計算し直さない。
  class ErrorInitPass < Pass
    include CoreFacts
    include Prelude

    CLASSES = %i[StandardError ArgumentError TypeError RangeError FloatDomainError IOError EOFError RegexpError FiberError ThreadError StopIteration IndexError KeyError ZeroDivisionError
                 RuntimeError FrozenError NameError NoMethodError ScriptError LoadError NotImplementedError SecurityError NoMemoryError SystemStackError SystemCallError].freeze
    # 自分の initialize を持つ組み込みの例外クラス
    NATIVE = [KeyError, FrozenError, NameError, NoMethodError, NoMatchingPatternKeyError, UncaughtThrowError, SystemCallError, SystemExit, SignalException, Interrupt].freeze
    # 組み込みの操作が initialize を呼ばずに作るもの
    UNCALLED = %i[KeyError NameError].freeze
    # 組み込みの操作が投げることのない（NameError の下にある）もの。Thread・Fiber を使うファイルは読まない
    UNRAISED = %i[NoMethodError FiberError ThreadError NoMemoryError SystemStackError].freeze
    # 引数1つの initialize でないクラスの例外を、組み込みの操作が投げうる文面。ほかのクラスは、引数1つで呼べる initialize だけを扱う
    RAISERS = { ZeroDivisionError: %r{[/%]|\*\*|\b(?:div|divmod|modulo|remainder|fdiv|quo|pow|digits|step|Rational)\b}n,
                IndexError: /\[|\b(?:fetch|insert|setbyte|bytesplice|byteindex|loop|next|peek|store|fill|slice|dig|pack|unpack|unpack1)\b/n }.freeze
    # 例外の中身を見るものと、例外の作り方・投げ方が文面から決まらないもの
    UNSEEN = /\$[!@]|\.(?:key|name|args|result|status|matchee)\b|\b(?:full_message|detailed_message|backtrace|backtrace_locations|set_backtrace|exception|receiver(?!:)|errno|Thread|Fiber|Enumerator|loop|throw|catch|fail|Kernel|Class|Module|method|send|__send__|public_send|define_method|instance_method|prepend|include|extend|alias|alias_method|undef|allocate|eval|instance_eval|class_eval|instance_exec|binding|retry|ObjectSpace|Marshal|require|require_relative|load|Timeout|Comparable|Ractor|__sr_library)(?!\w)/n
    # 文面を計算するときに呼んでよい、値を作るだけのメソッド
    PURE = %i[to_s inspect to_i to_f to_a size length upcase downcase capitalize strip reverse join nil? is_a? empty? + - * == != < > <= >= [] ! Integer Float String Array].to_h { [_1, true] }.freeze

    private

    def plan
      opens = @root.statements.body.select { |n| n.is_a?(Prism::ClassNode) && n.constant_path.is_a?(Prism::ConstantReadNode) && CLASSES.include?(n.name) && initialize_of(n) }
      return if opens.empty?
      raise GiveUp if code.match?(UNSEEN) || opens.any? { |n| n.body.body.size > 1 || heredocs_in?(n) } || @nodes.any? { |n| n.is_a?(Prism::EnsureNode) || n.is_a?(Prism::CaseMatchNode) || n.is_a?(Prism::MatchRequiredNode) }
      raise GiveUp if opens.any? { |n| n.name == :SystemCallError } && code.match?(/\b(?:Errno|IO|File|Dir|open|Process|Socket)\b|\bSystemCallError\./n)

      # 組み込みの操作が投げて、捕まえられずに終わる例外の文面は、計算し直せない
      raise GiveUp unless all_caught?(own_raises: true)

      @versions = opens.group_by(&:name).transform_values { |ns| ns.map { initialize_of(_1) } }
      check_file(opens)
      # 定義の前に動く文があれば、いくつ定義したかを数えて選ぶ
      @counted = !loud_before(top_index(opens.last)).empty?
      raise GiveUp if !@counted && @versions.any? { |_, ds| ds.size > 1 }

      opens.each { |n| @edits[n] = -> { opened_text(n) } }
      @versions.each { |k, ds| ds.each { |d| body(k, d) } }
      @nodes.grep(Prism::CallNode).each { |c| made(c) }
      @caught = @nodes.any? { |n| n.is_a?(Prism::RescueNode) || n.is_a?(Prism::RescueModifierNode) }
      @nodes.grep(Prism::CallNode).each { |c| raised(c) if c.name == :raise && c.receiver.nil? }
      @nodes.of(Prism::RescueNode, Prism::RescueModifierNode).each { |n| rescued(n) }
      prepend_definitions { "#{definitions.join("; ")};" }
    rescue GiveUp
      @edits.clear
    end

    def core(k) = Object.const_get(k)
    def above(k) = core(k).ancestors.grep(Class) - [core(k)]

    def initialize_of(n)
      return unless n.body.is_a?(Prism::StatementsNode)

      n.body.body.find { |d| d.is_a?(Prism::DefNode) && d.name == :initialize && d.receiver.nil? }
    end

    # 例外のクラスが、決まった使い方でしか出てこないこと
    def check_file(opens)
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| (%i[raise message to_s inspect exception new is_a? class] + CLASSES).include?(d.name) }

      @nodes.of(Prism::ClassNode, Prism::ConstantPathNode, Prism::ConstantReadNode, Prism::CallNode).each do |n|
        case n
        when Prism::ClassNode
          # 例外を継承したクラスの super と new は、置き換えた initialize を呼ぶ
          raise GiveUp if !opens.include?(n) && (CORE_NAMES.include?(n.name) || n.superclass && (!n.superclass.is_a?(Prism::ConstantReadNode) || error?(n.superclass.name) || @nodes.grep(Prism::ClassNode).none? { |c| c.name == n.superclass.name }))
        when Prism::ConstantPathNode then raise GiveUp if n.parent.nil? || error?(n.name)
        when Prism::ConstantReadNode then raise GiveUp if error?(n.name) && !plain_use?(n)
        when Prism::CallNode then raise GiveUp if n.name == :new && !n.receiver.is_a?(Prism::ConstantReadNode)
        end
      end
      # `cause` の例外は、計算し直していないことがある
      raise GiveUp if code.match?(/\bcause\b(?!:)/n) && @nodes.grep(Prism::RescueNode).any? do |r|
        !opens.include?(enclosing(r, Prism::ClassNode)) &&
          (enclosing(r, Prism::RescueNode, Prism::DefNode) || descendants(@parent[r]).count { _1.is_a?(Prism::RescueNode) } > 1 || descendants(r).any? { |c| c.is_a?(Prism::CallNode) && c.name == :raise })
      end
    end

    def error?(name) = Object.const_defined?(name) && core(name).is_a?(Class) && core(name) <= Exception

    def plain_use?(n)
      up = @parent[n]
      return true if up.is_a?(Prism::RescueNode) || (up.is_a?(Prism::ClassNode) && up.constant_path.equal?(n)) || (up.is_a?(Prism::ClassNode) && up.superclass.equal?(n))
      return up.name == :new || up.name == :=== if up.is_a?(Prism::CallNode)

      c = @parent[up] if up.is_a?(Prism::ArgumentsNode)
      c.is_a?(Prism::CallNode) && (%i[is_a? kind_of? instance_of? ==].include?(c.name) || (c.name == :raise && up.arguments[0].equal?(n)))
    end

    # --- 定義 ---

    def init_name(k, i) = "#{PREFIX}init_#{k}_#{i + 1}"
    def count_name(k) = "$#{PREFIX}inits_#{k}"

    def opened_text(n)
      d = initialize_of(n)
      i = @versions[n.name].index { _1.equal?(d) }
      from = (n.superclass || n.constant_path).location.end_offset
      gap = n.body && !@src.byteslice(from, n.body.location.start_offset - from).match?(/[\n;]/) ? ";" : ""
      "#{gap}#{render(from, n.end_keyword_loc.start_offset, [n.body])}#{"; #{count_name(n.name)} = #{i + 1}" if @counted}".b
    end

    # 文面を計算する関数の本体。super は、最後の文にちょうど1つ
    def body(k, d)
      raise GiveUp if d.body.nil? || d.parameters&.block || d.parameters&.requireds&.any? { !_1.is_a?(Prism::RequiredParameterNode) }

      last = d.body.is_a?(Prism::StatementsNode) ? d.body.body.last : raise(GiveUp)
      supers = descendants(d).select { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) }
      raise GiveUp unless supers.size == 1 && supers[0].equal?(last) && last.block.nil?

      descendants(d).each do |x|
        case x
        when Prism::SelfNode, Prism::ReturnNode, Prism::BlockNode, Prism::LambdaNode, Prism::YieldNode, Prism::ConstantPathNode then raise GiveUp
        when Prism::CallNode then raise GiveUp unless PURE[x.name] && (x.receiver || x.name.match?(/\A[A-Z]/)) && x.block.nil? && !method_names.include?(x.name)
        else raise GiveUp if x.class.name.match?(/InstanceVariable|ClassVariable|GlobalVariable|Constant\w*Write/)
        end
      end
      check_runtime(k, d)
      i = @versions[k].index { _1.equal?(d) }
      name = d.name_loc
      @edits[d] = -> { "def #{init_name(k, i)}".b + render(name.end_offset, d.location.end_offset, [d.parameters, d.body].compact) }
      as = last.is_a?(Prism::SuperNode) ? nil : passed_on(d) || raise(GiveUp)
      shape_check(k, last, as)
      up = maker_above(k)
      @edits[last] = -> { "#{up}(#{as ? as.join(", ") : last.arguments && render(last.arguments.location.start_offset, last.arguments.location.end_offset, [last.arguments])})" }
    end

    # 上のクラスとの間に、自分の initialize を持つ組み込みのクラスがあれば、そこには文面だけを渡すこと
    def shape_check(k, last, as)
      between = above(k).take_while { |a| !@versions.key?(a.name.to_sym) }
      return unless (between & NATIVE).any?

      args = as || last.arguments&.arguments || []
      raise GiveUp if args.size > 1 || args.any? { |a| a.is_a?(String) ? a.start_with?("*") || a.include?(":") : a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }
    end

    # 組み込みの操作が、この initialize のクラスの例外を投げても、引数1つで呼べること
    def check_runtime(k, d)
      ps = d.parameters
      need = ps ? ps.requireds.size + ps.posts.size : 0
      return if ps && need <= 1 && (need + ps.optionals.size >= 1 || ps.rest) && ps.keywords.none?(Prism::RequiredKeywordParameterNode)

      raise GiveUp if code.match?(RAISERS[k] || //n)
    end

    # クラス k の上の、置き換えた initialize を呼ぶ関数。なければ、文面をそのまま返す
    def maker_above(k)
      a = above(k).find { |x| @versions.key?(x.name.to_sym) }
      a ? maker(a.name.to_sym) : "#{PREFIX}init"
    end

    def maker(k) = @counted ? "#{PREFIX}inits_#{k}" : init_name(k, 0)

    # クラス c の new が最初に呼ぶ initialize が、置き換えたものなら [そのクラス, 途中の組み込みの initialize があるか]
    def initializer(c)
      native = false
      [core(c), *above(c)].each do |a|
        return [a.name.to_sym, native] if @versions.key?(a.name.to_sym)

        native ||= NATIVE.include?(a)
      end
      nil
    end

    # --- 例外を作るところ ---

    # `C.new(…)`
    def made(n)
      return unless n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && error?(n.receiver.name)
      return unless (k, native = initializer(n.receiver.name))
      raise GiveUp if n.block || n.safe_navigation? || heredocs_in?(n)

      as = n.arguments&.arguments || []
      kw = as.last if as.last.is_a?(Prism::KeywordHashNode)
      raise GiveUp if as.any?(Prism::ForwardingArgumentsNode) || (@counted && (kw || as.any?(Prism::SplatNode)))
      return @edits[n] = -> { "#{n.receiver.name}.new(#{maker(k)}(#{as.map { text(_1) }.join(", ")}))" } unless native

      given = kw ? as[0...-1] : as
      raise GiveUp unless %i[KeyError FrozenError].include?(n.receiver.name) && given.size <= 1 && given.none?(Prism::SplatNode) &&
                          (kw.nil? || kw.elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && read_only?(e.value) })

      @edits[n] = -> { "#{n.receiver.name}.new(#{["#{maker(k)}(#{given.map { text(_1) }.join})", *(text(kw) if kw)].join(", ")})" }
    end

    def raised(n)
      as = n.arguments&.arguments || []
      return bare_raise(n) if as.empty?

      kw = as.last if as.last.is_a?(Prism::KeywordHashNode)
      given = kw ? as[0...-1] : as
      raise GiveUp if given.empty? || n.block || heredocs_in?(n) || given.any?(Prism::SplatNode) || (kw && !(kw.elements.size == 1 && kw.elements[0].is_a?(Prism::AssocNode) && kw.elements[0].key.slice == "cause:" && read_only?(kw.elements[0].value)))

      first = given[0]
      value = case first
              when Prism::ConstantReadNode
                raise GiveUp unless error?(first.name)
                k, native = initializer(first.name)
                return if k.nil?
                raise GiveUp if given.size > 2 || (native && !%i[KeyError FrozenError NameError NoMethodError].include?(first.name))
                klass = first.name
                -> { "#{maker(k)}(#{given.drop(1).map { text(_1) }.join})" }
              when Prism::StringNode, Prism::InterpolatedStringNode
                raise GiveUp if given.size > 1
                k, = initializer(:RuntimeError)
                return if k.nil?
                klass = :RuntimeError
                -> { "#{maker(k)}(#{text(first)})" }
              when Prism::CallNode
                raise GiveUp unless given.size == 1 && first.name == :new && first.receiver.is_a?(Prism::ConstantReadNode) && error?(first.receiver.name)
                return if initializer(first.receiver.name).nil?
                -> { text(first) }
              when Prism::LocalVariableReadNode
                raise GiveUp unless given.size == 1 && exception_variable?(first)
                -> { first.name.to_s }
              else raise GiveUp
              end
      t = temp
      # cause を渡す raise は、クラスと文面で書く
      make, more = kw && klass ? ["#{klass}, ", ", #{kw.slice}"] : [nil, kw ? ", #{kw.slice}" : ""]
      made = klass && !kw ? -> { "#{klass}.new(#{value.call})" } : value
      @edits[n] = -> { @caught ? "(#{t} = #{made.call}; $#{PREFIX}own = true; raise(#{make}#{t}#{more}))".b : "raise(#{make}#{made.call}#{more})".b }
    end

    # 捕まえた例外か、`K.new` だけを入れる変数か
    def exception_variable?(v)
      writes = @nodes.select { |x| x.class.name.match?(/LocalVariable\w*(?:Write|Target)Node\z/) && x.name == v.name }
      params = @nodes.any? { |x| x.class.name.match?(/ParameterNode\z/) && x.respond_to?(:name) && x.name == v.name }
      !params && writes.any? && writes.all? { |w| (w.is_a?(Prism::LocalVariableTargetNode) && @parent[w].is_a?(Prism::RescueNode)) || (w.is_a?(Prism::LocalVariableWriteNode) && w.value.is_a?(Prism::CallNode) && w.value.name == :new && error?(w.value.receiver.name)) }
    end

    # 捕まえた例外をそのまま投げ直す
    def bare_raise(n)
      r = enclosing(n, Prism::RescueNode, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)
      raise GiveUp unless r.is_a?(Prism::RescueNode)

      t = (@kept ||= {}.compare_by_identity)[r] ||= temp
      @edits[n] = -> { "($#{PREFIX}own = #{t}; raise)" }
    end

    # --- 例外を受け取るところ ---

    def rescued(n)
      return @edits[n.rescue_expression] = -> { "($#{PREFIX}own = false; #{inner(n.rescue_expression)})".b } if n.is_a?(Prism::RescueModifierNode)

      kept = @kept && @kept[n]
      e = n.reference
      raise GiveUp unless e.nil? || e.is_a?(Prism::LocalVariableTargetNode)

      set = [("#{kept} = $#{PREFIX}own" if kept), (e ? "#{e.name} = #{PREFIX}ran(#{e.name})" : "$#{PREFIX}own = false")].compact.join("; ")
      if n.statements
        first = n.statements.body.first
        was = @edits[first]
        @edits[first] = -> { "#{set}; ".b + (was ? instance_exec(&was) : inner(first)) }
      else
        @edits[n] = -> { inner(n) + "; #{set}; nil".b }
      end
    end

    def definitions
      out = ["def #{PREFIX}init(m = nil) = m"]
      if @counted
        out += @versions.keys.map { "#{count_name(_1)} = 0" }
        @versions.each { |k, ds| out << "def #{maker(k)}(*a) = #{ds.each_index.reverse_each.map { |i| "#{count_name(k)} > #{i} ? #{init_name(k, i)}(*a) : " }.join}#{maker_above(k)}(*a)" }
      end
      return out unless @caught

      order = @versions.keys.sort_by.with_index { |k, i| [-above(k).size, i] } - UNCALLED - UNRAISED
      out << "$#{PREFIX}own = false"
      frozen = order.find { |k| FrozenError <= core(k) }
      out << frozen_definition(frozen) if frozen
      out << "def #{PREFIX}ran(e); o = $#{PREFIX}own; $#{PREFIX}own = false; " \
             "o || #{UNCALLED.map { "e.is_a?(#{_1})" }.join(" || ")} ? e : #{"e.is_a?(FrozenError) ? #{PREFIX}ran_frozen(e) : " if frozen}#{(order - [:FrozenError]).map { |k| "e.is_a?(#{k}) ? e.exception(#{maker(k)}(e.message)) : " }.join}e; end"
    end

    # 凍結した値を書き換えたときの例外。CRuby は「can't modify frozen String: 」までで initialize を呼び、値の inspect は後から同じ文字列に足す。
    # 受け取った文字列をそのまま super に渡せば足した分も見え、新しい文字列を渡せば見えない
    def frozen_definition(k)
      kept = @versions.values.flatten.all? { |d| descendants(d).none? { |x| x.is_a?(Prism::InterpolatedStringNode) || (x.is_a?(Prism::CallNode) && x.name != :to_s) } }
      same = kept ? "e" : "#{PREFIX}out_of_model(\"the message of a FrozenError whose initialize may copy it\")"
      "def #{PREFIX}ran_frozen(e); m = e.message; m = m[0, m.index(\": \") + 2]; t = #{maker(k)}(m); t == m ? #{same} : e.exception(t); end"
    end
  end
end
