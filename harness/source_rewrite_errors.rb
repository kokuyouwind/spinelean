# frozen_string_literal: true

require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_error_makers"
require_relative "source_rewrite_error_shown"

module SourceRewrite
  # 本体のある例外クラス（docs/decisions/2026-12-24-implicit-conversions.md）。意味論の例外の値は、クラスとメッセージだけを持つ。
  # 例外クラスを、本体が空の例外クラスと、中身（インスタンス変数とメソッド）を持つふつうのクラスに分け、例外に中身のオブジェクトを持たせる。
  #
  #   class Bad < StandardError          class Bad < StandardError; end; class Bad__sr_error < Exception__sr_error
  #     attr_reader :code                  attr_reader :code
  #     def initialize(m, code)            def initialize(m, code)
  #       super(m); @code = code             super(m); @code = code
  #     end                                end
  #   end                                end
  #   raise Bad.new("x", 3)              raise Bad__sr_error.new("x", 3).__sr_error
  #   e.code                             (e.is_a?(Bad) ? __sr_error_body(e) : e).code   （関数にする）
  #
  # 中身を持たせる・取り出すところ（__sr_error_with・__sr_error_body）は、harness/ast.rb が、意味論の例外が cause を置くところに読む。
  class ErrorPass < Pass
    include Prelude
    include ErrorMakers
    include ErrorShown

    SUFFIX = "#{PREFIX}error"
    ROOT = "Exception#{SUFFIX}"
    STATE = "@#{SUFFIX}"
    SLOT = "Slot#{SUFFIX}"
    # 引数がメッセージだけの（ほかを渡さなければそうなる）、組み込みの例外クラス
    BASES = %i[Exception StandardError RuntimeError ArgumentError TypeError NameError NoMethodError IndexError KeyError RangeError IOError EOFError
               ZeroDivisionError FloatDomainError FrozenError NotImplementedError ScriptError SecurityError EncodingError FiberError ThreadError
               RegexpError StopIteration LocalJumpError NoMatchingPatternError LoadError SyntaxError SystemStackError].freeze
    # 上のうち、メッセージのほかの引数も受け取るもの
    MORE_ARGS = %i[NameError NoMethodError KeyError FrozenError NoMatchingPatternError].freeze
    # 例外の中身・クラス・メソッドを、ほかの道から見せるか変えるもの
    REFLECTION = /(?:\b(?:backtrace|backtrace_locations|set_backtrace|full_message|instance_variables?|instance_variable_defined\?|remove_instance_variable|instance_eval|instance_exec|class_eval|module_eval|class_exec|eval|binding|define_method|define_singleton_method|method_missing|respond_to_missing\?|instance_methods|public_instance_methods|instance_method|method_defined\?|public_methods|singleton_methods|singleton_class|const_get|const_set|constants|subclasses|deconstruct|deconstruct_keys|Marshal|ObjectSpace|TracePoint|Ractor|refine|using|prepend|undef|undef_method|remove_method|def self\.inherited|method_added|exit_value|object_id|__id__)(?!\w)|\$@)/n
    # 例外のクラスを値として渡してよい、組み込みのメソッド
    CLASS_ARGS = %i[is_a? kind_of? instance_of? == != === p puts print].freeze
    CLASS_CALLS = %i[name to_s inspect === == != < <= > >= superclass ancestors hash].freeze
    # 例外がもともと持つメソッドのうち、このファイルで定義してよいもの
    SHOWN = %i[message to_s detailed_message].freeze
    # 中身のオブジェクトに聞くので、名前だけでは呼べないもの
    COPIED = %w[freeze frozen? dup clone exception].freeze
    # 意味論が、起こした例外の detailed_message に行が足されうるとして止めるもの
    DECORATED = %i[NameError NoMethodError ArgumentError TypeError].freeze
    OWN = (Exception.instance_methods - SHOWN).freeze
    MADE = %i[attr_reader attr_writer attr_accessor private public protected].freeze

    private

    # 受け取った文面の String を、書き換えるか同一性で比べるか。message は、呼ぶたびに新しい String を返す
    def message_kept?
      names = @nodes.grep(Prism::LocalVariableWriteNode).select { |w| w.value.is_a?(Prism::CallNode) && w.value.name == :message }.map(&:name)
      @nodes.grep(Prism::CallNode).any? do |n|
        r = n.receiver
        next false unless (r.is_a?(Prism::CallNode) && r.name == :message && r.receiver) || (r.is_a?(Prism::LocalVariableReadNode) && names.include?(r.name))

        n.name.end_with?("!") && n.name != :! || %i[equal? << []= concat replace insert prepend clear force_encoding object_id __id__].include?(n.name)
      end
    end

    # 中身を書き換える呼び出し
    CHANGES = %i[<< []= push append concat replace insert prepend unshift pop shift clear delete delete_at delete_if keep_if fill store update setbyte force_encoding].freeze

    # 例外を作るときに渡した変数か、例外の attr_reader で読んだ値を、後で書き換えるか。文面は作ったときに計算している
    def argument_changed?
      passed = @nodes.grep(Prism::CallNode).select { |n| %i[raise fail new exception].include?(n.name) && (n.name != :new || n.receiver.is_a?(Prism::ConstantReadNode) && @bodies.key?(n.receiver.name)) }
      names = passed.flat_map { |n| descendants(n.arguments).grep(Prism::LocalVariableReadNode).map(&:name) if n.arguments }.compact.to_set
      readers = @bodies.each_value.flat_map { |c| descendants(c) }.flat_map { |d| d.is_a?(Prism::DefNode) ? [d.name] : d.is_a?(Prism::CallNode) && d.name.start_with?("attr_") ? descendants(d).grep(Prism::SymbolNode).map { _1.unescaped.to_sym } : [] }.to_set
      # 別の変数に入れたものも同じ値
      shared = lambda do |x|
        x = x.body.body.last while x.is_a?(Prism::ParenthesesNode) && x.body.is_a?(Prism::StatementsNode)
        x.is_a?(Prism::LocalVariableReadNode) ? names.include?(x.name) : x.is_a?(Prism::CallNode) && x.receiver && readers.include?(x.name)
      end
      writes = @nodes.grep(Prism::LocalVariableWriteNode)
      loop do
        more = writes.select { |w| shared.(w.value) && !names.include?(w.name) || names.include?(w.name) && w.value.is_a?(Prism::LocalVariableReadNode) && !names.include?(w.value.name) }
        break if more.empty?

        more.each { |w| names.add(w.name); names.add(w.value.name) if w.value.is_a?(Prism::LocalVariableReadNode) }
      end
      kept = @bodies.each_value.flat_map { |c| descendants(c) }.any? { |d| d.is_a?(Prism::DefNode) && d.name == :to_s }
      @nodes.grep(Prism::CallNode).any? do |n|
        next false unless CHANGES.include?(n.name) || n.name.end_with?("!") && n.name != :!

        shared.(n.receiver) && (!n.receiver.is_a?(Prism::LocalVariableReadNode) || after?(n, passed)) || kept && n.receiver.is_a?(Prism::InstanceVariableReadNode) && @bodies.value?(enclosing(n, Prism::ClassNode, Prism::ModuleNode))
      end
    end

    # n が、sites のどれかより後で動きうるか。同じ繰り返しやブロックの中なら、前に書いてあっても後で動く
    def after?(n, sites)
      return true if sites.empty? || sites.any? { |s| s.location.start_offset < n.location.start_offset }

      out = n
      while (out = enclosing(out, Prism::WhileNode, Prism::UntilNode, Prism::ForNode, Prism::BlockNode, Prism::LambdaNode))
        return true if sites.any? { |s| out.location.start_offset <= s.location.start_offset && s.location.end_offset <= out.location.end_offset }
      end
      false
    end

    # 引数を取る to_s か、凍結した例外の @x に代入しうる形。FrozenError の文面に、中身のオブジェクトの名前が出る
    def frozen_write?
      inner = @bodies.each_value.flat_map { |c| descendants(c) }
      return true if inner.any? { |d| d.is_a?(Prism::DefNode) && d.name == :to_s && d.parameters }
      return false unless @nodes.of(Prism::CallNode, Prism::SymbolNode).any? { |n| n.is_a?(Prism::SymbolNode) ? n.unescaped == "freeze" : n.name == :freeze && !n.receiver.class.name.match?(/(?:String|Array|Hash|Symbol|Parentheses|Range)Node\z/) }

      code.match?(/\binstance_variable_set\b/n) || inner.any? { |x| x.class.name.match?(/InstanceVariable\w*(?:Write|Target)Node\z/) && enclosing(x, Prism::DefNode)&.name != :initialize }
    end

    # 例外でないクラスの to_s が、読むたびに何かを変えるか
    def changing_to_s?
      @nodes.grep(Prism::DefNode).any? do |d|
        d.name == :to_s && !@bodies.value?(enclosing(d, Prism::ClassNode, Prism::ModuleNode)) &&
          descendants(d).any? { |x| x.class.name.match?(/(?:Instance|Global|Class)Variable\w*WriteNode\z/) || x.is_a?(Prism::CallNode) && (x.receiver && CHANGES.include?(x.name) || %i[puts p print].include?(x.name)) }
      end
    end

    def plan
      read_classes
      return if @bodies.empty?

      raise GiveUp if code.match?(REFLECTION) || code.match?(/\.\s*message\s*\.\s*equal\?/n) || helpers_redefined? || code.match?(/\bdef to_sym\b/n) || first_statement.nil?
      # ふつうのクラスの `def self.fail` が受け取るクラスは、例外にしない
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| d.name == :fail && !@bodies.value?(enclosing(d, Prism::ClassNode, Prism::ModuleNode)) } || message_kept? || argument_changed? || changing_to_s? || frozen_write?

      @makers = { new: [], exception: [] }
      @maker_supers = []
      @late = []
      @mixers = {}
      @bodies.each_value { |c| members(c) }
      module_rescues
      @methods.each_key { |m| raise GiveUp unless (m.match?(/\A[A-Za-z_]\w*[?!=]?\z/) && !m.match?(/\Ato_(?![asi]\z)|\Acoerce\z/) || IMPLICIT.include?(m)) && !(OWN - IMPLICIT).include?(m) }
      raise GiveUp if (@methods.key?(:message) && code.match?(/\bdef to_str\b/n)) || core_text_reopened?

      @class_values = class_values_made?
      more_args
      %i[instance_variable_get instance_variable_set].each { |m| @methods[m] = roots.map(&:name) if code.match?(/\b#{m}\b/n) }
      @methods[:cause].concat(roots.map(&:name)) if code.match?(/\bcause\b/n)
      loose_text if @methods.key?(:to_s)
      reports if code.match?(/\bdetailed_message\b/n)
      @used = {}
      @asked = {}
      @wraps = {}.compare_by_identity
      @causes = code.match?(/\bcause\b/n)
      @raises = []
      @bodies.each_value { |c| loose_names(c) } if @loose
      @nodes.each { |n| use(n) }
      maker_supers
      class_values
      shown_places if @loose
      odd_methods
      @raises.each { |args, x, cause| @edits[args] = -> { caused(text(x), cause) } }
      replace_late
      @wraps.each { |r, name| wrap(r, name) }
      wrap_late
      @bodies.each { |name, c| @edits[c] = -> { class_text(name, c) } }
      uncaught if @methods.key?(:message)
      prepend_definitions { root_text }
    rescue GiveUp
      @edits.clear
    end

    # --- クラスを集める ---

    # 本体のある例外クラスと、それを継承したクラス
    def read_classes
      @bodies = {}
      @methods = Hash.new { |h, k| h[k] = [] }
      @functions = Hash.new { |h, k| h[k] = [] }
      errors = {}
      @nodes.grep(Prism::ClassNode).each do |c|
        next unless c.constant_path.is_a?(Prism::ConstantReadNode) && c.superclass.is_a?(Prism::ConstantReadNode)

        up = c.superclass.name
        errors[c.name] = c if errors.key?(up) || builtin?(up)
        next unless errors.key?(c.name) && (c.body || @bodies.key?(up))

        @bodies[c.name] = c
      end
      return if @bodies.empty?

      @plain = errors.keys.select { |k| !@bodies.key?(k) && @nodes.grep(Prism::ClassNode).all? { |c| c.name != k || @parent[@parent[c]].is_a?(Prism::ProgramNode) } }
      ups = @bodies.values.flat_map do |c|
        up = c.superclass.name
        [].tap { |l| (l << errors[up]; up = errors[up].superclass.name) while errors.key?(up) }
      end
      # 例外クラスそのものは空なので、先頭で定義する（呼び分けの関数が、どこから呼ばれてもクラスを読めるように）
      @first = @nodes.select { |c| @bodies.value?(c) || ups.include?(c) }.uniq.sort_by { _1.location.start_offset }
      (ups - @bodies.values).uniq.each { |c| @edits[c] = -> { "nil".b } }
      @first.each { |c| raise GiveUp if @nodes.grep(Prism::ConstantReadNode).any? { |n| n.name == c.name && n.location.start_offset < c.location.start_offset && enclosing(n, Prism::DefNode).nil? } }
      @nodes.grep(Prism::ClassNode).each { |c| raise GiveUp if @bodies.key?(c.constant_path.slice.to_sym) && !@bodies.value?(c) }
      @nodes.of(Prism::ModuleNode, Prism::ConstantWriteNode).each { |n| raise GiveUp if (n.is_a?(Prism::ModuleNode) || n.is_a?(Prism::ConstantWriteNode)) && @bodies.key?(n.name) }
      @first.each do |c|
        raise GiveUp unless @parent[@parent[c]].is_a?(Prism::ProgramNode) && (c.body.nil? || c.body.is_a?(Prism::StatementsNode)) && !heredocs_in?(c)

        base = c.superclass.name
        base = errors[base].superclass.name while errors.key?(base)
        raise GiveUp unless BASES.include?(base)
        raise GiveUp if super_value?(c)
      end
    end

    # initialize の中の `super(m)` の値（作っている例外そのもの）を使うか。入れ物のオブジェクトでは、値が違うものになる
    def super_value?(c)
      descendants(c).any? do |n|
        next false unless n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode)

        enclosing(n, Prism::DefNode).name == :initialize && value_used?(n)
      end
    end
    def builtin?(name) = CORE_NAMES.include?(name) && Object.const_defined?(name) && Object.const_get(name).is_a?(Class) && Object.const_get(name) <= Exception

    # 開き直した組み込みの例外クラスの本体
    def reopened_errors
      @reopened_errors ||= @nodes.grep(Prism::ClassNode).select { |n| n.superclass.nil? && CORE_NAMES.include?(n.name) && Object.const_get(n.name).then { _1.is_a?(Class) && _1 <= Exception } }
    end

    # 組み込みの例外クラスを開き直して、もともとあるメソッドか、本体のあるクラスのメソッドが呼ぶメソッドを足しているか。
    # 中身のオブジェクトは、足したメソッドを持たない
    def core_text_reopened?
      return false if reopened_errors.empty?

      added = reopened_errors.flat_map { |c| (c.body.is_a?(Prism::StatementsNode) ? c.body.body : []).map { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? ? d.name : raise(GiveUp) } }
      return true if added.intersect?(Exception.instance_methods + %i[initialize])

      @bodies.each_value.any? do |c|
        descendants(c).any? do |x|
          case x
          when Prism::CallNode then (x.receiver.nil? || x.receiver.is_a?(Prism::SelfNode)) && added.include?(x.name)
          when Prism::SuperNode, Prism::ForwardingSuperNode then added.include?(enclosing(x, Prism::DefNode)&.name)
          end
        end
      end
    end

    # `x.class` などで得たクラスから、名前を書かずに例外を作りうるか
    def class_values_made?
      calls = @nodes.grep(Prism::CallNode)
      calls.any? { |c| %i[class superclass ancestors].include?(c.name) && !shown?(c) } &&
        calls.any? do |c|
          if %i[new exception].include?(c.name) then !c.receiver.nil? && (!c.receiver.is_a?(Prism::ConstantReadNode) || unknown_class?(c.receiver)) && !c.receiver.is_a?(Prism::ConstantPathNode) && !c.receiver.is_a?(Prism::SelfNode)
          elsif c.receiver.nil? && %i[raise fail].include?(c.name)
            a = c.arguments&.arguments&.first
            a.is_a?(Prism::LocalVariableReadNode) || a.is_a?(Prism::InstanceVariableReadNode) || a.is_a?(Prism::ConstantReadNode) && unknown_class?(a) || (a.is_a?(Prism::CallNode) && a.name != :new)
          end
        end
    end

    # クラスの値 c を、名前を見せるか比べるだけに使うか
    def shown?(c)
      up = @parent[c]
      case up
      when Prism::CallNode then up.receiver.equal?(c) && CLASS_CALLS.include?(up.name) && up.name != :superclass && up.name != :ancestors
      when Prism::StatementsNode then @parent[up].is_a?(Prism::EmbeddedStatementsNode)
      when Prism::ArrayNode then shown?(up)
      when Prism::ArgumentsNode then @parent[up].then { |d| d.is_a?(Prism::CallNode) && %i[p puts print == !=].include?(d.name) }
      end
    end

    # KeyError.new("m", key: 1) のように、メッセージのほかを受け取る組み込みのクラスの initialize には、1つの値だけを渡す
    def more_args
      @bodies.each do |name, c|
        base = c.superclass.name
        base = @first.find { _1.name == base }.superclass.name while @first.any? { _1.name == base }
        next unless MORE_ARGS.include?(base)

        inits = descendants(c).select { |d| d.is_a?(Prism::DefNode) && d.name == :initialize }
        calls = inits.flat_map { |d| descendants(d).select { |n| n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode) } }
        calls += @nodes.grep(Prism::CallNode).select { |n| %i[new exception].include?(n.name) && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == name } if inits.empty?
        raise GiveUp if calls.any? { |n| n.is_a?(Prism::ForwardingSuperNode) ? !one_required?(inits[0]) : !one_value?(n) }
      end
    end

    def one_required?(d) = d.parameters.nil? || (d.parameters.compact_child_nodes.size <= 1 && d.parameters.requireds.size + d.parameters.optionals.size == d.parameters.compact_child_nodes.size)

    def one_value?(n)
      as = n.arguments&.arguments || []
      as.size <= 1 && !as[0].is_a?(Prism::SplatNode) && !as[0].is_a?(Prism::KeywordHashNode) && !as[0].is_a?(Prism::ForwardingArgumentsNode)
    end

    # 本体のある上のクラスを持たないもの
    def roots = @bodies.values.reject { @bodies.key?(_1.superclass.name) }

    def members(c)
      (c.body&.body || []).each do |d|
        case d
        when Prism::DefNode then method_def(c, d)
        when Prism::ConstantWriteNode, Prism::ClassVariableWriteNode then nil
        when Prism::SingletonClassNode then singleton_body(c, d)
        when Prism::AliasMethodNode
          raise GiveUp unless [d.new_name, d.old_name].all?(Prism::SymbolNode) && !OWN.include?(d.old_name.unescaped.to_sym)

          @methods[d.new_name.unescaped.to_sym] << c.name
        when Prism::CallNode
          next mixed_in(c, d) if d.name == :include && d.receiver.nil?
          # `raise K` は、private の `self.exception` も呼ぶ
          next @edits[d] = -> { "nil".b } if d.name == :private_class_method && !value_used?(d) && d.arguments&.arguments&.all? { |a| a.is_a?(Prism::SymbolNode) && a.unescaped == "exception" } && !called_maker?(c, :exception)
          raise GiveUp unless d.receiver.nil? && MADE.include?(d.name) && d.block.nil?

          (d.arguments&.arguments || []).each do |a|
            next method_def(c, a) if a.is_a?(Prism::DefNode)
            raise GiveUp unless a.is_a?(Prism::SymbolNode)

            name = a.unescaped.to_sym
            raise GiveUp if SHOWN.include?(name) && d.name.start_with?("p")
            @methods[name] << c.name if %i[attr_reader attr_accessor].include?(d.name)
            @methods[:"#{name}="] << c.name if %i[attr_writer attr_accessor].include?(d.name)
          end
        else raise GiveUp
        end
      end
    end

    # `class << self` の中の def だけを、`def self.f` にする
    def singleton_body(c, d)
      raise GiveUp unless d.expression.is_a?(Prism::SelfNode) && d.body.is_a?(Prism::StatementsNode) && d.body.body.all? { |x| x.is_a?(Prism::DefNode) && x.receiver.nil? }

      d.body.body.each do |x|
        next maker_def(c, x) if MAKERS.include?(x.name)

        function_def(c, x)
        at = x.name_loc.start_offset
        @edits[x] = -> { "def self.".b + render(at, x.location.end_offset, x.compact_child_nodes) }
      end
      @edits[d] = -> { render(d.expression.location.end_offset, d.end_keyword_loc.start_offset, [d.body]).sub(/\A\s*;/, "") }
    end

    # `K.exception(…)` と書いた呼び出しがあるか
    def called_maker?(c, f) = @nodes.grep(Prism::CallNode).any? { |n| n.name == f && n.receiver && (n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == c.name || unknown_class?(n.receiver)) }

    # `include M`。M は def だけのモジュールで、include のほかで名前を使わない（`e.is_a?(M)` は、例外そのもののクラスを見る）。`rescue M` は
    # module_rescues が読む
    def mixed_in(c, d)
      raise GiveUp if code.match?(/\b(?:ancestors|included_modules)\b/n)

      (d.arguments&.arguments || []).each do |a|
        raise GiveUp unless a.is_a?(Prism::ConstantReadNode)

        ms = @nodes.grep(Prism::ModuleNode).select { |m| m.constant_path.slice == a.name.to_s }
        raise GiveUp unless ms.size == 1 && @nodes.all? { |k| !k.is_a?(Prism::ConstantReadNode) || k.name != a.name || k.equal?(ms[0].constant_path) || @parent[k].is_a?(Prism::RescueNode) || (@parent[@parent[k]].is_a?(Prism::CallNode) && @parent[@parent[k]].name == :include) }

        (@mixers[a.name] ||= []) << c.name
        (ms[0].body.is_a?(Prism::StatementsNode) ? ms[0].body.body : []).each do |x|
          raise GiveUp unless x.is_a?(Prism::DefNode) && x.receiver.nil? && x.name != :to_s && descendants(x).none? { |y| y.is_a?(Prism::SelfNode) || (y.is_a?(Prism::CallNode) && y.receiver.nil? && OWN.include?(y.name) && !Object.private_method_defined?(y.name)) }

          method_def(c, x)
        end
      end
    end

    # `rescue M` を、M を include した例外クラスの並びにする
    def module_rescues
      modules = @nodes.grep(Prism::ModuleNode).filter_map { |m| m.name if m.constant_path.is_a?(Prism::ConstantReadNode) && @parent[@parent[m]].is_a?(Prism::ProgramNode) }
      rescued = @nodes.grep(Prism::RescueNode).flat_map(&:exceptions).select { |k| k.is_a?(Prism::ConstantReadNode) && modules.include?(k.name) }
      return if rescued.empty?
      raise GiveUp if code.match?(/\bextend\b/n) || @nodes.grep(Prism::DefNode).any? { |d| d.name == :=== } || reopened_errors.any?

      rescued.each do |k|
        # M を include するモジュールは、include したクラスから見えない
        raise GiveUp if @nodes.grep(Prism::ModuleNode).any? { |m| descendants(m).any? { |x| x.is_a?(Prism::CallNode) && %i[include included].include?(x.name) || x.is_a?(Prism::DefNode) && x.name == :included } }

        names = @mixers[k.name]
        @never ||= names.nil?
        @edits[k] = -> { (names || ["Never#{SUFFIX}"]).join(", ").b }
      end
    end

    def method_def(c, d)
      if d.receiver
        raise GiveUp unless d.receiver.is_a?(Prism::SelfNode)
        return maker_def(c, d) if MAKERS.include?(d.name)

        function_def(c, d)
      elsif d.name != :initialize then @methods[d.name] << c.name
      end
    end

    def function_def(c, d)
      raise GiveUp if %i[name to_s inspect === allocate].include?(d.name)

      @functions[d.name] << c.name
    end

    # `e.detailed_message` を、中身のオブジェクトに聞く
    def reports
      raise GiveUp if DECORATED.intersect?(@bodies.keys.map { root_class(_1) })

      @reports = true
      @methods[:detailed_message] = roots.map(&:name)
    end

    # to_s は、例外を作ったときに1度だけ計算して、例外のメッセージにする。後で変わらない文字列だけ
    def settled_text
      # to_s から読めるインスタンス変数を持つクラス
      seen = @bodies.keys.select { |k| overrides?(k) }
      seen |= seen.map { |k| @bodies[k].superclass.name } & @bodies.keys while (seen.map { |k| @bodies[k].superclass.name } & @bodies.keys - seen).any?
      raise GiveUp if code.match?(/\binstance_variable_set\b/n) || @methods.any? { |m, ks| m.end_with?("=") && (ks & seen).any? }
      raise GiveUp if @mixers.any? { |m, ks| (ks & seen).any? && @nodes.grep(Prism::ModuleNode).any? { |x| x.name == m && descendants(x).any? { |y| y.class.name.match?(/InstanceVariable\w*(?:Write|Target)Node\z/) } } }

      @bodies.values_at(*seen).each do |c|
        descendants(c).each do |n|
          next unless n.class.name.match?(/InstanceVariable\w*(?:Write|Target)Node\z/)
          raise GiveUp unless enclosing(n, Prism::DefNode)&.name == :initialize
        end
        (c.body&.body || []).each do |d|
          raise GiveUp if d.is_a?(Prism::DefNode) && d.name == :to_s && !(d.body.is_a?(Prism::StatementsNode) && d.body.body.size == 1 && string?(d.body.body[0]))
          raise GiveUp if d.is_a?(Prism::CallNode) && descendants(d).any? { |a| a.is_a?(Prism::SymbolNode) && a.unescaped == "to_s" }
        end
      end
    end

    def string?(n)
      case n
      when Prism::StringNode then true
      when Prism::InterpolatedStringNode then n.parts.all? { |x| x.is_a?(Prism::StringNode) || (x.is_a?(Prism::EmbeddedStatementsNode) && x.statements && x.statements.body.all? { still?(_1) }) }
      when Prism::SuperNode, Prism::ForwardingSuperNode then n.is_a?(Prism::ForwardingSuperNode) || (n.arguments.nil? && n.block.nil?)
      when Prism::CallNode then n.name == :+ && string?(n.receiver) && n.arguments&.arguments&.size == 1 && string?(n.arguments.arguments[0])
      end
    end

    # 何度読んでも同じ値の式。インスタンス変数は、initialize のほかで代入しない
    def still?(n)
      case n
      when Prism::InstanceVariableReadNode, Prism::StringNode, Prism::IntegerNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::ConstantReadNode then true
      when Prism::InterpolatedStringNode then string?(n)
      when Prism::CallNode
        args = n.arguments&.arguments || []
        return false unless n.block.nil? && args.all? { still?(_1) }

        n.receiver.nil? ? args.empty? && read_attribute?(n.name) : %i[inspect to_s name class size length join + - *].include?(n.name) && still?(n.receiver)
      when Prism::SelfNode then true
      end
    end

    # 例外クラスの attr_reader だけで定義した名前か
    def read_attribute?(name)
      return false if @nodes.grep(Prism::DefNode).any? { |d| d.name == name }

      @nodes.grep(Prism::CallNode).any? { |a| a.name == :attr_reader && inside(a) == :body && descendants(a).any? { |s| s.is_a?(Prism::SymbolNode) && s.unescaped == name.to_s } }
    end

    # --- 使うところ ---

    def use(n)
      case n
      when Prism::ConstantReadNode then class_use(n) if @bodies.key?(n.name)
      when Prism::ConstantPathNode
        raise GiveUp if n.parent.nil? && @bodies.key?(n.name)
      when Prism::SelfNode then self_use(n)
      when Prism::CallNode then call(n)
      when Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode
        receiver(n, n.read_name) || receiver(n, n.write_name)
      when Prism::CallTargetNode
        raise GiveUp if @methods.key?(n.name)
      when Prism::SymbolNode
        raise GiveUp if COPIED.include?(n.unescaped) && (up = @parent[n]) && (up.is_a?(Prism::BlockArgumentNode) || up.is_a?(Prism::ArgumentsNode) && ErrorMakers::CLASS_TAKERS.include?(@parent[up].name))
        symbol(n) if @methods.key?(n.unescaped.to_sym)
      end
    end

    def class_use(n)
      up = @parent[n]
      case up
      when Prism::ClassNode, Prism::RescueNode, Prism::WhenNode then nil
      when Prism::ConstantPathNode then @edits[n] = -> { "#{n.name}#{SUFFIX}" }
      when Prism::CallNode
        return class_value(n) unless up.receiver.equal?(n)
        raise GiveUp if up.safe_navigation?

        if %i[new exception].include?(up.name)
          raise GiveUp if up.name == :exception && up.arguments&.arguments&.any?(Prism::KeywordHashNode)

          make(up, n.name, nil)
        elsif @functions.key?(up.name) then @edits[n] = -> { "#{n.name}#{SUFFIX}" }
        else raise GiveUp unless CLASS_CALLS.include?(up.name)
        end
      when Prism::ArgumentsNode
        c = @parent[up]
        if c.is_a?(Prism::CallNode) && %i[raise fail].include?(c.name) && c.receiver.nil? && up.arguments[0].equal?(n) && !own_raise?(c) then raising(c, n)
        else class_value(n) unless c.is_a?(Prism::CallNode) && CLASS_ARGS.include?(c.name)
        end
      else
        # `in Bad => e` と `in Bad | Worse`
        class_value(n) unless up.is_a?(Prism::InNode) || up.is_a?(Prism::CapturePatternNode) || up.is_a?(Prism::AlternationPatternNode)
      end
    end

    # `Bad.new(…)`
    def make(call, klass, own)
      raise GiveUp if @edits[call]

      after = call.message_loc.end_offset
      head = own || "#{klass}#{SUFFIX}."
      # `new` は自作の `self.new` を、`exception` は自作の `self.exception` を呼ぶ
      if own_maker?(klass, call.name)
        args = -> { render(after, call.location.end_offset, [call.arguments, call.block].compact) }
        return @edits[call] = -> { "#{head}#{SUFFIX}_#{call.name}#{args.call}".b }
      end
      # 下のクラスだけの `self.new`
      raise GiveUp if own && @makers[call.name].any? { |k| under?(k, klass) }

      @edits[call] = -> { "#{head}new#{render(after, call.location.end_offset, [call.arguments, call.block].compact)}.#{SUFFIX}".b }
    end

    # 本体のあるクラス k が、klass の下か
    def under?(k, klass)
      k = @bodies[k].superclass.name while @bodies.key?(k) && k != klass
      k == klass
    end

    # `raise Bad, "x"`
    def raising(call, n)
      as = call.arguments.arguments
      as = as.dup
      as.pop if (cause = cause_of(as))
      raise GiveUp if as.size > 2 || as.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::SplatNode) || a.is_a?(Prism::BlockArgumentNode) }

      @edits[call.arguments] = -> { caused(own_maker?(n.name, :exception) ? raised(n.name, "(#{text(as[1]) if as[1]})") : "#{n.name}#{SUFFIX}.new#{"(#{text(as[1])})" if as[1]}.#{SUFFIX}", cause) }
    end

    # `raise …, cause: x` の x
    def cause_of(as)
      h = as.last
      return unless h.is_a?(Prism::KeywordHashNode) && h.elements.size == 1 && h.elements[0].is_a?(Prism::AssocNode) && h.elements[0].key.slice.match?(/\A:?cause:?\z/)

      raise GiveUp if h.elements[0].value.is_a?(Prism::ImplicitNode)
      h.elements[0].value
    end

    # 起こす例外の文面。cause を読むファイルでは、起こしたときの `$!`（か `cause:` の値）を、中身のオブジェクトに持たせる
    def caused(exc, cause) = (@causes ? "#{SUFFIX}_caused(#{exc}#{", #{text(cause)}" if cause})" : exc).b

    # いま扱っている例外を起こし直す `rescue => e; raise e` の e か（cause は変わらない。意味論が、同じ例外として読む）
    def handled?(x)
      return x.is_a?(Prism::GlobalVariableReadNode) && x.name == :$! unless x.is_a?(Prism::LocalVariableReadNode)

      n = @parent[x]
      n = @parent[n] until n.nil? || n.is_a?(Prism::RescueNode) || n.is_a?(Prism::DefNode) || n.is_a?(Prism::BlockNode) || n.is_a?(Prism::LambdaNode)
      n.is_a?(Prism::RescueNode) && n.reference.is_a?(Prism::LocalVariableTargetNode) && n.reference.name == x.name &&
        @nodes.none? { |w| w.class.name.match?(/LocalVariable\w*(?:Write|Target)Node/) && w.name == x.name && !w.equal?(n.reference) && inside?(w, n) }
    end

    def inside?(n, top)
      n = @parent[n] until n.nil? || n.equal?(top)
      !n.nil?
    end

    # クラスで書いていない `raise x`
    def raised_value(call)
      as = call.arguments&.arguments&.dup or return
      cause = cause_of(as)
      as.pop if cause
      # `raise x, "m"` は、x の写しを作る
      if as.size > 1 && !as[0].is_a?(Prism::ConstantReadNode) && !as[0].is_a?(Prism::ConstantPathNode)
        raise GiveUp if cause

        return value_raise(call)
      end
      return if as.size != 1 || !@causes

      x = as[0]
      made = x.is_a?(Prism::CallNode) && %i[new exception].include?(x.name) && x.receiver.is_a?(Prism::ConstantReadNode)
      return if x.is_a?(Prism::ConstantReadNode) || x.is_a?(Prism::StringNode) || x.is_a?(Prism::InterpolatedStringNode) || (made && !@bodies.key?(x.receiver.name)) || (cause && !made)
      return if handled?(x)
      raise GiveUp if heredocs_in?(call)

      @raises << [call.arguments, x, cause]
    end

    # 例外クラスの本体の中のノードなら、そのメソッドが例外のものか（:object）、クラスのものか（:class）
    def inside(n)
      c = enclosing(n, Prism::ClassNode)
      return unless c && @bodies.value?(c)

      d = enclosing(n, Prism::DefNode) or return :body
      d.receiver || @parent[@parent[d]].is_a?(Prism::SingletonClassNode) ? :class : :object
    end

    def self_use(n)
      kind = inside(n) or return
      up = @parent[n]
      return if up.is_a?(Prism::DefNode) || up.is_a?(Prism::SingletonClassNode)
      raise GiveUp if kind != :object && !(up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && (@functions.key?(up.name) || up.name == :new))
      return if kind != :object
      # 中身のオブジェクトが持つメソッド
      return if up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && (@methods.key?(up.name) || SHOWN.include?(up.name))
      return if up.class.name.match?(/Call(?:Operator|Or|And)WriteNode/) && @methods.key?(up.read_name)
      # 例外のもともとのメソッドのうち、起こしたときに変わる値を読むもの
      raise GiveUp if up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && up.name.match?(/\Abacktrace|\Aset_backtrace|\Afull_message/)
      raise GiveUp if up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && (%i[dup clone exception].include?(up.name) || up.name == :freeze && value_used?(up))
      return if up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && %i[cause freeze frozen? instance_variable_get instance_variable_set].include?(up.name)
      # to_s の中で中身のオブジェクトを作ると、また to_s が呼ばれる
      if %i[initialize to_s].include?(enclosing(n, Prism::DefNode).name)
        raise GiveUp unless up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && up.name == :class

        @klass = true
        return @edits[up] = -> { "#{SUFFIX}_klass".b }
      end

      keep
      @edits[n] = -> { SUFFIX }
    end

    # 中身のオブジェクトが、自分の例外を覚える（self を何度読んでも同じ例外になるように）
    def keep
      raise GiveUp if @bodies.each_value.any? { |c| descendants(c).any? { |x| x.is_a?(Prism::CallNode) && x.name == :freeze && (x.receiver.nil? || x.receiver.is_a?(Prism::SelfNode)) } }

      @keeps = true
    end

    # 例外のメソッドの中の `cause`
    def own_cause(n)
      raise GiveUp if n.arguments || n.block || n.safe_navigation? || enclosing(n, Prism::DefNode).nil? || %i[initialize to_s].include?(enclosing(n, Prism::DefNode).name)

      keep
      @edits[n] = -> { "#{SUFFIX}_slot(#{SUFFIX}).cause".b }
    end

    def call(n)
      kind = inside(n)
      own = n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)
      if own && kind
        raise GiveUp if n.name == :cause && kind != :object
        return own_cause(n) if n.name == :cause

        if kind == :class
          return make(n, enclosing(n, Prism::ClassNode).name, "#{"self." if n.receiver}") if n.name == :new
          raise GiveUp if %i[name to_s inspect allocate exception superclass].include?(n.name)
        elsif n.receiver.nil?
          # 中身のオブジェクトの freeze は、例外でなく中身を返す
          raise GiveUp if n.name == :freeze && value_used?(n)
          raise GiveUp if OWN.include?(n.name) && !Object.private_method_defined?(n.name) && !%i[is_a? kind_of? nil? class freeze frozen? instance_variable_get instance_variable_set].include?(n.name)
          @edits[n] = -> { "#{SUFFIX}.#{inner(n)}" } if %i[is_a? kind_of?].include?(n.name)
        end
        return
      end
      if n.name == :respond_to?
        # RespondPass の関数は、このファイルのクラスについては表で答えてから、残りの値に聞く
        return if enclosing(n, Prism::DefNode)&.name.to_s.start_with?("#{PREFIX}responds")

        a = n.arguments&.arguments&.first
        raise GiveUp unless a.is_a?(Prism::SymbolNode) && !own && n.arguments.arguments.size == 1
        return asked(n, a.unescaped.to_sym)
      end
      return copied(n) if %i[freeze frozen? dup clone].include?(n.name) && !own && !fixed?(n.receiver)
      return copied(n) if n.name == :exception && n.arguments && !own && (!n.receiver.is_a?(Prism::ConstantReadNode) || unknown_class?(n.receiver))
      raise GiveUp if %i[send public_send __send__ method public_method extend].include?(n.name) && !own && !literal_name?(n)

      raised_value(n) if n.receiver.nil? && %i[raise fail].include?(n.name)
      receiver(n, n.name) unless own
    end

    # `e.respond_to?(:code)`
    def asked(n, name)
      return unless @methods.key?(name)
      raise GiveUp if n.safe_navigation? || heredocs_in?(n) || code.match?(/\b(?:private|protected)\b/n) || CORE_ERRORS.any? { Object.const_get(_1).method_defined?(name) }

      @asked[name] = true
      @edits[n] = -> { "#{helper(name)}_ok(#{text(n.receiver)})".b }
    end

    # 例外でないとわかる値
    def fixed?(r)
      case r
      when Prism::ParenthesesNode then r.body.is_a?(Prism::StatementsNode) && r.body.body.size == 1 && fixed?(r.body.body[0])
      when Prism::CallNode then %i[+ - * +@ -@ map to_s to_a to_h join %].include?(r.name)
      else [Prism::StringNode, Prism::InterpolatedStringNode, Prism::ArrayNode, Prism::HashNode, Prism::ConstantReadNode, Prism::SymbolNode, Prism::IntegerNode, Prism::RangeNode].any? { r.is_a?(_1) }
      end
    end

    # `x.send(:f)` の f が、例外クラスのメソッドでないとわかるか
    def literal_name?(n)
      a = n.arguments&.arguments&.first
      a.is_a?(Prism::SymbolNode) && a.unescaped != "initialize" && !@methods.key?(a.unescaped.to_sym) && !SHOWN.include?(a.unescaped.to_sym)
    end

    # 例外クラスのメソッドを呼びうる受け手を、例外なら中身のオブジェクトにする
    def receiver(n, name)
      return unless @methods.key?(name) && !(@loose && name == :to_s) && !IMPLICIT.include?(name)

      r = n.receiver
      return if r.nil? || r.is_a?(Prism::SelfNode) || r.is_a?(Prism::StringNode) || r.is_a?(Prism::InterpolatedStringNode) || r.is_a?(Prism::IntegerNode) || r.is_a?(Prism::ArrayNode) || r.is_a?(Prism::HashNode)
      return if r.is_a?(Prism::ConstantReadNode)
      raise GiveUp if heredocs_in?(r)

      @wraps[r] = name
    end

    def wrap(r, name)
      @used[name] = true
      was = @edits[r]
      @edits[r] = -> { "#{helper(name)}(#{was ? instance_exec(&was) : inner(r)})" }
    end

    def helper(name) = "#{SUFFIX}_of_#{name.match?(/\A\w/) ? name.to_s.sub("?", "_p").sub("!", "_bang").sub("=", "_set") : SourceRewrite.plain_name(name)}"

    def symbol(n)
      up = @parent[n]
      if up.is_a?(Prism::BlockArgumentNode)
        name = n.unescaped.to_sym
        @used[name] = true
        t = temp
        return @edits[up] = -> { "{ |#{t}| #{helper(name)}(#{t}).#{name} }" } unless paren_args?(@parent[up])

        raise GiveUp if @parent[up].arguments

        call = @parent[up]
        # `f(&:m)` の括弧ごと置き換える
        from = call.opening_loc.start_offset
        @edits[call] = -> { render(call.location.start_offset, from, [call.receiver].compact) + " { |#{t}| #{helper(name)}(#{t}).#{name} }".b }
      elsif up.is_a?(Prism::ArgumentsNode) && inside(n) == :body then nil
      elsif up.is_a?(Prism::AliasMethodNode) || up.is_a?(Prism::AssocNode) then nil
      elsif up.is_a?(Prism::ArgumentsNode) && @parent[up].is_a?(Prism::CallNode) && %i[send public_send __send__ method public_method inject reduce].include?(@parent[up].name) then raise GiveUp
      end
    end

    def paren_args?(call)
      raise GiveUp unless call.is_a?(Prism::CallNode) && !@edits[call]

      !call.opening_loc.nil?
    end

    # --- 文面 ---

    def class_text(name, c)
      up = c.superclass.name
      base = @bodies.key?(up) ? "#{up}#{SUFFIX}" : ROOT
      body = render(c.superclass.location.end_offset, c.end_keyword_loc.start_offset, [c.body].compact)
      text = overrides?(name) && !loose?(name) ? '"#{to_s}"' : "#{SUFFIX}_text"
      shown = " def #{SUFFIX}_raise = raise(#{name}.new(\"\#{message}\"));" if @methods.key?(:message)
      "class #{name}#{SUFFIX} < #{base}; #{maker_text(name, text)}#{" def #{SUFFIX}_klass = #{name};" if @klass} def #{SUFFIX}_name = #{name.to_s.gsub(/(?<=\w)__sr_(?=[A-Z])/, "::").dump};#{shown} #{body.to_s.sub(/\A\s*;/, "")}end".b
    end

    # 例外を作る中身のメソッド
    def maker_text(name, text)
      return "def #{SUFFIX} = #{SUFFIX}_with(#{name}.new(#{text}), self);" unless @keeps

      "def #{SUFFIX}; @#{SUFFIX}_made = #{SUFFIX}_with(#{name}.new(#{text}), self) if @#{SUFFIX}_made.nil?; @#{SUFFIX}_made; end;"
    end

    def overrides?(name)
      return false unless @methods.key?(:to_s)

      while @bodies.key?(name)
        return true if @methods[:to_s].include?(name)

        name = @bodies[name].superclass.name
      end
      false
    end

    def root_text
      # to_s を持つクラスがあると、OperatorPass がファイル中の文字列にするところを書き換えるので、使うときだけ足す
      own_to_s = @bodies.each_value.any? { |c| descendants(c).any? { |n| (n.is_a?(Prism::CallNode) || n.is_a?(Prism::DefNode)) && n.name == :to_s && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) } } && !@loose
      # to_s の呼び出しを書き出すファイルの、中身のクラスの message
      own_text = "def #{OWN_TEXT} = @#{SUFFIX}_text.nil? ? #{SUFFIX}_name : \"\#{@#{SUFFIX}_text}\"; " if @loose
      out = [*@first.map { |c| "class #{c.name} < #{c.superclass.name}; end" }, "class #{ROOT}; def initialize(m = nil); @#{SUFFIX}_text = m; end; def #{SUFFIX}_text = @#{SUFFIX}_text.nil? ? nil : \"\#{@#{SUFFIX}_text}\".to_sym; def #{SUFFIX}_name = \"\"; " \
             "#{maker_methods}#{report_method}#{own_text}#{"def to_s = @#{SUFFIX}_text.nil? ? #{SUFFIX}_name : \"\#{@#{SUFFIX}_text}\"; " if own_to_s}def message = #{@loose ? OWN_TEXT : own_to_s ? "to_s" : "@#{SUFFIX}_text.nil? ? #{SUFFIX}_name : \"\#{@#{SUFFIX}_text}\""}; end",
             # cause を読むファイルでは、中身と cause の入れ物を持たせる
             *("class #{SLOT}; attr_reader :body; attr_accessor :cause; def initialize(s); @body = s; @cause = nil; end; end" if @causes),
             "def #{SUFFIX}_with(e, s); e.instance_variable_set(:#{STATE}, #{@causes ? "#{SLOT}.new(s)" : "s"}); e; end",
             "def #{SUFFIX}_#{@causes ? "slot" : "body"}(e) = e.instance_variable_get(:#{STATE})",
             *("def #{SUFFIX}_body(e) = #{SUFFIX}_slot(e).body" if @causes)]
      if @causes
        tops = @methods[:cause].map { |k| "e.is_a?(#{k})" }.join(" || ")
        out << "def #{SUFFIX}_state(e) = #{tops} ? #{SUFFIX}_slot(e) : nil"
        # CRuby の決まり: `cause:` がなければ、まだ cause のないときだけ `$!`。nil と、輪になるときは何もしない（`cause:` は作ったばかりの例外にだけ書けるので、輪にならない）
        out << "def #{SUFFIX}_caused(e, *c); s = #{SUFFIX}_state(e); return e if s.nil? || s.body.frozen? || (c.empty? && !s.cause.nil?); x = c.empty? ? $! : c[0]; " \
               "raise TypeError, \"exception object expected\" unless x.nil? || x.is_a?(Exception); " \
               "n = x; until n.nil?; if s.equal?(#{SUFFIX}_state(n)); return e; end; t = #{SUFFIX}_state(n); n = t.nil? ? n.cause : t.cause; end; " \
               "s.cause = x; e; end"
      end
      out += @used.keys.map do |name|
        tops = @methods[name].uniq
        missing = "r.is_a?(Exception) ? raise(NoMethodError, \"undefined method '#{name}' for an instance of \#{r.class.name}\") : " if missing?(name)
        "def #{helper(name)}(r) = #{tops.map { |k| "r.is_a?(#{k})" }.join(" || ")} ? #{SUFFIX}_#{name == :cause ? "slot" : "body"}(r) : #{missing}r"
      end
      out += @asked.keys.map do |name|
        "def #{helper(name)}_ok(r) = #{@methods[name].uniq.map { |k| "r.is_a?(#{k})" }.join(" || ")} ? true : r.is_a?(Exception) ? false : r.respond_to?(:#{name})"
      end
      out << "class Never#{SUFFIX} < Exception; end" if @never
      out.concat(maker_texts, shown_texts)
      out.map { "#{_1}; " }.join
    end

    # CRuby の `rb_decorated_message`（highlight なし）
    def report_method
      return "" unless @reports

      "def detailed_message(highlight: false); return #{PREFIX}out_of_model(\"detailed_message with highlight\") if highlight; m = message; return #{PREFIX}out_of_model(\"message that does not return a String\") unless m.is_a?(String); " \
        "i = m.index(\"\\n\"); m.empty? ? #{SUFFIX}_name : i.nil? ? \"\#{m} (\#{#{SUFFIX}_name})\" : \"\#{m[0...i]} (\#{#{SUFFIX}_name})\#{m[i..]}\"; end; "
    end

    # 本体のクラスのほかの例外に name を呼ぶと、いつも NoMethodError か。引数は受け手の後に評価するので、動く式が引数にないときだけ
    def missing?(name)
      return false if CORE_ERRORS.any? { |c| k = Object.const_get(c); k.method_defined?(name) || k.private_method_defined?(name) } || reopened_errors.any? { |c| descendants(c).any? { |d| d.is_a?(Prism::DefNode) && d.name == name } } || code.match?(/(?<!class)\.name\b|\.(?:receiver|args)\b/n)

      @nodes.of(Prism::DefNode, Prism::CallNode).none? { |d| (d.is_a?(Prism::DefNode) && d.name == name && owner_class(d).nil?) || (d.is_a?(Prism::CallNode) && d.name == name && d.receiver && (d.block || (d.arguments&.arguments || []).any? { !constant?(_1) })) }
    end

    # 捕まえない例外の文面は、Ruby が message を呼んで決める。message を定義し直したら、トップレベルの文を囲んで、その文面で終わらせる
    def uncaught
      run = nil
      flush = lambda do
        first, last = run&.first, run&.last
        run = nil
        next if first.nil?

        a = @edits[first]
        @edits[first] = -> { "begin; #{a ? instance_exec(&a) : inner(first)}".b }
        z = @edits[last]
        names = @methods[:message].uniq.join(", ")
        t = temp
        @edits[last] = -> { "#{z ? instance_exec(&z) : inner(last)}; rescue #{names} => #{t}; #{SUFFIX}_body(#{t}).#{SUFFIX}_raise; end".b }
      end
      @root.statements.body.each do |s|
        quiet = quiet?(s) || s.is_a?(Prism::ClassNode) || s.is_a?(Prism::ModuleNode)
        if quiet && !(run && s.is_a?(Prism::LocalVariableWriteNode)) then flush.call
        else
          raise GiveUp if heredocs_in?(s)

          (run ||= []) << s
        end
      end
      flush.call
    end
  end
end
