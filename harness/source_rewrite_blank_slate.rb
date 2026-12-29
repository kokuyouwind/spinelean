# frozen_string_literal: true

require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_namespaces"

module SourceRewrite
  # `class B < BasicObject`（docs/decisions/2026-12-24-core-bases.md）。親を Object にして、Object にあって BasicObject にないメソッドの
  # 呼び出しを、B の値なら NoMethodError になるようにする。
  #
  #   class B < BasicObject; def hi = 1; end     class B; def inspect = raise(NoMethodError, …); …; def hi = 1; end
  #   x.class                                    __sr_blank_class(x).class
  #
  # `__sr_blank_class(v)` は、v が B の値なら NoMethodError を投げ、ほかの値はそのまま返す。B のメソッドの中の、レシーバのない呼び出しは、
  # Kernel の関数にもトップレベルのメソッドにも届かないので、その場で NoMethodError にする。
  class BlankSlatePass < Pass
    include Prelude

    OBJECT = (Object.public_instance_methods - BasicObject.public_instance_methods - %i[pretty_print pretty_print_cycle pretty_print_inspect pretty_print_instance_variables to_json to_yaml]).freeze
    # メソッドの一覧や上のクラスを見るもの、写すもの
    HIDDEN = /\b(?:instance_methods?|public_instance_methods?|private_instance_methods|public_methods|private_methods|methods|singleton_methods|method_defined\?|public_method_defined\?|private_method_defined\?|public_method|define_method|define_singleton_method|class_eval|module_eval|class_exec|instance_eval|instance_exec|instance_variables|superclass|ancestors|allocate|Marshal|ObjectSpace|undef|undef_method|remove_method|prepend|refine|full_message|binding|eval|const_missing|const_get|const_defined\?|super_method|Delegator|SimpleDelegator)(?!\w)/n
    # 組み込みのメソッドが、値に黙って呼ぶ名前
    IMPLICIT = %i[inspect to_s hash].freeze

    private

    def plan
      @blanks = {}
      @nodes.grep(Prism::ClassNode).each { |n| @blanks[n.name] = n if blank?(n) }
      return if @blanks.empty?
      raise GiveUp if (plain_execs? ? code.gsub(/\.instance_exec\b/n, "") : code).match?(HIDDEN) || @blanks.values.any? { |c| !readable?(c) }

      @tops = @nodes.grep(Prism::DefNode).select { |n| n.receiver.nil? && enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil? }.map(&:name)
      raise GiveUp if @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::DefinedNode, Prism::CallNode, Prism::WhenNode).any? { |n| root?(n) || hidden_use?(n) }

      # クラスの、BasicObject の側から順に、定義したメソッドの名前
      @names = @blanks.to_h { |k, c| [k, names(c)] }
      @missing = @blanks.keys.select { |k| chain(k).any? { |u| @names[u].include?(:method_missing) } }
      @guards = {}
      @blanks.each_value { |c| edit_class(c) }
      @nodes.grep(Prism::CallNode).each { |n| call(n) }
      @nodes.of(Prism::SymbolNode, Prism::StringNode).each { |n| symbol(n) if n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode) }
      raise GiveUp if front? && @blanks.each_value.any? { |c| named_before?(c) }

      # 見張りがクラスの定義より前に呼ばれうるときは、クラスも先に作る
      prepend_definitions { "#{@blanks.select { front? }.map { |k, c| "class #{k}#{" < #{up_name(c)}" if @blanks.key?(up_name(c))}; #{added(c)}; end; " }.join}#{@guards.values.join("; ")};" } unless @guards.empty? && !front?
    rescue GiveUp
      @edits.clear
    end

    def blank?(n)
      up = n.superclass
      up = nil if up.is_a?(Prism::ConstantPathNode) && !up.parent.nil?
      up.respond_to?(:name) && (up.name == :BasicObject || @blanks.key?(up.name))
    end

    # トップレベルの、1度だけ開く、def と attr_* だけのクラスか
    def readable?(c)
      c.constant_path.is_a?(Prism::ConstantReadNode) && @parent[@parent[c]].is_a?(Prism::ProgramNode) && !heredocs_in?(c) &&
        @nodes.of(Prism::ClassNode, Prism::ModuleNode).count { |k| (k.is_a?(Prism::ClassNode) || k.is_a?(Prism::ModuleNode)) && k.name == c.name } == 1 && (c.body.nil? || c.body.is_a?(Prism::StatementsNode)) &&
        members(c).all? do |d|
          case d
          when Prism::DefNode then d.receiver.nil? && !%i[respond_to? respond_to_missing? class initialize_copy is_a? raise].include?(d.name)
          when Prism::CallNode then d.receiver.nil? && %i[attr_reader attr_writer attr_accessor].include?(d.name) && d.arguments&.arguments&.all?(Prism::SymbolNode)
          when Prism::ConstantWriteNode then constant?(d.value)
          end
        end
    end

    # 名前がクラスの定義にしか出てこないクラスか。値は1つも作れない
    def unmade?(k)
      (@unmade ||= {}).fetch(k) do
        @unmade[k] = members(@blanks[k]).none?(Prism::ConstantWriteNode) && !hooks? && @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).none? { |n| n.name == k && !n.equal?(@blanks[k].constant_path) } &&
                     !code.match?(/\b(?:subclasses|constants)\b/n)
      end
    end

    # `x.instance_exec(…) { … }` のブロックが、どれも self を使わないか
    def plain_execs?
      @nodes.grep(Prism::CallNode).select { _1.name == :instance_exec }.all? do |n|
        n.receiver && n.block.is_a?(Prism::BlockNode) && descendants(n.block).none? do |x|
          x.is_a?(Prism::SelfNode) || x.is_a?(Prism::DefNode) || x.is_a?(Prism::CallNode) && x.receiver.nil? || x.class.name.match?(/InstanceVariable|ClassVariable|Constant|Yield|Super|Class|Module/)
        end
      end
    end

    def members(c) = c.body&.body || []

    def names(c)
      members(c).flat_map do |d|
        case d
        when Prism::DefNode then [d.name]
        when Prism::CallNode then d.arguments.arguments.flat_map { |a| [*(a.unescaped unless d.name == :attr_writer), *("#{a.unescaped}=" unless d.name == :attr_reader)] }.map(&:to_sym)
        else []
        end
      end
    end

    def chain(k)
      out = [k]
      out << up_name(@blanks[out.last]) while @blanks.key?(up_name(@blanks[out.last]))
      out
    end

    def up_name(c) = c.superclass.name

    # `defined?` の中の呼び出し、トップレベルの include（Object に入るので B には届かない）、クラスの定義より前に動く所での B
    def hidden_use?(n)
      case n
      when Prism::DefinedNode then descendants(n).any?(Prism::CallNode)
      when Prism::CallNode then n.receiver.nil? && %i[include extend].include?(n.name) && enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil?
      # `when v` は `v === x` を呼ぶ
      when Prism::WhenNode then n.conditions.any? { |c| !fixed_value?(c) && !named_class?(c) && !c.is_a?(Prism::RangeNode) && !c.is_a?(Prism::RegularExpressionNode) }
      when Prism::ConstantReadNode then @blanks.key?(n.name) && n.location.start_offset < @blanks[n.name].location.start_offset && enclosing(n, Prism::DefNode).nil?
      end
    end

    # B の値かを、上のクラスやモジュールで見る所
    def root?(n)
      return false unless (n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)) && %i[Object Kernel BasicObject].include?(n.name)
      # 前の段が足した関数（ObjectPass の、クラスの名前を戻すものなど）
      return false if enclosing(n, Prism::DefNode)&.name&.start_with?(PREFIX)

      up = @parent[n]
      !(up.is_a?(Prism::ClassNode) && up.superclass.equal?(n)) && !(up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && up.name == :new && n.name != :BasicObject)
    end

    def error(name, klass) = "raise(NoMethodError, \"undefined method '#{name}' for an instance of #{klass}\")"

    def edit_class(c)
      root = !@blanks.key?(up_name(c))
      at = c.constant_path.location.end_offset
      @edits[c] = lambda do
        # 先に作ってあり、中身もない。2度開くと、後の段がメソッドの一覧を作れない
        next "" if front? && c.body.nil?

        up = root ? "" : " < #{up_name(c)}"
        body = c.body ? render(c.superclass.location.end_offset, c.location.end_offset, [c.body]) : render(c.superclass.location.end_offset, c.location.end_offset, [])
        "#{@src.byteslice(c.location.start_offset, at - c.location.start_offset)}#{up}; #{"#{added(c)};" unless front?}".b + body.b
      end
      members(c).grep(Prism::DefNode).each { |d| inside(c, d) }
    end

    # クラスを先に作るか。ErrorFieldsPass が足した関数は、控える変数を作る文より後で B を見る
    def front?
      early? && !@guards.empty? || @nodes.grep(Prism::GlobalVariableWriteNode).any? { |n| n.name.start_with?("$#{PREFIX}") && n.location.start_offset < @blanks.values.map { |c| c.location.start_offset }.max }
    end

    # 最後の B の定義より前に、メソッドを呼びうる文があるか
    def early?
      return @early unless @early.nil?

      last = @blanks.values.map { |c| c.location.start_offset }.max
      @early = @nodes.grep(Prism::CallNode).any? { |n| n.location.start_offset < last && enclosing(n, Prism::DefNode).nil? && !(n.receiver.nil? && %i[attr_reader attr_writer attr_accessor private protected public require].include?(n.name)) }
    end

    # 足すメソッド
    def added(c)
      own = chain(c.name).flat_map { |k| @names[k] }
      IMPLICIT.reject { |m| own.include?(m) }.map { |m| "def #{m} = #{@missing.include?(c.name) ? "#{PREFIX}out_of_model(\"#{m} of a subclass of BasicObject with method_missing\")" : error(m, c.name)}" }.join("; ")
    end

    # B のメソッドの中。定数は Object を探さない
    def inside(c, d)
      descendants(d).each do |x|
        case x
        when Prism::ConstantReadNode
          raise GiveUp unless chain(c.name).any? { |k| members(@blanks[k]).any? { |m| m.is_a?(Prism::ConstantWriteNode) && m.name == x.name } } || @parent[x].is_a?(Prism::ConstantPathNode)
        when Prism::ConstantPathNode
          raise GiveUp unless x.parent.nil? && x.name
          @edits[x] = -> { x.name.to_s }
        when Prism::SuperNode, Prism::ForwardingSuperNode
          raise GiveUp if OBJECT.include?(d.name) || @tops.include?(d.name)
        when Prism::DefNode then raise GiveUp unless x.equal?(d)
        when Prism::CallNode then bare_call(c, x) if x.receiver.nil? || x.receiver.is_a?(Prism::SelfNode)
        end
      end
    end

    # self への呼び出し。このファイルの下のクラスが定義していれば、そちらへ届く
    def bare_call(c, x)
      # self のクラスになりうるもの。下のクラスから順に
      kinds = @blanks.keys.select { |k| chain(k).include?(c.name) }.sort_by.with_index { |k, i| [-chain(k).size, i] }
      lacking = kinds.reject { |k| chain(k).any? { |u| @names[u].include?(x.name) } }
      return if lacking.empty?
      return unless OBJECT.include?(x.name) || Object.private_method_defined?(x.name) || @tops.include?(x.name)
      # 定義があるクラスとないクラスが混ざる
      raise GiveUp if lacking.size != kinds.size || %i[initialize].include?(x.name) || @missing.include?(c.name) || x.safe_navigation? || x.attribute_write?

      as = x.arguments&.arguments || []
      raise GiveUp if as.any? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { |k| a.is_a?(k) } }
      # 名前だけの呼び出しは、ローカル変数の書き忘れかもしれないので NameError になる
      bare = x.variable_call?
      @edits[x] = lambda do
        raised = kinds.map do |k|
          e = bare ? "raise(NameError, \"undefined local variable or method '#{x.name}' for an instance of #{k}\")" : error(x.name, k)
          k == kinds.last ? e : "is_a?(#{k}) ? #{e} : "
        end.join
        raised = "(#{raised})" if kinds.size > 1
        as.empty? ? raised : "(#{[*as.map { |a| text(a) }, raised].join("; ")})"
      end
    end

    # レシーバのある呼び出し
    def call(n)
      # ErrorFieldsPass が足した関数は、受け手がこのクラスの値かを先に調べる
      return if enclosing(n, Prism::DefNode)&.name&.start_with?("#{PREFIX}error_")
      return if n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) && enclosing(n, Prism::ClassNode)&.then { @blanks.key?(_1.name) }
      return unless OBJECT.include?(n.name) || @tops.include?(n.name) || Object.private_method_defined?(n.name)
      return if constant?(n.receiver) || named_class?(n.receiver)
      # NoMethodError を投げる定義を足した
      return if IMPLICIT.include?(n.name) && n.arguments.nil? && n.block.nil?

      lacking = @blanks.keys.reject { |k| unmade?(k) || chain(k).any? { |u| @names[u].include?(n.name) } }
      return if lacking.empty?
      raise GiveUp if heredocs_in?(n.receiver) || n.name == :== || (n.arguments && !n.arguments.arguments.all? { |a| read_only?(a) || a.is_a?(Prism::ConstantReadNode) || a.is_a?(Prism::ConstantPathNode) || (a.is_a?(Prism::KeywordHashNode) && a.elements.all? { |e| e.is_a?(Prism::AssocNode) && read_only?(e.key) && read_only?(e.value) }) })

      fn = "#{PREFIX}blank_#{SourceRewrite.plain_name(n.name)}"
      # 下のクラスから順に見る。その名前を持つクラスの値は、そのまま返す
      order = @blanks.keys.sort_by.with_index { |k, i| [-chain(k).size, i] }
      @guards[fn] = "def #{fn}(v) = #{order.map { |k| "v.is_a?(#{k}) ? #{result(k, n.name, lacking)} : " }.join}v"
      r = n.receiver
      was = @edits[r]
      @edits[r] = -> { "#{fn}(#{was ? instance_exec(&was) : inner(r)})" }
    end

    # 組み込みのクラスか、このファイルのクラス・モジュールの名前か
    def named_class?(n) = (n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)) && class_name?(n.name) && !value_name?(n.name)

    # クラスやモジュールのほかの値を入れた定数の名前か。同じ名前が、別の場所ではクラスのこともある
    def value_name?(name) = @nodes.grep(Prism::ConstantWriteNode).any? { |c| c.name == name && !maker?(c.value) }

    def maker?(v) = v.is_a?(Prism::CallNode) && v.receiver.is_a?(Prism::ConstantReadNode) && %i[Struct Data Class Module].include?(v.receiver.name)

    def class_name?(name)
      CORE_NAMES.include?(name) || @nodes.any? do |c|
        next false unless c.respond_to?(:name) && c.name == name

        c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode) || (c.is_a?(Prism::ConstantWriteNode) && maker?(c.value))
      end
    end

    def result(k, name, lacking)
      return "v" unless lacking.include?(k)

      @missing.include?(k) ? "#{PREFIX}out_of_model(\"#{name} of a subclass of BasicObject with method_missing\")" : error(name, k)
    end

    # `&:class` や `send(:class)`
    def symbol(n)
      up = @parent[n]
      up = @parent[up] if up.is_a?(Prism::ArgumentsNode)
      raise GiveUp if (up.is_a?(Prism::BlockArgumentNode) || (up.is_a?(Prism::CallNode) && %i[send __send__ public_send method].include?(up.name))) && (OBJECT.include?(n.unescaped.to_sym) || @tops.include?(n.unescaped.to_sym))
    end
  end

  # `BasicObject.new`（docs/decisions/2026-12-25-basic-object-new.md）。名前だけのクラスのオブジェクトにする。残りは BlankSlatePass が書き換える。
  #
  #   BasicObject.new                 class Basic__sr_new < BasicObject; end; Basic__sr_new.new
  #   e.message                       e.message.gsub("Basic__sr_new", "BasicObject")
  #
  class BlankNewPass < Pass
    include Prelude
    include ShownNames

    # ObjectPass が名前を戻す "Object__sr_new" を含まない名前にする
    NAME = "Basic#{PREFIX}new"

    private

    def plan
      return if @nodes.grep(Prism::CallNode).none? { |n| basic_new?(n) } || @src.match?(/^__END__$/n)
      # 同じ名前のクラスを開き直しているか、代入している
      raise GiveUp if @nodes.of(Prism::ClassNode, Prism::ConstantWriteNode).any? { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ConstantWriteNode)) && n.name == :BasicObject }

      @nodes.grep(Prism::CallNode).each { |n| @edits[n] = -> { "#{NAME}.new" } if basic_new?(n) }
      names
      prepend_definitions { "class #{NAME} < BasicObject; end;" }
    rescue GiveUp
      @edits.clear
    end

    def basic_new?(n)
      n.is_a?(Prism::CallNode) && n.name == :new && n.arguments.nil? && n.block.nil? && !n.safe_navigation? &&
        (n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.is_a?(Prism::ConstantPathNode) && n.receiver.parent.nil?) && n.receiver.name == :BasicObject
    end

    # 足したクラスの名前が見えるのは、例外の message だけ。値にクラスや名前を尋ねると、NoMethodError になる
    def class_value?(_) = false
    def show_call(n, own) = n.name == :class ? nil : super
    def name_call(n, own) = n.name == :message || rescue_variable?(n.receiver) || last_error?(n.receiver) ? super : nil
    def last_error?(n) = n.is_a?(Prism::GlobalVariableReadNode) && n.name == :$!

    def show_p(n)
      super if descendants(n).any? { |x| rescue_variable?(x) || last_error?(x) }
    end

    def back = ".gsub(\"#{NAME}\", \"BasicObject\")"
  end
end
