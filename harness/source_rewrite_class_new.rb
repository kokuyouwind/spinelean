# frozen_string_literal: true

require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_namespaces"

module SourceRewrite
  # `Class.new(P) { … }` を、`class` で書いたクラスにする（docs/decisions/2026-12-24-builtin-blocks.md）。
  #
  #   K = Class.new(P) do def f = 1; end   → class K < P; def f = 1; end
  #   k = Class.new(P) { def f = 1 }       → class Class__sr_1 < P; def f = 1; end; k = Class__sr_1
  #   Class.new(P) { def f = 1 }.new.f     → 同じく
  #   M = Module.new do def f = 1; end     → module M; def f = 1; end
  #
  # 名前のないクラスは、1度しか通らない場所か、すぐに `.new` を呼ぶところだけ（2度通れば別のクラスになる）。
  # 名前のないクラスの名前（番地つき）が表示されうるところは、意味論の対象外で止める。
  class ClassNewPass < Pass
    include Prelude
    include ShownNames
    include ValuedPrint

    NAME = "Class#{PREFIX}"
    # 定義の途中や、クラスの一覧・名前・祖先を見せるもの
    REFUSED = /\b(?:inherited|method_added|singleton_method_added|const_missing|ObjectSpace|subclasses|remove_const|const_source_location|BasicObject|TracePoint|binding|eval|autoload)\b/n
    # 名前のないクラスで、名前や中身を見せるもの
    ANONYMOUS = /\b(?:ancestors|const_set|class_eval|class_exec|module_eval|singleton_class|define_singleton_method|Marshal|source_location|set_temporary_name|full_message|detailed_message)\b/n
    # 1度しか通らない式だけでできている親
    ONCE = [Prism::StatementsNode, Prism::LocalVariableWriteNode, Prism::InstanceVariableWriteNode, Prism::GlobalVariableWriteNode, Prism::ConstantWriteNode, Prism::CallNode, Prism::ArgumentsNode,
            Prism::ArrayNode, Prism::ParenthesesNode, Prism::BeginNode, Prism::IfNode, Prism::UnlessNode, Prism::ElseNode, Prism::EnsureNode, Prism::RescueNode].freeze

    # 値が定数に入ると、クラスにその名前が付く
    CONSTANT_WRITES = /::Constant\w*(?:Write|Target)Node\z/

    # モジュールは親にできない（TypeError）
    CORE_CLASSES = %i[Array Class Complex Data Dir Encoding Enumerator Fiber File Float Hash IO Integer MatchData Method Module Mutex Numeric Object Proc Queue Random
                      Range Rational Regexp Set String StringIO Struct Symbol Thread Time UnboundMethod].freeze

    private

    def plan
      news = @nodes.select { |n| class_new?(n) }
      return if news.empty? || code.match?(REFUSED) || helpers_redefined?

      named, others = news.partition { |n| named?(n) }
      named.each { |n| w = @parent[n]; @edits[w] = -> { class_text(n, w.name) } if liftable?(n) && !names_itself?(n.block, w.name) }
      others = [] if code.match?(ANONYMOUS)
      # 中にもう1つあるものは、内側だけ
      others = others.select { |n| anonymous?(n) && liftable?(n) && !names_itself?(n.block, nil) && movable?(n) && news.none? { |x| !x.equal?(n) && descendants(n).any? { |d| d.equal?(x) } } }
      return if others.empty?

      saved = @edits.dup
      @flows = others.any? { |n| escapes?(n) }
      @renamed = constants_named?(others)
      names
      # 名前を隠す書き換えが、同じ文を書き換えていることがある
      lift(others)
    rescue GiveUp
      @edits.clear
      @edits.update(saved || {})
    end

    def class_new?(n)
      return false unless n.is_a?(Prism::CallNode) && n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && !n.safe_navigation?

      as = n.arguments&.arguments || []
      return false unless n.receiver.name == :Class || n.receiver.name == :Module && as.empty? && named?(n)

      as.size <= 1 && as.all? { |a| a.is_a?(Prism::ConstantReadNode) || a.is_a?(Prism::ConstantPathNode) } && (n.block.nil? || n.block.is_a?(Prism::BlockNode)) && !heredocs_in?(n)
    end

    # `K = Class.new …` が、トップレベルかクラス・モジュールの本体の文で、K をほかで定義していないか
    def named?(n)
      w = @parent[n]
      return false unless w.is_a?(Prism::ConstantWriteNode) && @parent[w].is_a?(Prism::StatementsNode)

      up = @parent[@parent[w]]
      return false unless [Prism::ProgramNode, Prism::ClassNode, Prism::ModuleNode].any? { |k| up.is_a?(k) }

      @nodes.none? { |x| !x.equal?(w) && !x.is_a?(Prism::ConstantReadNode) && !x.is_a?(Prism::CallNode) && x.class.name.match?(/Constant\w*(?:Write|Target)|ClassNode|ModuleNode/) && x.respond_to?(:name) && x.name == w.name && x.location.start_offset < w.location.start_offset }
    end

    def anonymous?(n)
      return false if exception?(n.arguments&.arguments&.first)
      return true if top_of(n) && !class_seen? && only_made?(n)

      up = @parent[n]
      up = @parent[up] while ONCE.any? { |k| up.is_a?(k) }
      return true if up.is_a?(Prism::ProgramNode) && !code.match?(/\b(?:retry|redo)\b/n) && top_of(n)

      pooled?(n)
    end

    # 何度も通る、ブロックのない `Class.new(P)`。通るたびに別のクラスになるように、先に POOL 個作っておき、順に使う。足りなければ対象外
    POOL = 8

    def pooled?(n)
      return false unless n.block.nil? && n.receiver.name == :Class && !@parent[n].class.name.match?(/::(?:Constant|Multi)\w*Write|::ArrayNode/) && plain_superclass?(n) && top_of(n)

      (@pooled ||= {}.compare_by_identity)[n] = true
    end

    # クラスやモジュールの中では、include・継承したものの中の同じ名前が先に見つかることがある
    def plain_superclass?(n)
      up = n.arguments&.arguments&.first
      up.nil? || enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil? || @nodes.of(Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode).map { |d| d.name if d.respond_to?(:name) }.count(up.slice.to_sym) <= 1
    end

    def pool_text(name) = "((#{pool_count(name)} += 1) > #{POOL} ? #{PREFIX}out_of_model(\"many anonymous classes\") : [#{pool(name).join(", ")}][#{pool_count(name)} - 1])"

    def pool(name) = Array.new(POOL) { "#{name}_#{_1}" }

    def pool_count(name) = "$#{PREFIX}made_#{name.delete_prefix(NAME)}"

    # 例外のクラスか。捕まえずに終わると、Ruby がクラスの名前を表示する
    def exception?(up, seen = [])
      return false if up.nil?
      return true unless up.is_a?(Prism::ConstantReadNode)
      return CORE_ERRORS.include?(up.name) if CORE_NAMES.include?(up.name)
      return false if seen.include?(up.name)

      seen += [up.name]
      @nodes.of(Prism::ClassNode, Prism::ConstantWriteNode).any? do |x|
        next false unless (x.is_a?(Prism::ClassNode) || x.is_a?(Prism::ConstantWriteNode)) && x.name == up.name

        x.is_a?(Prism::ClassNode) ? exception?(x.superclass, seen) : !class_new?(x.value) || exception?(x.value.arguments&.arguments&.first, seen)
      end
    end

    # 捕まえた例外のほかの値の、クラスを調べるところがあるか
    def class_seen?
      @nodes.of(Prism::CallNode, Prism::SymbolNode).any? { |x| (x.is_a?(Prism::CallNode) && (x.name == :instance_of? || (x.name == :class && !(x.receiver && rescue_variable?(x.receiver))))) || (x.is_a?(Prism::SymbolNode) && %w[class instance_of?].include?(x.unescaped)) }
    end

    # 値を `.new` の受け手にしか使わないか。通るたびに別のクラスを作っても、同じクラスでも、違いは見えない
    def only_made?(x, depth = 0)
      return false if depth > 3

      up = @parent[x]
      case up
      when Prism::CallNode then up.receiver.equal?(x) && up.name == :new
      when Prism::LocalVariableWriteNode
        @parent[up].is_a?(Prism::StatementsNode) && !@parent[up].body.last.equal?(up) &&
          @nodes.all? { |r| r.equal?(up) || !r.respond_to?(:name) || r.name != up.name || !r.class.name.include?("LocalVariable") || (r.is_a?(Prism::LocalVariableReadNode) && only_made?(r, depth + 1)) }
      when Prism::StatementsNode
        d = @parent[up]
        return false unless d.is_a?(Prism::DefNode) && up.body.last.equal?(x) && @nodes.grep(Prism::SymbolNode).none? { |r| r.unescaped.to_sym == d.name } && @nodes.grep(Prism::DefNode).count { |r| r.name == d.name } == 1

        @nodes.all? { |r| !r.is_a?(Prism::CallNode) || r.name != d.name || only_made?(r, depth + 1) }
      else false
      end
    end

    # n を含むトップレベルの文。上のクラスが、その前に定義されていなければ nil
    def top_of(n)
      s = n
      s = @parent[s] until @parent[@parent[s]].is_a?(Prism::ProgramNode)
      up = n.arguments&.arguments&.first
      return s if up.nil?
      return nil unless up.is_a?(Prism::ConstantReadNode)
      return (s if CORE_ERRORS.include?(up.name) || CORE_CLASSES.include?(up.name)) if CORE_NAMES.include?(up.name)

      # クラスの中に書いたクラスは、名前だけでは上に出せない
      s if @root.statements.body.any? { |x| (x.is_a?(Prism::ClassNode) || x.is_a?(Prism::ConstantWriteNode)) && x.name == up.name && x.location.start_offset < s.location.start_offset }
    end

    # 本体を `class` の本体に移しても同じに動くか
    def liftable?(n)
      b = n.block
      return true if b.nil?
      return false unless b.body.nil? || b.body.is_a?(Prism::StatementsNode)
      return false unless b.parameters.nil? || param(b)

      inside = descendants(b)
      return false if inside.any? { |x| moved?(x, b) }

      # ブロックの中の定数は、書いた場所の外側から探す。上のクラスの中の定数は見えない
      hidden = @nodes.select { |x| x.class.name.match?(/ConstantWriteNode|ClassNode|ModuleNode/) && x.respond_to?(:name) && enclosing(x, Prism::ClassNode, Prism::ModuleNode) && !enclosing(n, Prism::ClassNode, Prism::ModuleNode).equal?(enclosing(x, Prism::ClassNode, Prism::ModuleNode)) }.map(&:name)
      # 見つからない定数の例外は、クラスの名前を見せる
      known = @nodes.select { |x| x.respond_to?(:name) && x.class.name.match?(/Constant\w*(?:Write|Target)|ClassNode|ModuleNode/) }.map(&:name)
      inside.none? { |x| x.is_a?(Prism::ConstantReadNode) && (hidden.include?(x.name) || !(known.include?(x.name) || Object.const_defined?(x.name))) }
    end

    # `|k|` の k
    def param(b)
      ps = b.parameters
      return unless ps.is_a?(Prism::BlockParametersNode) && ps.locals.empty? && ps.parameters&.compact_child_nodes&.size == 1 && ps.parameters.requireds[0].is_a?(Prism::RequiredParameterNode)

      ps.parameters.requireds[0].name
    end

    def moved?(x, b)
      case x
      when Prism::ConstantWriteNode, Prism::ClassNode, Prism::ModuleNode, Prism::ConstantPathWriteNode, Prism::ConstantOrWriteNode, Prism::SuperNode, Prism::ForwardingSuperNode
        !enclosing(x, Prism::DefNode).nil? && inside?(enclosing(x, Prism::DefNode), b) ? !x.is_a?(Prism::SuperNode) && !x.is_a?(Prism::ForwardingSuperNode) : true
      when Prism::ReturnNode, Prism::BreakNode, Prism::NextNode, Prism::YieldNode
        d = enclosing(x, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)
        d.nil? || d.equal?(b)
      else
        return true if x.class.name.include?("ClassVariable")

        x.respond_to?(:depth) && x.class.name.include?("LocalVariable") && outer_variable?(x, b)
      end
    end

    # 本体の途中では、クラスにまだ名前がなく、代入する定数 const もない。それを読むか
    def names_itself?(b, const)
      return false if b.nil?

      descendants(b).any? do |x|
        next false if x.equal?(b) || inside?(enclosing(x, Prism::DefNode), b)
        next true if x.is_a?(Prism::ConstantReadNode) && x.name == const && !enclosing(x, Prism::LambdaNode)
        next !@parent[x].is_a?(Prism::SingletonClassNode) && !@parent[x].is_a?(Prism::DefNode) && !receiver?(x) if class_itself?(x, b)

        x.is_a?(Prism::CallNode) && (x.receiver.nil? || class_itself?(x.receiver, b)) && (%i[name to_s inspect p puts print].include?(x.name) || named_in_def?(x.name))
      end
    end

    def class_itself?(x, b) = x.is_a?(Prism::SelfNode) || (x.is_a?(Prism::LocalVariableReadNode) && x.name == param_of(b))

    def param_of(b) = b.parameters && param(b)

    def receiver?(x) = @parent[x].is_a?(Prism::CallNode) && @parent[x].receiver.equal?(x)

    # name という def の中で、自分の名前を見せうるか
    def named_in_def?(name) = @nodes.grep(Prism::DefNode).any? { |d| d.name == name && d.body && d.body.slice.b.match?(/\b(?:name|to_s|inspect|self)\b/n) }

    # 本体を、n を含む文の前に動かしてもよいか。定義だけの本体か、n が文の最初に必ず動くとき
    def movable?(n)
      return true if n.block.nil? || n.block.body.nil? || (quiet?(n.block.body) && descendants(n.block).none? { |x| x.is_a?(Prism::GlobalVariableWriteNode) && !inside?(enclosing(x, Prism::DefNode), n.block) })

      up = @parent[n]
      up = @parent[up] while up.is_a?(Prism::LocalVariableWriteNode) || up.is_a?(Prism::GlobalVariableWriteNode) || up.is_a?(Prism::InstanceVariableWriteNode)
      up.is_a?(Prism::StatementsNode) && @parent[up].is_a?(Prism::ProgramNode)
    end

    def inside?(d, b) = !d.nil? && d.location.start_offset > b.location.start_offset

    SCOPES = [Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::ProgramNode].freeze

    # ブロックの外の変数か、本体の途中のローカル変数（`|k|` の k を読むところを除く）
    def outer_variable?(x, b)
      s = x
      (x.depth + 1).times { s = enclosing(s, *SCOPES) }
      return !(x.is_a?(Prism::LocalVariableReadNode) && x.name == param(b)) if s.equal?(b)

      s.location.start_offset < b.location.start_offset
    end

    # `class name < P; 本体; end`。`|k|` の k は、クラスの名前にする
    def class_text(n, name)
      b = n.block
      up = n.arguments&.arguments&.first
      if b && (k = b.parameters && param(b))
        descendants(b.body).each { |x| @edits[x] = -> { name.to_s } if x.is_a?(Prism::LocalVariableReadNode) && x.name == k } if b.body
      end
      body = b&.body
      # 行の番号を変えない
      lines = ->(from, to) { "\n".b * @src.byteslice(from, to - from).count("\n") }
      head, tail = body ? [lines.(n.location.start_offset, body.location.start_offset), lines.(body.location.end_offset, n.location.end_offset)] : ["", lines.(n.location.start_offset, n.location.end_offset)]
      return "module #{name}; #{head}#{text(body) if body}; #{tail}end" if n.receiver.name == :Module

      "class #{name}#{" < #{text(up)}" if up}; #{head}#{body ? text(body) : up ? "" : "attr_writer :#{PREFIX}w"}; #{tail}end"
    end

    def lift(news)
      news.group_by { |n| top_of(n) }.each do |top, ns|
        made = ns.map { |n| [n, "#{NAME}#{@counter.n += 1}"] }
        made.each { |n, name| @edits[n] = -> { @pooled&.key?(n) ? pool_text(name) : name } }
        was = @edits[top]
        texts = -> { made.flat_map { |n, name| @pooled&.key?(n) ? ["#{pool_count(name)} = 0", *pool(name).map { one_line(class_text(n, _1)) }] : [one_line(class_text(n, name))] } }
        @edits[top] = -> { "#{instance_exec(&texts).join("; ")}; ".b + (was ? instance_exec(&was) : inner(top)) }
      end
    end

    # --- 名前のないクラスの名前 ---

    # クラスを受け取っても、名前を見せず、しまい込まない組み込みのメソッド
    TAKERS = %i[is_a? kind_of? instance_of? == != equal? === < <= > >= include? raise assert_equal].freeze

    # クラスの値が、受け手・比べる相手のほかに使われるか
    def escapes?(n)
      return true if n.block && descendants(n.block).any? { |x| x.is_a?(Prism::SelfNode) && singleton_self?(x, n.block) }

      up = @parent[n]
      return escaping_use?(n) unless up.is_a?(Prism::LocalVariableWriteNode) && @parent[up].is_a?(Prism::StatementsNode)

      @nodes.any? { |x| x.respond_to?(:name) && x.name == up.name && x.class.name.include?("LocalVariable") && !x.equal?(up) && (x.is_a?(Prism::LocalVariableReadNode) ? escaping_use?(x) : true) }
    end

    # x が、クラス自身を指す self で、受け手でないか
    def singleton_self?(x, b)
      d = enclosing(x, Prism::DefNode)
      up = @parent[x]
      return false if up.is_a?(Prism::DefNode) || (up.is_a?(Prism::CallNode) && up.receiver.equal?(x))

      !inside?(d, b) || !d.receiver.nil? || enclosing(x, Prism::SingletonClassNode)
    end

    def escaping_use?(x)
      up = @parent[x]
      case up
      when Prism::CallNode then !up.receiver.equal?(x)
      when Prism::ArgumentsNode then !(@parent[up].is_a?(Prism::CallNode) && TAKERS.include?(@parent[up].name))
      when Prism::WhenNode, Prism::RescueNode then false
      when Prism::StatementsNode then !@parent[up].is_a?(Prism::ProgramNode)
      else true
      end
    end

    def class_value?(_) = false

    # クラスの値が定数に入りうるか
    def constants_named?(others)
      return false if @nodes.none? { |w| w.class.name.match?(CONSTANT_WRITES) && !(w.respond_to?(:value) && nameless?(w.value)) }

      others.any? { |n| escapes?(n) || enclosing_write?(n) } || others.any? { |n| !@parent[n].is_a?(Prism::CallNode) }
    end

    def enclosing_write?(n)
      n = @parent[n] until n.nil? || n.class.name.match?(CONSTANT_WRITES)
      !n.nil?
    end

    # 定数に入れる値が、別の場所で作ったクラスにならない形か
    def nameless?(v)
      return true if constant?(v) || class_new?(v) || v.is_a?(Prism::LambdaNode) || v.is_a?(Prism::RangeNode)
      return true if v.is_a?(Prism::ArrayNode) || v.is_a?(Prism::HashNode) || v.is_a?(Prism::InterpolatedStringNode)

      v.is_a?(Prism::CallNode) && ((v.name == :new && @nodes.grep(Prism::DefNode).none? { |d| d.name == :new }) || (v.receiver && constant?(v.receiver) && v.name != :[] && v.block.nil? && @nodes.grep(Prism::DefNode).none? { |d| d.name == v.name }) || (v.name == :freeze && v.receiver && nameless?(v.receiver)))
    end

    # `k.name` は、名前のないクラスなら nil
    def name_call(n, own)
      return super if n.name != :name || constant?(n.receiver)
      raise GiveUp if @renamed

      v = temp
      @edits[n] = -> { "((#{v} = #{inner(n)}).is_a?(String) && #{v}.start_with?(\"#{NAME}\") ? nil : #{v})" }
    end

    # クラスの値が、式展開や puts に届きうるときは、文字列にしてから名前を直す
    def hidden_names!
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |n| (%i[puts print write syswrite].include?(n.name) || (n.name == :to_s && !returns_text?(n))) }

      # `map(&:to_s)`・`method(:p)` など、名前で呼ぶもの
      raise GiveUp if @nodes.grep(Prism::SymbolNode).any? { |n| %w[to_s inspect name message puts print p pp join].include?(n.unescaped) && !(@parent[n].is_a?(Prism::ArgumentsNode) && names_method?(@parent[@parent[n]])) }

      @nodes.each do |n|
        next if @edits[n]
        next shown(n) if n.is_a?(Prism::CallNode) && n.name == :to_s && n.receiver && n.arguments.nil? && !n.safe_navigation? && !plain?(n.receiver)
        # `"%s" % x` と、それを前の書き換えが直したもの
        raise GiveUp if n.is_a?(Prism::CallNode) && (n.name == :"#{PREFIX}value_format" || (n.name == :% && n.receiver && !n.receiver.is_a?(Prism::IntegerNode) && !(n.arguments&.arguments || []).all? { |a| plain?(a) }))
        next if plain?(n)
        raise GiveUp if n.is_a?(Prism::CallNode) && (%i[format sprintf printf hash].include?(n.name) || (n.receiver && %i[to_s join full_message % <<].include?(n.name) && !plain?(n.receiver) && !(n.name == :<< && (!stream?(n.receiver) || n.arguments.arguments.all? { |a| plain?(a) }))))
        next unless texted?(n)
        raise GiveUp if n.is_a?(Prism::SplatNode) || n.is_a?(Prism::KeywordHashNode) || heredocs_in?(n)

        v = temp
        one = ->(x) { "(#{x}.is_a?(String) ? #{x} : #{x}.to_s#{back})" }
        # 配列の要素を1行ずつ書くのは puts だけ
        if (h = holder(n)).is_a?(Prism::ArgumentsNode) && @parent[h].name == :puts
          e = temp
          @edits[n] = -> { "((#{v} = (#{inner(n)})).is_a?(Array) ? #{v}.flatten.map { |#{e}| #{one.(e)} } : #{one.(v)})" }
        else
          @edits[n] = -> { "((#{v} = (#{inner(n)})); #{one.(v)})" }
        end
      end
    end

    # `$stdout.puts x` も、文字列にする
    def texted_call?(c) = c.is_a?(Prism::CallNode) && %i[puts print write syswrite].include?(c.name)

    # `Struct.new(:name)`・`attr_reader :name` の Symbol は、定義する名前
    def names_method?(c) = c.is_a?(Prism::CallNode) && (c.receiver.nil? ? %i[attr_reader attr_writer attr_accessor].include?(c.name) : c.receiver.is_a?(Prism::ConstantReadNode) && %i[Struct Data].include?(c.receiver.name))

    def stream?(n) = !n.is_a?(Prism::LocalVariableReadNode) && !n.is_a?(Prism::InstanceVariableReadNode)

    # 自作の to_s が、いつも文字列を返すか
    def returns_text?(d)
      last = d.body.is_a?(Prism::StatementsNode) && d.body.body.last
      (last.is_a?(Prism::StringNode) || last.is_a?(Prism::InterpolatedStringNode)) && descendants(d).none?(Prism::ReturnNode)
    end

    def back = ".gsub(\"#{NAME}\") { #{PREFIX}out_of_model(\"the name of an anonymous class\") }"
  end
end
