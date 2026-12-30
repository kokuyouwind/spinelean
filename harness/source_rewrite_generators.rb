# frozen_string_literal: true

module SourceRewrite
  # `Enumerator.new { |y| … }`（docs/decisions/2026-12-24-enumerator-new.md）。
  #
  # 意味論の Enumerator は、覚えた受け手のメソッド `each` にブロックを渡して回す。そこで、ブロックの本体を、値を `yield` する `each` に
  # 持つクラスを作り、そのオブジェクトの Enumerator にする（`to_enum(:each)` は、この形だけを harness/ast.rb が読む）。
  #
  #   e = Enumerator.new { |y| y << n; y.yield(2) }
  #   → class Enumerator__sr_1; def initialize(n); @n = n; end; def each; n = @n; yield(n); yield(2); end; end
  #     e = Enumerator__sr_1.new(n).to_enum(:each)
  #
  # - 外の変数は、作った後に変わらなければ値を、変わりうるなら読み書きする lambda を渡す
  # - self のいるクラスのメソッドの中なら、本体をそのクラスのメソッドにして、`each` からブロックつきで呼ぶ
  # - 意味論の `next` は、ブロックを初めから回し直して次の値を求める。CRuby は続きから回すので、`next` などを使うファイルでは、
  #   何度回しても同じ値を渡し、ほかに何も起こさないと文面から言い切れる本体（replayable?）だけを書き換える
  class GeneratorPass < Pass
    include Prelude

    CLASS = "Enumerator#{PREFIX}"
    # `y << v` の値になる Enumerator::Yielder。名前が見えるときは書き換えない（yielder_seen?）
    YIELDER = "Enumerator#{PREFIX}Yielder"

    # `next` は続きから回す。`zip` は引数の Enumerator を `next` で回す
    EXTERNAL = %i[next peek next_values peek_values zip].freeze
    # ブロックの値を使わない組み込みのメソッド
    IGNORES = %i[each times loop upto downto step each_with_index each_char each_byte each_slice each_cons each_pair each_key each_value reverse_each
                 each_with_object each_index each_line].freeze
    # ブロックがない self のメソッドで、どこから呼んでも同じもの
    KERNEL = %i[loop puts p print printf format sprintf raise rand sleep catch throw Integer Float String Array Rational Complex proc lambda].freeze
    # ブロックを Proc にする呼び出し（中の yield は、外の each のブロックを呼べない）
    PROCS = %i[proc lambda define_method].freeze
    # 本体を別のメソッドに移すと意味が変わるもの
    BOUND = %i[binding block_given? __method__ local_variables eval instance_eval instance_exec class_eval caller caller_locations].freeze
    REFLECT = /\b(?:method_added|method_missing|instance_methods|public_methods|methods|respond_to_missing\?|ObjectSpace|set_trace_func|TracePoint|feed)(?!\w)/n
    # 何度呼んでも同じ値になり、受け手も引数も変えない組み込みのメソッド
    PURE = %i[+ - * / % ** == != < <= > >= <=> ! -@ +@ & | ^ ~ >> [] to_s to_i to_f to_a to_sym size length count even? odd? zero? positive? negative?
              nil? empty? include? first last abs succ pred divmod fdiv floor ceil round min max sum reverse sort uniq keys values key? chars bytes
              upcase downcase capitalize gcd lcm digits times each upto downto step loop each_with_index each_char map select reject reduce inject
              each_slice each_cons each_pair reverse_each all? any? none? find index is_a? integer? between? clamp join split strip].freeze

    Capture = Struct.new(:name, :writes, :by_value)

    private

    def plan
      news = @nodes.grep(Prism::CallNode).select { |n| generator?(n) }.filter_map { |n| generator(n) }
      return if news.empty? || code.match?(REFLECT) || @src.include?("BasicObject") || reopened? || passes_to_each?
      return if @nodes.grep(Prism::DefNode).any? { |n| %i[to_enum yield].include?(n.name) }

      # 中の Enumerator.new から書き換える（外は、次の回に）
      news = news.reject { |g| descendants(g.block).any? { |x| x.is_a?(Prism::CallNode) && generator?(x) } }
      @external = @nodes.of(Prism::CallNode, Prism::SymbolNode).any? { |n| names?(n, EXTERNAL) }
      @pushes = news.flat_map { |g| g.pushes.flat_map { |n| n.is_a?(Prism::CallNode) && n.name == :<< ? chain(n) : [n] } }.to_h { [_1, true] }.compare_by_identity
      defs = news.filter_map { |g| rewrite_one(g) }
      return if defs.empty?

      yielder = @yielder && !@src.include?("class #{YIELDER};") ? "class #{YIELDER}; attr_writer :#{PREFIX}w; def inspect = #{PREFIX}out_of_model(\"an Enumerator::Yielder shown as a String\"); def to_s = inspect; end; " : ""
      prepend_definitions { yielder + defs.join }
    end

    # `$~` は、書いたブロックを作ったメソッドの変数。本体をクラスのメソッドに移すと、外から見えなくなる
    def matches?(n)
      code.match?(/\$[~&`'+1-9]|\$LAST_MATCH_INFO|\blast_match\b/n) && descendants(n.block).any? do |x|
        (x.is_a?(Prism::CallNode) && MATCHING.include?(x.name)) || x.is_a?(Prism::CaseNode) || x.class.name.match?(/Regular|Match|Reference/) ||
          (x.is_a?(Prism::GlobalVariableReadNode) && %i[$~ $LAST_MATCH_INFO].include?(x.name))
      end
    end

    MATCHING = %i[[] []= slice slice! partition rpartition byteindex byterindex index rindex start_with? === =~ match split sub gsub sub! gsub! scan grep grep_v last_match].freeze

    def generator?(n)
      return false unless n.is_a?(Prism::CallNode) && n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Enumerator && n.block.is_a?(Prism::BlockNode)

      ps = n.block.parameters&.parameters
      n.arguments.nil? && ps && !matches?(n) && n.block.parameters.locals.empty? && ps.requireds.size == 1 && ps.requireds[0].is_a?(Prism::RequiredParameterNode) && ps.compact_child_nodes.size == 1 &&
        (n.block.body.nil? || n.block.body.is_a?(Prism::StatementsNode)) && !heredocs_in?(n)
    end

    # Enumerator か、すべてのオブジェクトのメソッドを、このファイルが変えている
    def reopened?
      @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && %i[Enumerator Object Kernel Enumerable].include?(n.name) } || code.match?(/\bEnumerator\.(?!new\b|produce\b|product\b)/n)
    end

    # 呼び出しか、`&:to_a` などの Symbol として、names のメソッドの名前を書いたノードか
    def names?(n, names)
      (n.is_a?(Prism::CallNode) && names.include?(n.name)) || (n.is_a?(Prism::SymbolNode) && names.include?(n.unescaped.to_sym))
    end

    # `e.each(1)` があるファイルか。Enumerator なら、覚えた引数の後ろに 1 を足して回す
    def passes_to_each?
      @nodes.grep(Prism::CallNode).any? do |n|
        next false unless n.is_a?(Prism::CallNode) && n.receiver && n.arguments && !@src.byteslice(n.receiver.location.start_offset, 6).start_with?("@#{PREFIX}")

        n.name == :each || (%i[send __send__ public_send].include?(n.name) && arguments(n).size > 1 && names?(arguments(n)[0], [:each]))
      end
    end

    # gen を書き換え、足すクラスの文面を返す。書き換えられなければ nil
    def rewrite_one(gen)
      return if @external && !replayable?(gen)

      caps = captures(gen.block)
      owner, function = self_owner(gen.node)
      form = arity(gen)
      pair = form == :pair
      code = body_text(gen, caps, form)
      names = caps.flat_map { |c| c.by_value ? [c.name.to_s] : ["#{PREFIX}get_#{c.name}", *("#{PREFIX}set_#{c.name}" if c.writes)] }
      args = caps.flat_map { |c| c.by_value ? [c.name.to_s] : ["-> { #{c.name} }", *("->(#{PREFIX}v) { #{c.name} = #{PREFIX}v }" if c.writes)] }
      n = @counter.n += 1
      if owner
        add_method(owner, "def #{"self." if function}#{PREFIX}gen_#{n}(#{names.join(", ")}); #{code}; end; ")
        list = pair ? "#{PREFIX}a, #{PREFIX}b" : "#{PREFIX}a"
        each = "#{function ? owner.name : "@#{PREFIX}self"}.#{PREFIX}gen_#{n}(#{names.map { "@#{_1}" }.join(", ")}) { |#{list}| yield(#{list}) }"
        names, args = ["#{PREFIX}self", *names], ["self", *args] unless function
      else
        each = names.map { |x| "#{x} = @#{x}; " }.join.b + code
      end
      cls = "#{CLASS}#{n}"
      # 意味論は、覚えたメソッドの名前で、ブロックに渡る値の数を決める
      name = pair ? "each_with_index" : "each"
      @edits[gen.node] = -> { "#{cls}.new#{"(#{args.join(", ")})" unless args.empty?}.#{to_enum(name)}" }
      init = names.empty? ? "" : "def initialize(#{names.join(", ")}); #{names.map { |x| "@#{x} = #{x}" }.join("; ")}; end; "
      "class #{cls}; #{init}def #{name}; ".b + each + "; end; end; ".b
    rescue GiveUp
      descendants(gen.block).each { @edits.delete(_1) }
      nil
    end

    # クラス c の本体の、最初の文の前にメソッドを足す
    def add_method(c, text)
      at = c.body.body[0]
      was = @edits[at]
      @edits[at] = -> { text.b + (was ? instance_exec(&was) : inner(at)) }
    end

    # --- 外の変数 ---

    SCOPES = [Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::ProgramNode].freeze

    def variable?(n) = n.respond_to?(:depth) && n.respond_to?(:name) && n.class.name.include?("LocalVariable")

    def scope_of(n)
      s = n
      (n.depth + 1).times { s = enclosing(s, *SCOPES) }
      s
    end

    def captures(block)
      inside = descendants(block)
      used = inside.select { |n| variable?(n) && outside?(scope_of(n), block) }
      used.group_by(&:name).map do |name, ns|
        # 同じ名前の変数が、本体の中にもある
        raise GiveUp if inside.any? { |s| s.respond_to?(:locals) && s.locals.include?(name) } || ns.map { |x| scope_of(x) }.uniq(&:__id__).size > 1

        writes = ns.any? { |x| !x.is_a?(Prism::LocalVariableReadNode) }
        Capture.new(name, writes, !writes && settled?(name, scope_of(ns[0]), block))
      end
    end

    def outside?(scope, block)
      s = block
      s = enclosing(s, *SCOPES) until s.nil? || s.equal?(scope) || s.is_a?(Prism::ProgramNode)
      !scope.equal?(block) && s.equal?(scope)
    end

    # 変数が、Enumerator を作る前に1度だけ代入されるか（作った後に変わらない）
    def settled?(name, scope, block)
      writes = @nodes.select { |n| variable?(n) && !n.is_a?(Prism::LocalVariableReadNode) && n.name == name && scope_of(n).equal?(scope) }
      return writes.empty? if parameter?(scope, name)
      return false unless writes.size == 1 && writes[0].is_a?(Prism::LocalVariableWriteNode) && writes[0].location.end_offset <= block.location.start_offset

      up = @parent[writes[0]]
      up = @parent[up] while up && !up.equal?(scope) && [Prism::StatementsNode, Prism::ParenthesesNode, Prism::BeginNode].any? { up.is_a?(_1) }
      up.equal?(scope) && !code.match?(/\b(?:retry|redo)\b/n)
    end

    def parameter?(scope, name)
      ps = scope.respond_to?(:parameters) ? scope.parameters : nil
      !ps.nil? && descendants(ps).any? { |x| x.respond_to?(:name) && x.name == name && x.class.name.include?("Parameter") }
    end

    # --- self ---

    # 本体が self を使うなら、それを持つクラスのノードと、クラスの関数かどうか。使わなければ nil
    def self_owner(n)
      ds = descendants(n.block)
      d = enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode)
      c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)
      raise GiveUp if ds.any? { |x| BOUND.include?(x.is_a?(Prism::CallNode) ? x.name : nil) || x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) || x.is_a?(Prism::YieldNode) || x.is_a?(Prism::DefNode) || x.class.name.include?("ClassVariable") }
      # クラスの中の定数は、外に出した本体からは見えない
      raise GiveUp if c && ds.any? { |x| x.is_a?(Prism::ConstantReadNode) && inner_constants(c).include?(x.name) }
      return nil unless ds.any? { |x| self_use?(x) }

      owner = d.is_a?(Prism::DefNode) ? owner_class(d) : nil
      raise GiveUp if owner.nil? || CORE_NAMES.include?(owner.name)
      return [owner, false] unless singleton_def?(d)
      # クラスの関数の self は、継承されていなければこのクラス
      raise GiveUp if !d.receiver.is_a?(Prism::SelfNode) || inherited?(owner.name) || !owner.constant_path.is_a?(Prism::ConstantReadNode)

      [owner, true]
    end

    def inner_constants(c)
      out = []
      while c
        out += descendants(c).filter_map { |x| x.name if !x.equal?(c) && (x.is_a?(Prism::ConstantWriteNode) || x.is_a?(Prism::ClassNode) || x.is_a?(Prism::ModuleNode)) }
        c = enclosing(c, Prism::ClassNode, Prism::ModuleNode)
      end
      out
    end

    def self_use?(x)
      return true if x.is_a?(Prism::SelfNode) || x.class.name.include?("InstanceVariable")
      return false unless x.is_a?(Prism::CallNode) && x.receiver.nil?
      return false if x.name.start_with?(PREFIX)

      top = @nodes.grep(Prism::DefNode).any? { |d| d.name == x.name && @parent[@parent[d]].is_a?(Prism::ProgramNode) }
      member = @nodes.of(Prism::DefNode, Prism::SymbolNode).any? { |d| (d.is_a?(Prism::DefNode) && d.name == x.name && !@parent[@parent[d]].is_a?(Prism::ProgramNode)) || (d.is_a?(Prism::SymbolNode) && d.unescaped == x.name.to_s) }
      member || !(top || KERNEL.include?(x.name))
    end

    # --- 本体 ---

    # 本体の文面（1行）。書き換えられなければ GiveUp
    def body_text(gen, caps, form)
      block = gen.block
      by_ref = caps.reject(&:by_value).to_h { [_1.name, _1] }
      descendants(block).each do |n|
        next unless variable?(n) && by_ref.key?(n.name) && outside?(scope_of(n), block)

        get = "#{PREFIX}get_#{n.name}.call"
        set = ->(v) { "#{PREFIX}set_#{n.name}.call(#{v})" }
        @edits[n] =
          case n
          when Prism::LocalVariableReadNode then -> { get }
          when Prism::LocalVariableWriteNode then -> { set.(text(n.value)) }
          when Prism::LocalVariableOperatorWriteNode then -> { set.("#{get} #{n.binary_operator} (#{text(n.value)})") }
          when Prism::LocalVariableOrWriteNode then -> { "(#{get} || #{set.(text(n.value))})" }
          when Prism::LocalVariableAndWriteNode then -> { "(#{get} && #{set.(text(n.value))})" }
          else raise GiveUp
          end
      end
      raise GiveUp if descendants(block).any? { |n| n.is_a?(Prism::ReturnNode) || n.is_a?(Prism::RedoNode) }
      return "nil" if block.body.nil?

      # 意味論の Enumerator は、`to_a` などでは、`y.yield` に CRuby と違う値を返す
      raise GiveUp if gen.pushes.any? { |n| n.is_a?(Prism::CallNode) && n.name == :yield && !returned?(n, block) } && !walked?(gen.node) && collects?

      jumps(block.body)
      gen.pushes.each { |n| @edits[n] = -> { push_text(gen, n, form) } }
      return one_line(inner(block.body)) if gen.pushes.none? { yields_self?(gen, _1) }

      raise GiveUp if yielder_seen? || gen.pushes.any? { |n| yields_self?(gen, n) && !returned?(n, block) }

      @yielder = true
      "#{PREFIX}y = #{YIELDER}.new; ".b + one_line(inner(block.body))
    end

    # --- next で回し直してよいか ---

    # 本体が、何度回しても同じ値を渡し、ほかに何も起こさないか
    def replayable?(gen)
      return false if descendants(gen.block).any? { |n| effect?(n) && !fills_local?(n, gen.block) }

      caps = captures(gen.block)
      caps.all?(&:by_value) && no_outer_mutation?(caps.map(&:name))
    rescue GiveUp
      false
    end

    ALLOWED = [Prism::StatementsNode, Prism::ParenthesesNode, Prism::ArgumentsNode, Prism::BlockNode, Prism::BlockParametersNode, Prism::ParametersNode, Prism::RequiredParameterNode,
               Prism::LocalVariableReadNode, Prism::LocalVariableWriteNode, Prism::LocalVariableOperatorWriteNode, Prism::LocalVariableOrWriteNode, Prism::LocalVariableAndWriteNode,
               Prism::LocalVariableTargetNode, Prism::MultiWriteNode, Prism::MultiTargetNode, Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::SymbolNode, Prism::NilNode,
               Prism::TrueNode, Prism::FalseNode, Prism::InterpolatedStringNode, Prism::EmbeddedStatementsNode, Prism::ArrayNode, Prism::HashNode, Prism::AssocNode, Prism::RangeNode,
               Prism::IfNode, Prism::UnlessNode, Prism::ElseNode, Prism::WhileNode, Prism::UntilNode, Prism::AndNode, Prism::OrNode, Prism::NextNode, Prism::BreakNode, Prism::CaseNode, Prism::WhenNode].freeze

    def effect?(n)
      return false if @pushes[n] || ALLOWED.any? { n.is_a?(_1) }
      return true unless n.is_a?(Prism::CallNode)

      !PURE.include?(n.name) || (n.receiver.nil? && n.name != :loop) || !n.block.nil? && !n.block.is_a?(Prism::BlockNode) || defined_here?(n.name)
    end

    # 本体の中だけの変数が持つ、値として渡さない配列に足す呼び出しか。回し直すたびに新しい配列になる
    def fills_local?(n, block)
      return false unless n.is_a?(Prism::CallNode) && %i[<< push].include?(n.name) && n.block.nil? && n.receiver.is_a?(Prism::LocalVariableReadNode) && !outside?(scope_of(n.receiver), block)

      last = block.body.body.last
      private_value?(n.receiver.name, except: last)
    end

    def defined_here?(name) = @nodes.grep(Prism::DefNode).any? { |d| d.name == name }

    MUTATORS = %i[<< push append []= concat clear pop shift unshift prepend insert delete delete_at delete_if keep_if store update replace fill setbyte force_encoding
                  add subtract compare_by_identity default= rehash slice_eval instance_variable_set send public_send __send__].freeze

    # 値を変える呼び出しの受け手が、Enumerator に届かないと言い切れる変数だけか
    def no_outer_mutation?(caps)
      @nodes.all? do |n|
        next false if n.class.name.match?(/Index(?:Operator|Or|And)Write|Index?TargetNode|Call(?:Operator|Or|And)Write|CallTarget/)
        next true unless n.is_a?(Prism::CallNode) && (MUTATORS.include?(n.name) || n.name.match?(/[a-z0-9_][!=]\z/))

        r = n.receiver
        r = r.receiver while r.is_a?(Prism::CallNode) && r.name == :<<
        next true if r.is_a?(Prism::IntegerNode) || @pushes[n] || n.name == :<< && yielder?(r)

        r.is_a?(Prism::LocalVariableReadNode) && !caps.include?(r.name) && private_value?(r.name)
      end
    end

    # `Enumerator.new { |y| … }` の y か。`y << v` は、v も y も変えない
    def yielder?(r)
      return false unless r.is_a?(Prism::LocalVariableReadNode) && (block = scope_of(r)).is_a?(Prism::BlockNode)

      call = @parent[block]
      call.is_a?(Prism::CallNode) && call.name == :new && call.receiver&.slice == "Enumerator" && block.parameters.is_a?(Prism::BlockParametersNode) && block.parameters.parameters&.requireds&.first.then { |p| p.is_a?(Prism::RequiredParameterNode) && p.name == r.name } &&
        @nodes.none? { |w| w.class.name.match?(/LocalVariable\w*(?:Write|Target)Node/) && w.name == r.name && scope_of(w).equal?(block) }
    end

    # その名前の変数の値が、ほかの変数やオブジェクトに入らないか（受け手にするか、表示するか、メソッドの終わりに返すだけ）
    def private_value?(name, except: nil)
      @nodes.all? do |n|
        next true if n.equal?(except)
        next true unless n.respond_to?(:name) && n.name == name && !n.is_a?(Prism::CallNode)
        next descendants(n.value).none? { |x| x.is_a?(Prism::LocalVariableReadNode) } && (n.value.is_a?(Prism::ArrayNode) || n.value.is_a?(Prism::HashNode) || n.value.is_a?(Prism::StringNode) || n.value.is_a?(Prism::CallNode) && n.value.name == :+@) if n.is_a?(Prism::LocalVariableWriteNode)
        next false unless n.is_a?(Prism::LocalVariableReadNode)
        next true if shown_only?(n)

        up = @parent[n]
        (up.is_a?(Prism::CallNode) && up.receiver.equal?(n)) || (up.is_a?(Prism::ArgumentsNode) && @parent[up].is_a?(Prism::CallNode) && %i[p puts print].include?(@parent[up].name)) || up.is_a?(Prism::EmbeddedStatementsNode) || returned_last?(n)
      end
    end

    # ShownFormPass が `t = (x)` と書いた x か。t は `puts(t, u)` が読むだけ
    def shown_only?(n)
      up = @parent[n]
      up = @parent[up] while up.is_a?(Prism::ParenthesesNode) || (up.is_a?(Prism::StatementsNode) && up.body.size == 1)
      up.is_a?(Prism::LocalVariableWriteNode) && up.name.start_with?(ShownFormPass::SHOWN)
    end

    # 読み n が、メソッドの最後の文か。返した後は、その変数からは変えられない（Proc が覚えていなければ）
    def returned_last?(n)
      up = @parent[n]
      return false unless up.is_a?(Prism::StatementsNode) && up.body.last.equal?(n) && (d = @parent[up]).is_a?(Prism::DefNode)

      descendants(d).none? { |x| (x.is_a?(Prism::LambdaNode) || (x.is_a?(Prism::CallNode) && PROCS.include?(x.name))) && descendants(x).any? { |r| r.is_a?(Prism::LocalVariableReadNode) && r.name == n.name } }
    end

    # --- y の使い方 ---

    # 1つの `Enumerator.new`。pushes は、`y << a << b`（いちばん外側の呼び出し）・`y.yield(…)`・`each(&y)` の `&y` のノード
    Generator = Struct.new(:node, :block, :pushes) do
      def push?(n) = pushes.any? { _1.equal?(n) }
    end

    # y を、値を渡すことだけに使っている `Enumerator.new`。そうでなければ nil
    def generator(n)
      y = n.block.parameters.parameters.requireds[0].name
      refs = descendants(n.block).select { |x| variable?(x) && x.name == y && scope_of(x).equal?(n.block) }
      Generator.new(n, n.block, refs.map { |r| push_of(r, n.block) })
    rescue GiveUp
      nil
    end

    def push_of(r, block)
      up = @parent[r]
      raise GiveUp unless r.is_a?(Prism::LocalVariableReadNode)

      if up.is_a?(Prism::BlockArgumentNode)
        call = @parent[up]
        # each は値を1つずつ渡す
        raise GiveUp unless call.is_a?(Prism::CallNode) && call.name == :each && call.arguments.nil?
      else
        raise GiveUp unless up.is_a?(Prism::CallNode) && up.receiver.equal?(r) && !up.safe_navigation? && up.block.nil? && plain_arguments?(up)

        case up.name
        when :yield then nil
        when :<< then up = outer_push(up)
        else raise GiveUp
        end
      end
      in_block?(up, block) ? up : raise(GiveUp)
    end

    def arguments(n) = n.arguments&.arguments || []

    def plain_arguments?(n) = arguments(n).none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

    # `y << a << b`・`(y << a) << b` のいちばん外側
    def outer_push(n)
      loop do
        up = @parent[n]
        up = @parent[@parent[up]] if up.is_a?(Prism::StatementsNode) && up.body.size == 1 && @parent[up].is_a?(Prism::ParenthesesNode)
        return n unless up.is_a?(Prism::CallNode) && up.name == :<< && descendants(up.receiver).any? { _1.equal?(n) } && up.block.nil? && plain_arguments?(up)

        n = up
      end
    end

    # `y << a << b` の呼び出しを、左から
    def chain(n)
      n = n.body.body[0] if n.is_a?(Prism::ParenthesesNode)
      n.is_a?(Prism::CallNode) ? [*chain(n.receiver), n] : []
    end

    # n と block の間に、Proc になるブロックがないか（Proc の中からは、each に渡されたブロックを yield で呼べない）
    def in_block?(n, block)
      b = enclosing(n, *SCOPES)
      until b.equal?(block)
        call = @parent[b]
        return false unless b.is_a?(Prism::BlockNode) && call.is_a?(Prism::CallNode) && call.name != :new && !PROCS.include?(call.name)
        return false if @nodes.grep(Prism::DefNode).any? { |d| d.name == call.name && d.parameters&.block }

        b = enclosing(b, *SCOPES)
      end
      true
    end

    # 渡す値の数: 1つずつなら :one、いつも2つなら :pair。ほかは、配列1つにまとめて渡しても同じなら :packed
    def arity(gen)
      ns = gen.pushes.grep(Prism::CallNode).map { |n| n.name == :<< ? 1 : arguments(n).size }.uniq
      ns << 1 if gen.pushes.any?(Prism::BlockArgumentNode) || ns.empty?
      return :pair if ns == [2]
      return :one if ns == [1]

      packs_same? ? :packed : raise(GiveUp)
    end

    # 値がいくつあっても、そのままブロックに渡す Enumerator のメソッド。ほかは、2つ以上なら配列1つに、なければ nil にまとめて渡す
    # （harness/generator_check.rb が CRuby で確かめる）
    RAW = %i[all? any? collect collect_concat count each filter_map find_index flat_map map none? one? take_while to_h uniq].freeze
    # 値を1つずつ持つものを返すメソッド
    SINGLES = %i[to_a entries each_slice each_cons first take sort sort_by select filter reject map flat_map keys values chars].freeze

    # 値をいくつ渡したかが、ブロックのほかからも見える
    UNPACKED = /\b(?:lazy|next_values|peek_values|to_enum|enum_for|method)\b/n

    def unpacked? = code.match?(self.class::UNPACKED)

    # RAW のメソッドのブロックが、まとめた配列を受けても同じに動くか（引数が2つ以上なら、Ruby が要素に分ける）
    def packs_same?
      return false if unpacked?

      @nodes.all? do |n|
        next true unless n.is_a?(Prism::CallNode) && RAW.include?(n.name) && n.block && !single_values?(n.receiver)
        next false unless n.block.is_a?(Prism::BlockNode)

        ps = n.block.parameters
        ps.nil? || (ps.is_a?(Prism::BlockParametersNode) && ps.parameters && ps.parameters.requireds.size >= 2 && ps.parameters.compact_child_nodes.size == ps.parameters.requireds.size)
      end
    end

    def single_values?(r)
      case r
      when Prism::ArrayNode, Prism::StringNode, Prism::IntegerNode, Prism::RangeNode then true
      when Prism::ParenthesesNode then r.body.is_a?(Prism::StatementsNode) && r.body.body.size == 1 && single_values?(r.body.body[0])
      when Prism::CallNode then SINGLES.include?(r.name) && (r.block || !%i[map flat_map select filter reject sort_by].include?(r.name)) || (r.name == :each && r.block.nil? && single_values?(r.receiver))
      else false
      end
    end

    # 値が y（Enumerator::Yielder）になる `y << v`
    def yields_self?(gen, n) = n.is_a?(Prism::CallNode) && n.name == :<< && !discarded?(n, gen.block)

    # Enumerator の本体の値を返す、ブロックつきの呼び出し
    RETURNS = %i[each with_index each_with_index].freeze

    # Enumerator の本体の値になった Yielder の、クラスを見るところがありうるか。表示するところは、意味論の対象外で止まる
    def yielder_seen?
      used = @nodes.grep(Prism::CallNode).any? { |n| (n.name == :result || (RETURNS.include?(n.name) && n.block && !dropped?(n))) }
      return false unless used || @nodes.of(Prism::YieldNode).any? { |n| passed_on?(n) }
      return true if code.match?(/\b(?:is_a\?|kind_of\?|instance_of\?|===|when|message|full_message)(?!\w)|\bcase\b.*\bin\b/n)

      @nodes.grep(Prism::CallNode).any? { |n| n.name == :class && !n.receiver.nil? && !classed?(n.receiver) }
    end

    # `yield` の値を、引数にするか、変数に入れるか
    def passed_on?(n)
      while (n = @parent[n]) && !LATER.include?(n.class)
        return true if n.is_a?(Prism::ArgumentsNode) || n.class.name.match?(/Write/)
      end
      false
    end

    LATER = [Prism::DefNode, Prism::BlockNode, Prism::LambdaNode].freeze

    # 値を捨てるか、表示するだけか
    def dropped?(n)
      up = @parent[n]
      up = @parent[up] while up.is_a?(Prism::ParenthesesNode) || (up.is_a?(Prism::StatementsNode) && @parent[up].is_a?(Prism::ParenthesesNode) && up.body.size == 1)
      return %i[p puts print].include?(@parent[up].name) && @parent[up].receiver.nil? if up.is_a?(Prism::ArgumentsNode) && @parent[up].is_a?(Prism::CallNode)

      up.is_a?(Prism::StatementsNode) && (@parent[up].is_a?(Prism::ProgramNode) || discarded?(n, nil))
    end

    # 値が Yielder でないと言い切れる式か
    def classed?(v)
      case v
      when Prism::LocalVariableReadNode
        writes = @nodes.select { |n| n.respond_to?(:name) && n.name == v.name && !n.is_a?(Prism::LocalVariableReadNode) && !n.is_a?(Prism::CallNode) }
        !writes.empty? && writes.all? { |w| (w.is_a?(Prism::LocalVariableWriteNode) && classed?(w.value)) || @parent[w].is_a?(Prism::RescueNode) }
      when Prism::CallNode then generator?(v) || (v.block.nil? && v.name != :result && !v.receiver.nil? && classed?(v.receiver))
      when Prism::SelfNode then true
      when Prism::GlobalVariableReadNode then v.name == :$!
      else constant?(v)
      end
    end

    def push_text(gen, n, form)
      return "{ |#{PREFIX}x| yield(#{PREFIX}x) }" if n.is_a?(Prism::BlockArgumentNode)
      if n.name == :yield
        vs = arguments(n).map { |a| text(a) }
        return "yield(#{vs.empty? ? "nil" : "[#{vs.join(", ")}]"})" if form == :packed && vs.size != 1

        return "yield(#{vs.join(", ")})"
      end

      all = chain(n).map { |c| "yield(#{text(c.arguments.arguments[0])})" }
      all << "#{PREFIX}y" if yields_self?(gen, n)
      all.size == 1 ? all[0] : "(#{all.join("; ")})"
    end

    # 文 n の値が、本体の値になるだけか。このファイルのメソッドに渡したブロックの値なら、メソッドが yield の値をそのまま返すだけか
    def returned?(n, block)
      return true if discarded?(n, block)

      up = @parent[n]
      return !(up.respond_to?(:predicate) && up.predicate.equal?(n)) && returned?(up, block) if VALUE_HOLDERS.any? { up.is_a?(_1) }
      return false unless up.is_a?(Prism::StatementsNode)

      holder = @parent[up]
      return true if holder.equal?(block)
      return returned?(holder, block) if VALUE_HOLDERS.any? { holder.is_a?(_1) }

      holder.is_a?(Prism::BlockNode) && (ds = @nodes.grep(Prism::DefNode).select { |d| d.name == @parent[holder].name }).any? &&
        ds.all? { |d| descendants(d).grep(Prism::YieldNode).all? { |x| @parent[x].is_a?(Prism::StatementsNode) } } && returned?(@parent[holder], block)
    end

    # ブロックの値を、そのままメソッドに返すもの
    ANSWERS = %i[each with_index each_with_index with_object each_with_object].freeze

    ENUMERATOR = Enumerator.instance_methods.to_h { [_1, true] }.freeze

    # Enumerator を回して、ブロックの値に自分の都合の値を返すメソッドを、配列のリテラルのほかに使うファイルか
    COLLECTORS = (Enumerable.instance_methods - ANSWERS + EXTERNAL).to_h { [_1, true] }.freeze

    def collects?
      @nodes.any? do |n|
        next true if n.is_a?(Prism::SplatNode) || n.is_a?(Prism::MultiWriteNode)
        next true if n.is_a?(Prism::CallNode) && ((n.name == :Array && n.receiver.nil?) || (n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Set))

        names?(n, COLLECTORS) && !(n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::ArrayNode) && n.arguments.nil?)
      end
    end

    # Enumerator になる式 n が、ブロックの値をそのままメソッドに返す呼び出しだけに使われるか（1度変数に入れてもよい）
    def walked?(n)
      up = @parent[n]
      return (ANSWERS.include?(up.name) && up.block.is_a?(Prism::BlockNode)) || up.name == :class || !ENUMERATOR[up.name] if up.is_a?(Prism::CallNode) && up.receiver.equal?(n)
      return false unless up.is_a?(Prism::LocalVariableWriteNode) && discarded_write?(up)

      @nodes.all? { |x| !variable?(x) || x.name != up.name || !scope_of(x).equal?(scope_of(up)) || (x.is_a?(Prism::LocalVariableReadNode) ? @parent[x].is_a?(Prism::CallNode) && walked?(x) : x.is_a?(Prism::LocalVariableWriteNode)) }
    end

    def discarded_write?(w) = @parent[w].is_a?(Prism::StatementsNode) && (@parent[@parent[w]].is_a?(Prism::ProgramNode) || !@parent[w].body.last.equal?(w))

    # 中の文の値が、そのまま自分の値になるもの
    VALUE_HOLDERS = [Prism::IfNode, Prism::UnlessNode, Prism::ElseNode, Prism::ParenthesesNode, Prism::WhenNode, Prism::CaseNode, Prism::BeginNode, Prism::RescueNode, Prism::EnsureNode].freeze

    # ブロック block の中の文 n の値を、だれも使わないか
    def discarded?(n, block)
      up = @parent[n]
      case up
      when Prism::StatementsNode
        return true unless up.body.last.equal?(n)

        holder = @parent[up]
        case holder
        when Prism::BlockNode then !holder.equal?(block) && @parent[holder].is_a?(Prism::CallNode) && IGNORES.include?(@parent[holder].name) && !defined_here?(@parent[holder].name)
        when Prism::WhileNode, Prism::UntilNode, Prism::ForNode then true
        when *VALUE_HOLDERS then discarded?(holder, block)
        else false
        end
      when *VALUE_HOLDERS then !(up.respond_to?(:predicate) && up.predicate.equal?(n)) && discarded?(up, block)
      else false
      end
    end

    # ブロックそのものを終える next は return にする。ブロックの break（LocalJumpError）と、外のメソッドの return は書き換えない
    def jumps(n, in_loop: false)
      case n
      when nil, Prism::BlockNode, Prism::LambdaNode then return
      when Prism::NextNode then @edits[n] = -> { "return#{" #{text(n.arguments)}" if n.arguments}" } unless in_loop
      when Prism::BreakNode then raise GiveUp unless in_loop
      end
      in_loop ||= [Prism::WhileNode, Prism::UntilNode, Prism::ForNode].any? { n.is_a?(_1) }
      n.compact_child_nodes.each { |c| jumps(c, in_loop:) }
    end
  end
end
