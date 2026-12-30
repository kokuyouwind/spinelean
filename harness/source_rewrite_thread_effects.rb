# frozen_string_literal: true

require_relative "source_rewrite_dispatch"

module SourceRewrite
  # ThreadPass（source_rewrite_threads.rb）が使う、「独立なスレッド」の検査（docs/decisions/2026-12-24-thread.md）。
  #
  # 独立なスレッドの本体と、そこから呼ばれうるメソッド・proc の全部について、次を文面から確かめる。知らないものが1つでもあれば GiveUp。
  #
  # - 書くのは、自分のローカル変数と、自分で作ったオブジェクト（fresh?）だけ
  # - 出力・入力・乱数・時刻・ほかのスレッド・Queue には触らない
  # - 外に書いてよいのは、同じ Mutex の `synchronize { … }` の中の `x += e` だけ（@sums に集める）
  #
  # 読むもの（外の変数・インスタンス変数・グローバル変数・定数・ヒープ）は @reads に集める。スレッドが動いている間に、それをほかの所が
  # 書き換えないことは、動かしながら確かめる（ThreadPass が、書き換えうる式の全部に印を付ける）。
  module ThreadEffects
    SCOPES = [Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::ProgramNode].freeze
    LOCAL_WRITES = [Prism::LocalVariableWriteNode, Prism::LocalVariableOperatorWriteNode, Prism::LocalVariableOrWriteNode, Prism::LocalVariableAndWriteNode, Prism::LocalVariableTargetNode].freeze
    # 受け手も引数も書き換えず、何も出力しない組み込みのメソッド。同じ名前のものが、どの組み込みのクラスにあっても書き換えないものだけを入れる
    # （`delete` は String のものは書き換えないが、Array のものは書き換えるので入れない）。ブロックの中は別に調べる
    PURE = %i[
      ! != !~ % & * ** + +@ - -@ / < <= <=> == === =~ > >= [] ^ | ~ >>
      abs abs2 all? allbits? any? anybits? arity ascii_only? assoc at atan2 b begin between? bit_length block_given? bsearch bsearch_index bytes byteindex
      byteslice bytesize capitalize casecmp casecmp? catch ceil ceildiv center chars chomp chop chr chunk chunk_while class codepoints coerce collect
      collect_concat combination compact conj cos count cover? cycle deconstruct deconstruct_keys denominator detect difference dig digits disjoint? div
      divmod downcase downto drop drop_while dump dup each each_byte each_char each_codepoint each_cons each_entry each_grapheme_cluster each_index
      each_key each_line each_pair each_slice each_value each_with_index each_with_object empty? encode encoding end end_with? entries eql? equal? even?
      except exception exclude_end? exp fdiv fetch fetch_values filter filter_map find find_all find_index finite? first flat_map flatten floor format
      frozen? full_message gcd gcdlcm getbyte grapheme_clusters grep grep_v group_by gsub has_key? has_value? hex hypot imag imaginary include? index
      infinite? inject inspect instance_of? integer? intern intersect? intersection invert is_a? itself join key key? keys kind_of? lambda? last
      lazy lcm length lines ljust load log log10 log2 loop lstrip magnitude map match match? max max_by member? members merge? message min min_by minmax
      minmax_by modulo named_captures nan? negative? next_float next_power_of_two new nil? nobits? none? nonzero? numerator oct odd? one? ord partition
      permutation polar pow pred prev_float proc lambda product quo raise rassoc rationalize real real? reduce reject remainder repeated_combination
      respond_to? reverse reverse_each rindex rjust rotate round rpartition rstrip scan scrub select size slice slice_after slice_before slice_when sin
      sort sort_by split sprintf sqrt squeeze start_with? step strip sub subset? succ sum superset? swapcase take take_while tally tan tap then times
      to_a to_ary to_c to_f to_h to_i to_int to_proc to_r to_s to_set to_str to_sym tr tr_s transform_keys transform_values transpose truncate
      unicode_normalize union uniq unpack unpack1 upcase upto valid_encoding? value value? values values_at with_index with_object yield_self zero? zip
      Array Complex Float Hash Integer Rational String __method__ clamp
    ].to_h { [_1, true] }.freeze
    # 自分で作ったオブジェクトに対してなら、本体で使ってよい、受け手だけを書き換えるもの
    MUTATORS = %i[
      << []= add add? append capitalize! chomp! chop! clear collect! compact! concat delete delete? delete_at delete_if delete_prefix delete_suffix
      downcase! fill filter! flatten! force_encoding freeze gsub! insert keep_if lstrip! map! merge merge! pop prepend push reject! replace reverse!
      rotate! rstrip! select! setbyte shift slice! sort! sort_by! squeeze! store string strip! sub! subtract succ! swapcase! tr! tr_s! transform_keys!
      transform_values! uniq! unshift upcase! update write
    ].to_h { [_1, true] }.freeze
    # 呼ぶたびに新しいオブジェクトを返す組み込みのメソッド
    NEW_VALUES = %i[+ - * +@ dup clone map collect select filter reject sort sort_by reverse uniq compact flatten split chars bytes lines keys values
                    merge group_by partition zip take drop upcase downcase capitalize join sub gsub tr format sprintf inspect].freeze
    # Ruby が値に暗黙に呼ぶ名前。このファイルにこの名前の def があれば、独立な本体から呼ばれうるものとして調べる
    IMPLICIT = %i[to_s inspect == != ! === =~ eql? equal? hash <=> each coerce to_str to_ary to_a to_hash to_h to_proc to_sym to_int to_i to_f to_r to_c succ
                  respond_to? respond_to_missing? method_missing initialize_copy initialize_dup initialize_clone exception message const_missing
                  integer? infinite? dig begin end marshal_dump marshal_load _dump deconstruct deconstruct_keys <  > <= >= + - * / size length].freeze
    # 本体から名前を読んでよい組み込みの定数
    CONSTANTS = (CORE_ERRORS - %i[SystemExit Interrupt SignalException] + %i[Array Hash String Integer Float Rational Complex Symbol Range Set Struct Comparable Enumerable Mutex Math Object
                                 NilClass TrueClass FalseClass Numeric Regexp StringIO GC Marshal Kernel Proc]).to_h { [_1, true] }.freeze
    # 値を使わないブロックを受け取るもの
    VOID_BLOCKS = %i[times each each_with_index loop upto downto each_index each_char each_slice each_cons each_pair each_key each_value step each_byte].freeze
    ADD = [Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::GlobalVariableOperatorWriteNode].freeze

    # いま調べている本体。root はその全体のノード（ブロック・def・lambda）、own は root が作られたばかりのオブジェクト（self）の中か
    Frame = Struct.new(:root, :own)
    # 独立な本体の全部が、外から読むもの。locals は [scope, 名前]、heap は配列など中身の変わりうる値を読むか、current は Thread.current を使うか
    Reads = Struct.new(:locals, :ivars, :gvars, :consts, :heap, :all_ivars, :current, :names)
    # 同じ Mutex の中で足し込む変数。key は [種類, scope, 名前]、lock はその Mutex の key、nodes は `x += e` のノード
    Sum = Struct.new(:lock, :nodes)

    private

    def index_effects
      @reads = Reads.new({}, {}, {}, {}, false, false, false, {})
      @sums = {}
      @visited = {}.compare_by_identity
      @defs = Hash.new { |h, k| h[k] = [] }
      @writes = Hash.new { |h, k| h[k] = [] }
      @scope_ids = {}.compare_by_identity
      @structs = {}
      @nodes.each { |n| index_node(n) }
      # この後は読むだけ。引いただけで key? が真にならないようにする
      [@defs, @writes].each { |h| h.default_proc = proc { [] } }
      # 読むたびに位置が進むものがあれば、その位置を進める名前は書き換えるものとして扱う
      @known = PURE.dup
      %i[each each_line each_char each_byte getbyte lines scan].each { @known.delete(_1) } if code.match?(/\b(?:StringIO|StringScanner|File|IO|STDIN|ARGF|Dir)\b|\$(?:stdin|<)/n)
    end

    def index_node(n)
      case n
      when Prism::DefNode then @defs[n.name] << n
      # 別名は、元の名前の def も、元が組み込みならその名前も調べる
      when Prism::AliasMethodNode then raise GiveUp unless n.new_name.is_a?(Prism::SymbolNode) && n.old_name.is_a?(Prism::SymbolNode)

                                       @defs[n.new_name.unescaped.to_sym] << n.old_name.unescaped.to_sym
      when Prism::CallNode
        as = arguments(n)
        raise GiveUp if %i[alias_method define_method define_singleton_method attr_writer attr_accessor].include?(n.name) && as.any? { |a| !a.is_a?(Prism::SymbolNode) && !a.is_a?(Prism::StringNode) } && n.name != :define_method
        if n.name == :alias_method then @defs[as[0].unescaped.to_sym] << as[1].unescaped.to_sym
        elsif %i[define_method define_singleton_method].include?(n.name)
          raise GiveUp unless as.size == 1 && as[0].respond_to?(:unescaped) && n.block.is_a?(Prism::BlockNode)

          @defs[as[0].unescaped.to_sym] << n.block
        elsif %i[attr_reader attr_accessor].include?(n.name) then as.each { |a| @structs[a.unescaped.to_sym] = true if a.respond_to?(:unescaped) }
        elsif %i[new define].include?(n.name) && n.receiver.is_a?(Prism::ConstantReadNode) && %i[Struct Data].include?(n.receiver.name)
          as.each { |a| @structs[a.unescaped.to_sym] = true if a.is_a?(Prism::SymbolNode) }
        end
      when Prism::InstanceVariableWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableAndWriteNode, Prism::InstanceVariableTargetNode
        @writes[[:ivar, nil, n.name]] << n
      when Prism::GlobalVariableWriteNode, Prism::GlobalVariableOperatorWriteNode, Prism::GlobalVariableOrWriteNode, Prism::GlobalVariableAndWriteNode, Prism::GlobalVariableTargetNode
        @writes[[:gvar, nil, n.name]] << n
      when Prism::ConstantWriteNode, Prism::ConstantOrWriteNode, Prism::ConstantTargetNode then @writes[[:const, nil, n.name]] << n
      when Prism::ClassNode, Prism::ModuleNode then @classes ||= {}
                                                    @classes[n.constant_path.slice[/\w+\z/].to_sym] = true
      when *LOCAL_WRITES then @writes[local(n)] << n
      end
    end

    def arguments(n) = n.arguments&.arguments || []

    # --- 変数 ---

    def scope_of(n)
      s = n
      (n.depth + 1).times { s = enclosing(s, *SCOPES) }
      s
    end

    def local(n) = [:local, (@scope_ids[s = scope_of(n)] ||= [s, @scope_ids.size])[1], n.name]

    def scope_node(key) = @scope_ids.keys[key[1]]

    # 変数（ローカル・インスタンス・グローバル・定数）の key。それ以外は nil
    def key_of(n)
      case n
      when Prism::LocalVariableReadNode, *LOCAL_WRITES then local(n)
      when Prism::InstanceVariableReadNode, Prism::InstanceVariableWriteNode, Prism::InstanceVariableOperatorWriteNode then [:ivar, nil, n.name]
      when Prism::GlobalVariableReadNode, Prism::GlobalVariableWriteNode, Prism::GlobalVariableOperatorWriteNode then [:gvar, nil, n.name]
      when Prism::ConstantReadNode then [:const, nil, n.name]
      end
    end

    # ほかで書き換えられる変数を見る条件か
    def waits_for_write?(cond, frame)
      descendants(cond).any? { |x| (key = key_of(x)) && @writes[key].size > 1 && (key[0] == :gvar || (key[0] == :local && !within?(scope_node(key), frame.root))) }
    end

    def within?(n, outer)
      n = @parent[n] while n && !n.equal?(outer)
      !n.nil?
    end

    # key の変数が、ブロックやメソッドの引数か
    def parameter?(key)
      ps = scope_node(key)
      ps = ps.respond_to?(:parameters) ? ps.parameters : nil
      !ps.nil? && descendants(ps).any? { |p| p.respond_to?(:name) && p.name == key[2] && p.class.name.include?("Parameter") }
    end

    # --- 値 ---

    def unwrap(n)
      n = n.body.body[0] while n.is_a?(Prism::ParenthesesNode) && n.body.is_a?(Prism::StatementsNode) && n.body.body.size == 1
      n
    end

    # この式の値が、いま作られたばかりで、ほかの所から見えないオブジェクトか
    def fresh?(n, frame, seen = [])
      case n = unwrap(n)
      when Prism::ArrayNode, Prism::HashNode, Prism::StringNode, Prism::InterpolatedStringNode then true
      when Prism::SelfNode, nil then frame&.own || false
      when Prism::LocalVariableReadNode
        key = local(n)
        seen.include?(key) || (!frame.nil? && within?(scope_node(key), frame.root) && fresh_variable?(key, frame, seen + [key]))
      when Prism::InstanceVariableReadNode
        key = [:ivar, nil, n.name]
        # `dup` は、インスタンス変数の中身を元のオブジェクトと分け合う
        seen.include?(key) || (!frame.nil? && frame.own && !code.match?(/\b(?:dup|clone)\b/n) && @writes[key].any? && fresh_writes?(key, nil, seen + [key]))
      when Prism::CallNode
        return false if @defs.key?(n.name) && n.name != :new
        return n.receiver.is_a?(Prism::ConstantReadNode) && !(@defs[:new].any?) if n.name == :new
        return fresh?(n.receiver, frame, seen) if %i[<< push].include?(n.name) && n.receiver

        # `+s` は、凍っていない s ではそのもの
        return n.receiver.is_a?(Prism::StringNode) || fresh?(n.receiver, frame, seen) if n.name == :+@

        NEW_VALUES.include?(n.name) && !n.receiver.nil?
      else false
      end
    end

    def fresh_variable?(key, frame, seen) = !parameter?(key) && fresh_writes?(key, frame, seen)

    def fresh_writes?(key, frame, seen)
      @writes[key].all? do |w|
        case w
        when Prism::LocalVariableWriteNode, Prism::InstanceVariableWriteNode, Prism::GlobalVariableWriteNode, Prism::ConstantWriteNode then fresh?(w.value, frame, seen)
        when Prism::LocalVariableOrWriteNode, Prism::InstanceVariableOrWriteNode then fresh?(w.value, frame, seen)
        when Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode then %i[+ - *].include?(w.binary_operator) && !@defs.key?(w.binary_operator)
        else false
        end
      end
    end

    # 中身が変わらない値（数・Symbol・true・false・nil）だと、文面から言えるか
    def immediate?(n, seen = [])
      case n = unwrap(n)
      when Prism::IntegerNode, Prism::FloatNode, Prism::SymbolNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::RationalNode, Prism::ImaginaryNode then true
      when Prism::LocalVariableReadNode
        key = local(n)
        return true if seen.include?(key)
        return counter?(key) && @writes[key].empty? if parameter?(key)

        @writes[key].any? && @writes[key].all? do |w|
          case w
          when Prism::LocalVariableWriteNode then immediate?(w.value, seen + [key])
          when Prism::LocalVariableOperatorWriteNode then !@defs.key?(w.binary_operator) && immediate?(w.value, seen + [key])
          else false
          end
        end
      when Prism::CallNode then n.receiver && %i[+ - * / % size length].include?(n.name) && !@defs.key?(n.name) && (%i[size length].include?(n.name) || (immediate?(n.receiver, seen) && arguments(n).all? { |a| immediate?(a, seen) }))
      else false
      end
    end

    # `4.times { |i| … }`・`(1..4).map { |i| … }` の i か
    def counter?(key)
      b = scope_node(key)
      call = @parent[b]
      return false unless b.is_a?(Prism::BlockNode) && call.is_a?(Prism::CallNode) && !@defs.key?(call.name) && b.parameters.is_a?(Prism::BlockParametersNode)

      ps = b.parameters.parameters&.requireds || []
      at = ps.index { |p| p.is_a?(Prism::RequiredParameterNode) && p.name == key[2] } or return false
      return at.zero? if %i[times upto downto].include?(call.name)
      return at == 1 if %i[each_with_index with_index].include?(call.name)
      return at.zero? if call.name == :new && call.receiver.is_a?(Prism::ConstantReadNode) && call.receiver.name == :Array

      r = unwrap(call.receiver)
      r = unwrap(r.receiver) while r.is_a?(Prism::CallNode) && r.receiver && %i[map each to_a times].include?(r.name) && r.block.nil?
      at.zero? && %i[map each flat_map each_with_object select].include?(call.name) &&
        ((r.is_a?(Prism::RangeNode) && [r.left, r.right].all? { |x| x.nil? || immediate?(x) }) || (r.is_a?(Prism::ArrayNode) && r.elements.all? { |e| immediate?(e) }) || r.is_a?(Prism::IntegerNode))
    end

    # この式の値を、だれも使わないか
    def void?(n)
      up = @parent[n]
      case up
      when Prism::ParenthesesNode, Prism::IfNode, Prism::UnlessNode, Prism::ElseNode, Prism::BeginNode, Prism::RescueNode then void?(up) && !(up.respond_to?(:predicate) && up.predicate.equal?(n))
      when Prism::StatementsNode
        return true unless up.body.last.equal?(n)

        box = @parent[up]
        case box
        when Prism::ProgramNode, Prism::WhileNode, Prism::UntilNode, Prism::EnsureNode, Prism::ForNode then true
        when Prism::DefNode then box.name == :initialize || unused_result?(box.name)
        when Prism::BlockNode
          call = @parent[box]
          return !joined_value? if @sites.key?(call)

          (VOID_BLOCKS.include?(call.name) && !@defs.key?(call.name)) || (call.name == :synchronize && void?(call))
        else void?(up)
        end
      else false
      end
    end

    # メソッド name の値を、どの呼び出しも使わないか
    def unused_result?(name)
      @unused ||= {}
      return @unused[name] if @unused.key?(name)

      @unused[name] = false
      @unused[name] = !code.match?(/:#{Regexp.escape(name.to_s)}\b/n) && @nodes.all? { |c| !c.is_a?(Prism::CallNode) || c.name != name || void?(c) }
    end

    # スレッドの値を使うか
    def joined_value? = code.match?(/\bvalue\b|\bsend\b|__send__/n)

    # --- 独立な本体を調べる ---

    # block はスレッドの本体。already は、その中で外側の本体としてもう調べたか
    def check_isolated(block)
      @site = block
      @site_call = @parent[block]
      visit(block, false)
      IMPLICIT.each { |m| visit_named(m, false) }
      # Hash の既定値と Enumerator のブロックは、読むだけの呼び出しからも動く
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && n.block.is_a?(Prism::BlockNode) && n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode)

        visit(n.block, false) if %i[Hash Enumerator].include?(n.receiver.name) && !within?(n, block)
      end
    end

    # 名前が name の、このファイルの def の全部
    def visit_named(name, own, seen = [])
      return if seen.include?(name) || !@defs.key?(name)

      @defs[name].each do |d|
        next visit(d, own) unless d.is_a?(Symbol)

        raise GiveUp unless @defs.key?(d) || @known[d] || @structs[d]

        visit_named(d, own, seen + [name])
      end
    end

    # どこかで作られた proc とブロックの全部（`x.call`・`yield` が何を動かすか決まらないとき）
    def visit_closures
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| %i[method instance_method public_method to_proc curry].include?(n.name) }

      @nodes.each do |n|
        b = n.is_a?(Prism::LambdaNode) ? n : (n.is_a?(Prism::CallNode) && n.block.is_a?(Prism::BlockNode) && (@defs.key?(n.name) || %i[proc lambda new].include?(n.name)) ? n.block : nil)
        next if b.nil? || @sites.key?(n) || within?(b, @site)

        visit(b, false)
      end
      # `&:push` で渡したもの
      @nodes.grep(Prism::BlockArgumentNode).each { |n| called(n.expression.unescaped.to_sym) if n.expression.is_a?(Prism::SymbolNode) && @defs.key?(@parent[n].name) }
    end

    def visit(root, own)
      seen = (@visited[root] ||= {})
      return if seen[own]

      seen[own] = true
      frame = Frame.new(root, own)
      children = root.is_a?(Prism::DefNode) ? [root.parameters, root.body].compact : root.compact_child_nodes
      children.each { |c| walk(c, frame) }
    end

    def walk(n, frame)
      effect(n, frame)
      n.compact_child_nodes.each { |c| walk(c, frame) }
    end

    def effect(n, frame)
      return if shared_effect?(n)

      case n
      when Prism::CallNode then call_effect(n, frame)
      when *LOCAL_WRITES
        key = local(n)
        return if within?(scope_node(key), frame.root)

        sum(n, key) || private_variable?(key) or raise GiveUp
      when Prism::LocalVariableReadNode
        key = local(n)
        return if within?(scope_node(key), frame.root)

        @reads.locals[key] = true
        @reads.heap = true unless immediate?(n)
      when Prism::InstanceVariableReadNode
        @reads.ivars[n.name] = true
        @reads.heap = true unless frame.own
      when Prism::GlobalVariableReadNode
        raise GiveUp unless n.name.match?(/\A\$[a-z_]\w*\z/i) && !%i[$stdin $stdout $stderr $_ $VERBOSE $DEBUG $PROGRAM_NAME $ERROR_INFO].include?(n.name)

        @reads.gvars[n.name] = true
        @reads.heap = true
      when Prism::InstanceVariableWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableAndWriteNode, Prism::InstanceVariableTargetNode
        return @mutating[@site_call] = true if frame.own && !n.is_a?(Prism::InstanceVariableTargetNode)
        return made_before(n) if n.is_a?(Prism::InstanceVariableOrWriteNode)

        sum(n, [:ivar, nil, n.name]) or raise GiveUp
      when Prism::GlobalVariableOperatorWriteNode then sum(n, [:gvar, nil, n.name]) or raise GiveUp
      when Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode, Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode
        raise GiveUp unless fresh?(n.receiver, frame) || (n.is_a?(Prism::IndexOperatorWriteNode) && void?(n) && owned?(n))

        @mutating[@site_call] = true

        %i[[] []=].each { |m| visit_named(m, true) } if n.class.name.include?("Index")
        [n.read_name, n.write_name].each { |m| visit_named(m, true) } if n.respond_to?(:read_name)
      when Prism::YieldNode
        # メソッドの中の yield は、呼んだ側（本体の中）のブロックを動かす。そのブロックは文面の上で本体の中にあり、もう調べている
        visit_closures unless frame.root.is_a?(Prism::DefNode)
      when Prism::WhileNode, Prism::UntilNode
        # `until stop` のように、ほかのスレッドの書き込みを待つくり返しは、作ったところで動かすと終わらない
        raise GiveUp if waits_for_write?(n.predicate, frame)
      when Prism::IfNode, Prism::UnlessNode
        # `loop do … break if $stop … end` も同じ
        raise GiveUp if n.statements&.body&.last.is_a?(Prism::BreakNode) && waits_for_write?(n.predicate, frame)
      when Prism::BlockArgumentNode then block_argument(n, frame)
      when Prism::SuperNode, Prism::ForwardingSuperNode then visit_named(enclosing(n, Prism::DefNode)&.name, frame.own)
      when Prism::ConstantReadNode then constant(n)
      when Prism::ConstantPathNode then raise GiveUp unless n.parent.is_a?(Prism::ConstantReadNode)
      when Prism::ReturnNode then raise GiveUp if enclosing(n, *SCOPES).equal?(@site)
      when Prism::GlobalVariableWriteNode, Prism::GlobalVariableOrWriteNode, Prism::GlobalVariableAndWriteNode, Prism::GlobalVariableTargetNode,
           Prism::ClassVariableReadNode, Prism::ClassVariableWriteNode, Prism::ClassVariableOperatorWriteNode, Prism::ClassVariableOrWriteNode, Prism::ClassVariableAndWriteNode, Prism::ClassVariableTargetNode,
           Prism::ConstantWriteNode, Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode, Prism::ConstantOperatorWriteNode, Prism::ConstantTargetNode,
           Prism::ConstantPathWriteNode, Prism::ConstantPathOrWriteNode, Prism::ConstantPathAndWriteNode, Prism::ConstantPathOperatorWriteNode, Prism::ConstantPathTargetNode,
           Prism::CallTargetNode, Prism::IndexTargetNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::AliasMethodNode, Prism::AliasGlobalVariableNode, Prism::UndefNode,
           Prism::BackReferenceReadNode, Prism::NumberedReferenceReadNode, Prism::XStringNode, Prism::InterpolatedXStringNode, Prism::PostExecutionNode, Prism::PreExecutionNode, Prism::FlipFlopNode, Prism::RedoNode
        raise GiveUp
      end
    end

    def constant(n)
      return if n.name == :Thread
      raise GiveUp unless @writes.key?([:const, nil, n.name]) || @classes&.key?(n.name) || CONSTANTS[n.name]

      @reads.consts[n.name] = true
      @reads.heap = true if @writes.key?([:const, nil, n.name])
    end

    def block_argument(n, frame)
      e = n.expression
      return called(e.unescaped.to_sym) if e.is_a?(Prism::SymbolNode)
      return if e.nil? || own_block?(e, frame)

      visit_closures
    end

    # 調べている def 自身が受け取ったブロックか（呼んだ側で調べている）
    def own_block?(e, frame)
      d = frame.root
      e.is_a?(Prism::LocalVariableReadNode) && d.is_a?(Prism::DefNode) && d.parameters&.block.respond_to?(:name) && d.parameters.block&.name == e.name && @writes[local(e)].empty?
    end

    # 受け手のわからない、名前だけの呼び出し
    def called(name)
      @reads.names[name] = true
      visit_named(name, false)
      raise GiveUp unless @known[name] || @structs[name] || (@defs.key?(name) && !BUILTIN.key?(name))
    end

    def call_effect(n, frame)
      if @queue_calls[n]
        # 呼んだ proc など、本体の文面の外にあるものは、だれが動かすかわからない
        raise GiveUp unless side(n).equal?(@site_call)

        @reads.heap = true
        return passes(n)
      end
      return thread_call(n) if thread_const?(n.receiver)
      return current_call(n) if thread_const?(n.receiver.is_a?(Prism::CallNode) ? n.receiver.receiver : nil) && n.receiver.name == :current
      return idle(n) if n.receiver.nil? && %i[sleep].include?(n.name) && !@defs.key?(:sleep)

      return if n.name == :synchronize && !own_synchronize? && arguments(n).empty? && n.block.is_a?(Prism::BlockNode) && lock_key(n.receiver)

      @reads.all_ivars = true if %i[inspect dup clone dump].include?(n.name)
      name = n.name
      # `f(…)` は、このファイルの def だけを呼ぶ
      mine = n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)
      own = mine ? frame.own : (name == :new || fresh?(n.receiver, frame))
      name == :new ? visit_named(:initialize, true) : nil
      visit_named(name, own)
      if %i[call () yield].include?(name) then return own_block?(n.receiver, frame) || visit_closures end
      return if @defs.key?(name) && (mine || !BUILTIN.key?(name))
      return @reads.names[name] = true if @structs[name] && arguments(n).empty?
      # `f`・`f(…)` のように受け手がなく、def もないもの
      raise GiveUp if mine && !frame.own && !%i[raise loop proc lambda catch format sprintf block_given? Integer Float String Array Rational Complex Hash __method__ class is_a? respond_to? nil? then tap itself].include?(name)
      raise GiveUp if %i[inject reduce].include?(name) && arguments(n).any? { |a| a.is_a?(Prism::SymbolNode) && !%w[+ - * | & max min].include?(a.unescaped) }
      return if @known[name]
      # GC.start など
      return if n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :GC
      # `s.items = x` と、受け手だけを書き換えるもの
      return if (MUTATORS[name] || (n.attribute_write? && !BUILTIN.key?(name))) && n.receiver && (fresh?(n.receiver, frame) || (void?(n) && owned?(n))) && (@mutating[@site_call] = true)

      raise GiveUp
    end

    def thread_call(n)
      # 中でもう1つ作って、すぐに待つスレッドは、同じ本体の続きと同じ
      return if @sites[n] == :now
      return if n.name == :pass || (n.name == :current && current_use?(n))

      raise GiveUp
    end

    # `@x ||= v`。前に入れてあれば読むだけ。独立な本体で v を計算するところまで来たら、だれが先に入れるかが順によるので、対象外で止める
    def made_before(n)
      @reads.ivars[n.name] = true
      @reads.heap = true
      (@made_before ||= {}.compare_by_identity)[n.value] ||= begin
        was = @edits[n.value]
        @edits[n.value] = -> { "(#{PREFIX}first_write; ".b + (was ? instance_exec(&was) : inner(n.value)) + ")".b }
        true
      end
    end

    def current_use?(n)
      up = @parent[n]
      up.is_a?(Prism::CallNode) && n.equal?(up.receiver)
    end

    def current_call(n)
      @reads.current = true
      raise GiveUp unless %i[[] []= key? thread_variable_get thread_variable_set thread_variable? report_on_exception=].include?(n.name)
    end

    # `sleep 0.01`。返す値は、かかった時間で変わる
    def idle(n)
      raise GiveUp unless timed?(n) && void?(n)
    end

    def timed?(n) = n.block.nil? && arguments(n).size == 1 && descendants(arguments(n)[0]).all? { |x| [Prism::IntegerNode, Prism::FloatNode, Prism::ParenthesesNode, Prism::StatementsNode, Prism::LocalVariableReadNode].any? { |k| x.is_a?(k) } || (x.is_a?(Prism::CallNode) && %i[+ - * /].include?(x.name)) || x.is_a?(Prism::ArgumentsNode) }

    # --- 同じ Mutex の中の足し算 ---

    # 1度だけ `Mutex.new` を入れた変数の key
    def lock_key(n)
      n = unwrap(n)
      key = key_of(n) or return
      ws = @writes[key]
      return unless ws.size == 1 && ws[0].respond_to?(:value) && mutex_new?(ws[0].value) && (key[0] != :local || !parameter?(key))
      # `@m = Mutex.new` は initialize の中だけ（あとで入れ替えると、別の Mutex になる）
      return if key[0] == :ivar && enclosing(ws[0], Prism::DefNode)&.name != :initialize

      key
    end

    def mutex_new?(n)
      n.is_a?(Prism::CallNode) && n.name == :new && n.arguments.nil? && n.block.nil? && (n.receiver.is_a?(Prism::ConstantReadNode) || (n.receiver.is_a?(Prism::ConstantPathNode) && thread_const?(n.receiver.parent))) && (n.receiver.name == :Mutex || library_lock?(n.receiver))
    end

    # SyncPass が置いた、代わりのクラスの Mutex か Monitor か
    def library_lock?(n) = %i[Thread__sr_Mutex Monitor].include?(n.name) && code.include?("class #{n.name}; def #{PREFIX}library")

    # `synchronize` を、このファイルの中で自分で定義しているか
    def own_synchronize?
      return @own_synchronize unless @own_synchronize.nil?

      @own_synchronize = @defs.key?(:synchronize) && @defs[:synchronize].any? { |d| !d.is_a?(Prism::DefNode) || !(c = enclosing(d, Prism::ClassNode)) || !library_lock?(c.constant_path) }
    end

    # n が `m.synchronize { … x += e … }` の x += e なら、x を @sums に入れて真を返す
    def sum(n, key)
      return false unless ADD.any? { n.is_a?(_1) } && n.binary_operator == :+ && !@defs.key?(:+) && void?(n)

      b = enclosing(n, *SCOPES)
      call = @parent[b]
      return false unless b.is_a?(Prism::BlockNode) && call.is_a?(Prism::CallNode) && call.name == :synchronize && !own_synchronize? && (lock = lock_key(call.receiver))
      # 足し込む変数とロックの組が、いつも同じ組になるもの
      same = case lock[0]
             when :const, :gvar then true
             when :ivar then key[0] == :ivar
             else key[0] == :local && lock[1] == key[1] && !parameter?(key)
             end
      return false unless same && descendants(n.value).none? { |x| key_of(x) == key }

      s = (@sums[key] ||= Sum.new(lock, {}.compare_by_identity))
      raise GiveUp if s.lock != lock

      s.nodes[n] = true
      true
    end

    # 足し込む変数を、独立な本体が別の所で読んでいないか
    def check_sums
      @sums.each_key do |key|
        raise GiveUp if key[0] == :local && @reads.locals[key]
        raise GiveUp if (key[0] == :ivar && (@reads.ivars[key[2]] || @reads.all_ivars || @reads.names[key[2].to_s.delete_prefix("@").to_sym])) || (key[0] == :gvar && @reads.gvars[key[2]])
      end
    end
  end
end
