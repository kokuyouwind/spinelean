# frozen_string_literal: true

module SourceRewrite
  # 文面にある lambda の引数の形と、変数に1度だけ入れた値
  module Literals
    private

    # names のどれかを、組み込みの値（Proc・Method・クラスの値など）について、このファイルが定義し直しうるか。上のクラスを書かない自作のクラスの
    # インスタンスメソッドだけは、組み込みの値に届かない。足す文面がこの名前を呼ぶときは、書き換えるか止めるかを、これで決める
    def changed?(*names)
      @changed ||= Hash.new { |h, name| h[name] = @nodes.grep(Prism::DefNode).any? { |d| d.name == name && !own_instance_method?(d) } || renames?(name.to_s) }
      names.any? { @changed[_1] }
    end

    def own_instance_method?(d) = d.receiver.nil? && !own_class_around(d).nil?

    # n をじかに書いた、上のクラスを書かない自作のクラス
    def own_class_around(n)
      c = enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::BlockNode, Prism::DefNode)
      c if c.is_a?(Prism::ClassNode) && c.superclass.nil? && !CORE_NAMES.include?(c.name) && !names_a_class?(c.name)
    end

    # `P = Proc` の P のように、組み込みのクラスを指しうる定数か
    def names_a_class?(name)
      @src.include?("const_set") ||
        @nodes.of(Prism::ConstantWriteNode, Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode, Prism::ConstantOperatorWriteNode, Prism::ConstantTargetNode, Prism::ConstantPathTargetNode).any? { _1.name == name } ||
        @nodes.of(Prism::ConstantPathWriteNode, Prism::ConstantPathOrWriteNode, Prism::ConstantPathAndWriteNode, Prism::ConstantPathOperatorWriteNode).any? { _1.target.name == name }
    end

    # `define_method(:arity) { … }`・`alias arity size` など、文面にある名前での定義
    def renames?(name)
      @nodes.grep(Prism::AliasMethodNode).any? { |a| !a.new_name.is_a?(Prism::SymbolNode) || a.new_name.unescaped == name } ||
        @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |x| x.unescaped == name && named_in_definer?(x) }
    end

    def named_in_definer?(x) = (as = @parent[x]).is_a?(Prism::ArgumentsNode) && (c = @parent[as]).is_a?(Prism::CallNode) && DEFINERS.include?(c.name)

    DEFINERS = %i[define_method define_singleton_method alias_method attr attr_reader attr_accessor def_delegator def_delegators def_instance_delegator def_instance_delegators send __send__ public_send].freeze

    # 足す検査が arity に使う整数の計算を、定義し直しうるか
    def integers_changed? = @src.match?(/\bInteger\b/n) && changed?(:==, :!=, :<, :>=, :-, :-@)

    # 足す検査を、利用者のメソッドを呼ばない形にする。自分の `is_a?` を持つ値や BasicObject の値に尋ねうるファイルでは、`x.is_a?(K)` を
    # `K === x` にする。`lambda?`・`arity` を定義し直しうるファイルでは、それを尋ねずに、当てはまるものとする（止める側に倒す）。
    # どちらでも確かめられないファイルでは、何も尋ねない（Proc とわからない値に `lambda?` を尋ねると、例外になる）
    def kind_tests(text)
      return "true" if unaskable?

      text = text.gsub(/\w+\.lambda\?|\w+\.arity [=!<>]=? ?-?\d+/, "true") if changed?(:lambda?, :arity) || integers_changed?
      own_is_a? ? text.gsub(/(\w+)\.is_a\?\((\w+)\)/) { "(#{$2} === #{$1})" } : text
    end

    def own_is_a?
      (@own_is_a ||= @src.include?("BasicObject") || @nodes.grep(Prism::DefNode).any? { _1.name == :is_a? } || renames?("is_a?") ? :yes : :no) == :yes
    end

    # 値のクラスを、`is_a?` でも `===` でも確かめられないファイルか
    def unaskable? = own_is_a? && changed?(:===)

    # 括弧を外した式
    def bare(e)
      e = e.body.body[0] while e.is_a?(Prism::ParenthesesNode) && e.body.is_a?(Prism::StatementsNode) && e.body.body.size == 1
      e
    end

    # 引数の形: [必須の数, 必須でない数, *r, 分解する引数があるか]。ほかの形は nil
    def shape(ps)
      ps = ps.parameters if ps.is_a?(Prism::BlockParametersNode)
      return [0, 0, false, false] if ps.nil?
      return [ps.maximum, 0, false, false] if ps.is_a?(Prism::NumberedParametersNode)
      return [1, 0, false, false] unless ps.is_a?(Prism::ParametersNode)

      requireds = ps.requireds + ps.posts
      [requireds.size, ps.optionals.size, !ps.rest.nil?, !requireds.all?(Prism::RequiredParameterNode)]
    end

    def lambda_literal(e)
      e = bare(e)
      return e if e.is_a?(Prism::LambdaNode)

      e.block if e.is_a?(Prism::CallNode) && e.name == :lambda && e.receiver.nil? && e.arguments.nil? && e.block.is_a?(Prism::BlockNode) && !own_lambda?
    end

    # このファイルが `lambda` を定義するか
    def own_lambda?
      @own_lambda ||= @nodes.grep(Prism::DefNode).any? { _1.name == :lambda } || @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { _1.unescaped == "lambda" } ? :yes : :no
      @own_lambda == :yes
    end

    # 変数に1度だけ入れた値で、読むときには必ず入っているなら、その式
    def resolve(r)
      r = bare(r)
      return r unless r.is_a?(Prism::LocalVariableReadNode)

      writes = bindings(r)
      writes&.size == 1 && writes[0].is_a?(Prism::LocalVariableWriteNode) && surely_before?(writes[0], r) ? bare(writes[0].value) : r
    end

    # 文 w が、r を含む文より前の、同じ文の並びにあるか（`q = 1 if c` の後では、q は nil かもしれない）
    def surely_before?(w, r)
      list = @parent[w]
      list.is_a?(Prism::StatementsNode) && w.location.end_offset <= r.location.start_offset && r.location.end_offset <= list.location.end_offset
    end
  end

  # 組み込みのメソッドがブロックに値を渡すときの、渡し方の違い（docs/decisions/2026-12-28-block-delivery.md）。
  #
  #   [5, 6].each_with_index.select(&->(x, y = 9) { … })   [5, 6].each_with_index.select { |x, y = 9| … }
  #   xs.each_slice(2) { |x = 0| a << x }                  xs.each_slice(2) { |t; x| x = r.replace(t); a << x }
  #
  # CRuby は、値を2つ以上渡す each を配列にまとめて受け取る `select` などで、lambda もただの proc のように呼ぶ（`rb_yield_force_blockarg`）。
  # `each_slice` と `each_cons` は、ブロックの arity が 0 のとき、渡す配列を使い回す。どちらも意味論は区別しないので、文面からわかるものは
  # 同じに動くブロックに書き換え、わからないものは動かしたところで止める。ほかの段が形を変える前に、いつもはじめに使う。
  class BlockDeliveryPass < Pass
    include Literals

    # 渡された値をまとめて、lambda もただの proc のように呼ぶメソッド
    FORCED = %i[select filter reject find detect find_all group_by partition min_by max_by minmax_by sort_by drop_while each_entry cycle grep grep_v zip].freeze
    # ブロックなしで呼ぶと、値を2つ渡す Enumerator になるメソッド
    TWO_VALUES = %i[each_with_index each_with_object with_index with_object].freeze
    # 渡された値をそのまま、lambda にも渡すメソッド
    RAW = %i[each map collect flat_map collect_concat filter_map find_index any? all? none? one? count take_while uniq to_h].freeze
    SHARED = %i[each_slice each_cons].freeze
    WHOLE = %i[to_h zip].freeze
    # 渡された配列を書き換えるメソッド
    MUTATORS = %i[<< []= push append pop shift unshift prepend insert clear concat replace delete delete_at delete_if keep_if fill].freeze
    HASH_STEPS = /\.\s*(?:select|filter|reject)\s*[).,;\n]/n
    # この段が見る書き方があるか
    SEEN = /\beach_(?:slice|cons|with_index|with_object|pair)\b|\bwith_(?:index|object)\b|\bto_h\b|\bzip\b|\bfind\b|\bdetect\b|\bmap\b|\bcollect\b|\bEnumerable\b|#{HASH_STEPS}/n
    LOOSE = /\beach_pair\s*(?:\(\s*\)\s*)?\.|\b_2\b|(?:->\s*\(?|\|)[^|{]*[=*(,]|->\s*(?:\(\s*\)\s*)?\{|\blambda\b|\|\s*\w+\s*=|#{HASH_STEPS}/n

    def self.seen?(source) = source.b.match?(SEEN) && source.b.match?(LOOSE)

    private

    def plan
      @nodes.grep(Prism::CallNode).each { |n| n.receiver && n.block && !n.safe_navigation? && !forwarded?(n) && deliver(n) }
    end

    def forwarded?(n) = n.arguments&.arguments.to_a.any?(Prism::ForwardingArgumentsNode)

    def deliver(n)
      return if defined_names.include?(n.name) && own_object?(r = resolve(n.receiver)) && !defined_elsewhere?(n.name, r)
      return struct_pairs(n) if struct_pairs?(n)
      return shared(n) if shared?(n)

      r = resolve(n.receiver)
      return stop(n) if steps_of_hash?(r) && (n.arguments && %i[min_by max_by].include?(n.name) || literal_lambda(n) && !FORCED.include?(n.name))
      return struct_to_h(n) if n.name == :to_h && @src.include?("Struct") && !exact?(shape_node(n)) && struct_to_h?(n)

      return stop_if(n, "%s.is_a?(Enumerator)") if shared_by_unknown?(n, r)

      lambda = literal_lambda(n)
      lambda ? given(n, lambda) : passed(n)
    end

    # --- 渡すブロックの形 ---

    # 引数をちょうど1つ受け取る形（渡し方によらず、同じ値を受け取る）か
    def plain?(node) = node && shape(node.parameters)&.first(3) == [1, 0, false]

    # 引数を2つ受け取れるか
    def takes_two?(l) = (f = shape(l.parameters)) && f[0] <= 2 && (f[2] || f[0] + f[1] >= 2)

    def literal_lambda(n) = (lambda_literal(n.block.expression) if n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression)

    # 文面にある、渡すブロックか lambda
    def shape_node(n) = n.block.is_a?(Prism::BlockNode) ? n.block : literal_lambda(n)

    # ファイルにある lambda の、呼び方によって動きが変わりうるものの形
    def loose_lambdas
      @loose_lambdas ||= @nodes.of(Prism::LambdaNode, Prism::CallNode).filter_map { |x| lambda_literal(x) }.reject { harmless?(_1) }.map { shape(_1.parameters) }
    end

    # 引数をちょうど1つ受け取り、`return` と `break` を使わない lambda（proc のように呼ばれても同じに動く）か
    def harmless?(l) = plain?(l) && !leaves?(l)

    # 引数を2つ受け取る lambda は、どれも、値を2つ渡されても配列1つを渡されても同じに動くか
    def pairs_only? = @nodes.of(Prism::LambdaNode, Prism::CallNode).filter_map { |x| lambda_literal(x) }.none? { |l| (f = shape(l.parameters)).nil? || f[0] == 2 && (f[3] || leaves?(l)) }

    def leaves?(l) = descendants(l).any? { |x| x.is_a?(Prism::ReturnNode) || x.is_a?(Prism::BreakNode) }

    # 引数が必須でないもの1つだけの、ブロックか lambda がファイルにあるか
    def shared_shapes? = @shared_shapes ||= @nodes.of(Prism::LambdaNode, Prism::BlockNode).any? { |b| lone_optional?(b) || optionals_only?(b) && (b.is_a?(Prism::LambdaNode) || (c = @parent[b]).is_a?(Prism::CallNode) && c.name == :lambda) } ? :yes : :no

    def optionals_only?(b) = (f = shape(b.parameters)) && f[0].zero? && f[1].positive? && !f[2]

    def lone_optional?(b) = shape(b.parameters) == [0, 1, false, false]

    # --- 受け手 ---

    def blockless?(r, names) = r.is_a?(Prism::CallNode) && names.include?(r.name) && r.receiver && r.block.nil?

    # 値を2つ以上渡す each を持つ、このファイルの Enumerable のクラス
    def wide_classes
      @wide_classes ||= @nodes.grep(Prism::DefNode).select { |d| d.name == :each && d.receiver.nil? && wide_yield?(d) }
        .filter_map { |d| enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode) }
        .select { |c| c.is_a?(Prism::ClassNode) && c.constant_path.is_a?(Prism::ConstantReadNode) }.map { _1.constant_path.name }.uniq
    end

    # クラスの定義より前にも動きうるところでは、まだない定数を読まない
    def wide_tests(n)
      wide_classes.map do |k|
        early = @nodes.grep(Prism::ClassNode).none? { |c| c.constant_path.is_a?(Prism::ConstantReadNode) && c.name == k && c.location.start_offset < n.location.start_offset }
        early ? "(defined?(#{k}) && %s.is_a?(#{k}))" : "%s.is_a?(#{k})"
      end
    end

    def wide_yield?(d)
      blk = d.parameters&.block&.name
      descendants(d).any? do |x|
        given = x.is_a?(Prism::YieldNode) || x.is_a?(Prism::CallNode) && %i[call yield].include?(x.name) && x.receiver.is_a?(Prism::LocalVariableReadNode) && x.receiver.name == blk
        given && ((as = x.arguments&.arguments.to_a).size > 1 || as.any?(Prism::SplatNode))
      end
    end

    # 値を2つ以上渡す受け手か
    def wide?(r)
      return true if blockless?(r, TWO_VALUES)

      steps_of_hash?(r) || own_wide?(r)
    end

    def own_wide?(r)
      r.is_a?(Prism::CallNode) && r.name == :new && r.receiver.is_a?(Prism::ConstantReadNode) && wide_classes.include?(r.receiver.name)
    end

    # `K.new(…)` の K が、このファイルのクラスか
    def own_object?(r)
      r.is_a?(Prism::CallNode) && r.name == :new && r.receiver.is_a?(Prism::ConstantReadNode) && @nodes.grep(Prism::ClassNode).any? { _1.constant_path.slice == r.receiver.name.to_s && _1.superclass.nil? }
    end

    # `K.new(…)` への呼び出し name が、いつも組み込みのものか: ファイルにある name の定義は、どれも K でない自作のクラスのもの
    def defined_elsewhere?(name, r)
      (@elsewhere ||= {})[[name, r.receiver.name]] ||= definers(name).all? { |d| (c = own_class_around(d)) && !(d.is_a?(Prism::DefNode) && d.receiver) && c.name != r.receiver.name } ? :yes : :no
      @elsewhere[[name, r.receiver.name]] == :yes
    end

    def definers(name)
      @nodes.grep(Prism::DefNode).select { _1.name == name } + @nodes.grep(Prism::AliasMethodNode).select { |a| !a.new_name.is_a?(Prism::SymbolNode) || a.new_name.unescaped == name.to_s } +
        @nodes.of(Prism::SymbolNode, Prism::StringNode).select { |x| x.unescaped == name.to_s && named_in_definer?(x) }
    end

    def steps_of_hash?(r) = blockless?(r, %i[select filter reject]) && resolve(r.receiver).is_a?(Prism::HashNode)

    def hash?(r) = r.is_a?(Prism::HashNode) || blockless?(r, %i[each each_pair]) && resolve(r.receiver).is_a?(Prism::HashNode)

    # 値を2つ以上渡す受け手が、ファイルのどこかにあるか
    def wide_somewhere? = @wide_somewhere ||= wide_classes.any? || @nodes.grep(Prism::CallNode).any? { |x| blockless?(x, TWO_VALUES) || steps_of_hash?(x) } ? :yes : :no

    # --- lambda を渡す呼び出し ---

    def given(n, lambda)
      r = resolve(n.receiver)
      return stop(n) if own_wide?(r) && RAW.include?(n.name) && !takes_two?(lambda)
      return if harmless?(lambda)

      form = shape(lambda.parameters)
      if n.name == :to_h
        return as_block(n, lambda) if r.is_a?(Prism::ArrayNode)

        stop_if(n, "%s.is_a?(Array)") unless hash?(r) || r.is_a?(Prism::RangeNode) || wide?(r) || form == [2, 0, false, false]
      elsif FORCED.include?(n.name) && wide?(r) || %i[find detect zip].include?(n.name) && hash?(r) || n.name == :zip && whole_zip?(r, form)
        as_block(n, lambda)
      elsif %i[map collect].include?(n.name) && form[0] > 2 && !r.is_a?(Prism::ArrayNode) && !r.is_a?(Prism::RangeNode)
        stop_if(n, "%s.is_a?(Hash)")
      elsif %i[map collect].include?(n.name) && form == PAIR && struct_steps? && !fixed_values?(r)
        stop_if(n, "%s.is_a?(Enumerator)")
      elsif FORCED.include?(n.name) && !r.is_a?(Prism::ArrayNode) && !r.is_a?(Prism::RangeNode)
        unsure(n, r, form)
      end
    end

    # 必須の引数が2つだけの形
    PAIR = [2, 0, false, false].freeze

    # Struct のブロックなしの each_pair（組を配列にまとめて1つ渡す Enumerator）が、ファイルのどこかにありうるか。CRuby の map と find は、
    # その組を、必須の引数が2つの lambda には2つに分けて渡す
    def struct_steps?
      @struct_steps ||= @src.include?("Struct") && (@nodes.grep(Prism::CallNode).any? { |x| blockless?(x, %i[each_pair]) && !resolve(x.receiver).is_a?(Prism::HashNode) } ||
                                                    @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { _1.unescaped == "each_pair" }) ? :yes : :no
      @struct_steps == :yes
    end

    # 文面からわかる、配列・Range・Hash か
    def fixed_values?(r) = r.is_a?(Prism::ArrayNode) || r.is_a?(Prism::RangeNode) || r.is_a?(Prism::HashNode)

    # 配列の zip は組を1つ、必須の引数が2つ以上の lambda には2つに分けて渡す。ほかの受け手の zip は、いつも proc のように呼ぶ
    def whole_zip?(r, form) = r.is_a?(Prism::RangeNode) || blockless?(r, SHARED + TWO_VALUES) || r.is_a?(Prism::ArrayNode) && form[0] == 2 && form[3]

    # 受け手が文面からわからない呼び出し
    def unsure(n, r, form)
      tests = []
      tests.push("%s.is_a?(Enumerator)", *wide_tests(n)) if wide_somewhere? == :yes
      tests.push("%s.is_a?(Hash)", "%s.is_a?(Enumerator)") if %i[find detect].include?(n.name) && form != PAIR
      tests << "%s.is_a?(Enumerator)" if %i[find detect].include?(n.name) && form == PAIR && struct_steps?
      tests << "!%s.is_a?(Array)" if n.name == :zip
      tests << "%s.is_a?(Array)" if n.name == :zip && form[0] > 1 && form[3]
      stop_if(n, tests.uniq.join(" || ")) if tests.any? && !called_class?(r)
    end

    # `K.find(…)` のように、クラスの関数を呼ぶところ
    def called_class?(r) = r.is_a?(Prism::ConstantReadNode) || r.is_a?(Prism::ConstantPathNode) || r.is_a?(Prism::SelfNode)

    # lambda を、同じ引数のブロックにする。`break` は LocalJumpError、メソッドの外の `return` は例外になるので止める
    def as_block(n, lambda)
      body = descendants(lambda)
      # 同じ名前のメソッドがファイルにあれば、組み込みのものとは限らない
      own = defined_names.include?(n.name) && !(own_wide?(r = resolve(n.receiver)) && defined_elsewhere?(n.name, r))
      return stop(n) if own || body.any?(Prism::BreakNode) || body.any?(Prism::ReturnNode) && enclosing(n, Prism::DefNode).nil? || body.any?(Prism::RetryNode) || heredocs_in?(n)

      edit n, -> { "#{call_text(n)} { #{parameter_text(lambda)}#{lambda.body && inner(lambda.body)} }" }
    end

    # ブロックを除いた呼び出し
    def call_text(n)
      args = n.arguments&.arguments.to_a.map { text(_1) }.join(", ")
      "#{text(n.receiver)}.#{n.name}#{"(#{args})" unless args.empty?}"
    end

    def parameter_text(b)
      return "" unless b.parameters.is_a?(Prism::BlockParametersNode)

      inside = b.parameters.slice.b.sub(/\A[(|]/n, "").sub(/[)|]\z/n, "")
      "|#{inside}| "
    end

    # --- 変数や式の Proc を渡す呼び出し ---

    # 渡す Proc を指す名前。変数でない式は、止めるかを調べる前に一時変数に入れる（`hoisted`）
    def handed_name(n)
      return unless n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression

      e = bare(n.block.expression)
      return e.name if e.is_a?(Prism::LocalVariableReadNode)
      # Symbol と Method は Proc でなく、`proc { … }` と nil は渡し方によらない
      return if e.is_a?(Prism::SymbolNode) || e.is_a?(Prism::NilNode) || lambda_literal(e)
      return if e.is_a?(Prism::CallNode) && (e.name == :proc && e.receiver.nil? && e.block || e.name == :method || e.name == :to_proc && e.receiver.is_a?(Prism::SymbolNode))

      (@handed ||= {}.compare_by_identity)[n] ||= temp
    end

    def passed(n)
      return unless (k = handed_name(n))
      return if passed_to_unknown(n, resolve(n.receiver), k)
      return if loose_lambdas.empty?

      r = resolve(n.receiver)
      return if called_class?(r)

      loose = "#{k}.is_a?(Proc) && #{k}.lambda?#{" && #{k}.arity != 1" if loose_lambdas.none? { |f| f.first(3) == [1, 0, false] }}"
      forms = loose_lambdas
      if FORCED.include?(n.name)
        return stop_when(n, "#{loose}#{" && #{k}.arity != 2" if !own_wide?(r) && pairs_only?}") if wide?(r) || %i[find detect].include?(n.name) && hash?(r)

        tests = []
        tests.push("%s.is_a?(Enumerator)", *wide_tests(n)) if wide_somewhere? == :yes
        tests.push("%s.is_a?(Hash)", "%s.is_a?(Enumerator)") if %i[find detect].include?(n.name) && forms.any? { _1 != PAIR }
        tests << "%s.is_a?(Enumerator)" if %i[find detect].include?(n.name) && forms.include?(PAIR) && struct_steps?
        tests << "!%s.is_a?(Array)" if n.name == :zip
        tests << "%s.is_a?(Array)" if n.name == :zip && forms.any? { |f| f[0] > 1 && f[3] }
        return if tests.empty? || r.is_a?(Prism::ArrayNode) && n.name != :zip

        stop_if(n, "(#{tests.uniq.join(" || ")})", loose)
      elsif n.name == :to_h && forms.any? { _1 != [2, 0, false, false] }
        stop_if(n, "(%s.is_a?(Array)#{" || %s.is_a?(Struct)" if @src.include?("Struct")})", loose)
      elsif %i[map collect].include?(n.name) && (many = forms.select { _1[0] >= 2 && _1 != PAIR }).any? && !r.is_a?(Prism::ArrayNode) && !r.is_a?(Prism::RangeNode)
        # Hash と、Hash の each の Enumerator は、必須の引数が2つ以上の lambda に、組を2つに分けて渡す
        wide_form = many.any? { _1[3] } || forms.include?(PAIR) && struct_steps? ? "" : " && #{k}.arity != 2"
        stop_if(n, "%s.is_a?(Hash) || %s.is_a?(Enumerator)", "#{loose}#{wide_form} && (#{k}.arity > 1 || #{k}.arity < -2)")
      elsif %i[map collect].include?(n.name) && forms.include?(PAIR) && struct_steps? && !fixed_values?(r)
        stop_if(n, "%s.is_a?(Enumerator)", "#{loose} && #{k}.arity == 2")
      end
    end

    # 受け手が文面からわからず、ただのブロックを渡しても渡し方が変わるもの
    def passed_to_unknown(n, r, k)
      return if called_class?(r) || r.is_a?(Prism::ArrayNode) || r.is_a?(Prism::HashNode) || r.is_a?(Prism::RangeNode)

      steps = %i[each map collect flat_map collect_concat].include?(n.name) || n.arguments && %i[min_by max_by].include?(n.name)
      if n.name == :to_h && @src.include?("Struct") && loose_lambdas.empty?
        forms = @nodes.of(Prism::BlockNode, Prism::LambdaNode).map { shape(_1.parameters) } - [[2, 0, false, false]]
        stop_if(n, "%s.is_a?(Struct)", "#{k}.is_a?(Proc)#{" && #{k}.arity != 2" if forms.none? { |f| f.nil? || f[3] }}") if forms.any?
      elsif steps && hash_steps? == :yes
        stop_if(n, "%s.is_a?(Enumerator)", "#{k}.is_a?(Proc)")
      elsif %i[map collect each].include?(n.name) && n.arguments.nil? && shared_shapes? == :yes && shared_somewhere?
        stop_if(n, "%s.is_a?(Enumerator)", "#{k}.is_a?(Proc) && (#{k}.arity == 0#{" || #{k}.arity == -1 && #{k}.lambda?" unless n.name == :each})")
      end
    end

    def hash_steps? = @hash_steps ||= @nodes.grep(Prism::CallNode).any? { steps_of_hash?(_1) } ? :yes : :no

    def shared_somewhere? = @nodes.grep(Prism::CallNode).any? { blockless?(_1, SHARED) }

    # --- 渡す配列を使い回す each_slice・each_cons ---

    def shared?(n)
      return shared_shapes? == :yes if SHARED.include?(n.name)

      %i[map collect each].include?(n.name) && n.arguments.nil? && blockless?(resolve(n.receiver), SHARED) && shared_shapes? == :yes
    end

    # 受け手が文面からわからず、配列を使い回す Enumerator かもしれない呼び出しに、必須の引数のないブロックを渡すか
    def shared_by_unknown?(n, r)
      return false unless %i[map collect each].include?(n.name) && n.arguments.nil? && (b = shape_node(n)) && shared_somewhere?
      return false if r.is_a?(Prism::ArrayNode) || r.is_a?(Prism::HashNode) || r.is_a?(Prism::RangeNode) || called_class?(r) || blockless?(r, TWO_VALUES)

      n.block.is_a?(Prism::BlockNode) ? lone_optional?(b) : n.name != :each && optionals_only?(b)
    end

    def shared(n)
      direct = SHARED.include?(n.name)
      source = direct ? n : resolve(n.receiver)
      each = direct || n.name == :each
      b = shape_node(n)
      if b.nil?
        return unless n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression

        e = bare(n.block.expression)
        return if e.is_a?(Prism::SymbolNode)
        return stop(n) unless e.is_a?(Prism::LocalVariableReadNode)

        return stop_when(n, "#{e.name}.is_a?(Proc) && (#{e.name}.arity == 0#{" || #{e.name}.arity == -1 && #{e.name}.lambda?" unless each})")
      end
      # `each_slice` は、必須でない引数だけの lambda には使い回さない
      return if each && !n.block.is_a?(Prism::BlockNode)
      return if !lone_optional?(b) && !(n.block.is_a?(Prism::BlockArgumentNode) && optionals_only?(b))
      return stop(n) unless lone_optional?(b) && !array_changed? && !changed?(:==) && !defined_names.include?(source.name) && replayable?(b, source) && source.equal?(direct ? n : bare(n.receiver))

      replay(n, b, source)
    end

    # 使い回す配列を、ブロックの先頭で入れ直して写せるか: 途中で抜けず、渡された配列を書き換えず、個数が数で書いてある
    def replayable?(b, source)
      name = shape_parameters(b).optionals[0].name
      as = source.arguments&.arguments.to_a
      return false unless as.size == 1 && as[0].is_a?(Prism::IntegerNode) && as[0].value.positive? && !heredocs_in?(b)

      inside = descendants(b)
      return false if inside.any? { |x| JUMPS.include?(x.class) }

      inside.none? do |x|
        x.is_a?(Prism::CallNode) && !leaves_array?(x, b, name) || x.is_a?(Prism::YieldNode) || x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) ||
          x.class.name.match?(/::Index(?:Operator|Or|And)WriteNode|::IndexTargetNode|::Call(?:Operator|Or|And)WriteNode/) ||
          BINDERS.include?(x.class) && x.name == name && !x.is_a?(Prism::OptionalParameterNode)
      end
    end

    # 渡された配列 name を（別の変数や、ためた配列の要素を通しても）書き換えない呼び出しか
    def leaves_array?(x, b, name)
      return false if defined_names.include?(x.name) || x.block.is_a?(Prism::BlockArgumentNode)
      return READERS.include?(x.name) unless KEEPERS.include?(x.name)

      r = bare(x.receiver) if x.receiver
      case r
      when Prism::LocalVariableReadNode then r.name != name && descendants(b).none? { |w| BINDERS.include?(w.class) && w.name == r.name }
      when Prism::InstanceVariableReadNode, Prism::GlobalVariableReadNode, Prism::ConstantReadNode
        descendants(b).none? { |w| w.class.name.match?(/::(?:Instance|Global)Variable\w*(?:Write|Target)Node/) }
      end
    end

    KEEPERS = %i[<< push append].freeze
    READERS = %i[p puts print size length count sum min max first last [] at dig join inspect to_s class frozen? nil? empty? any? all? none? include? index map collect select filter reject sort reverse dup + - * / % < > <= >= == != ! zero? even? odd? positive? negative? to_a object_id equal?].freeze

    # 書き換えた文面が呼ぶ Array のメソッドを、ファイルが定義し直しうるか
    def array_changed? = @src.match?(/\bclass\s+(?:::)?Array\b|\bArray\s*\.\s*(?!new\b)\w|\brefine\b/n)

    JUMPS = [Prism::BreakNode, Prism::NextNode, Prism::ReturnNode, Prism::RedoNode, Prism::RetryNode].freeze

    def bare_read?(r, name) = r && (r = bare(r)).is_a?(Prism::LocalVariableReadNode) && r.name == name

    def shape_parameters(b) = b.parameters.is_a?(Prism::BlockParametersNode) ? b.parameters.parameters : b.parameters

    def replay(n, b, source)
      ring, got, out = temp, temp, temp
      name = shape_parameters(b).optionals[0].name
      size = source.arguments.arguments[0].slice
      locals = [name, *(b.parameters.locals.map(&:name) if b.parameters.is_a?(Prism::BlockParametersNode))].join(", ")
      edit n, (lambda do
        clear = " #{ring}.clear if #{ring}.size == #{size};" if source.name == :each_slice
        "(#{ring} = []; #{out} = #{call_text(n)} { |#{got}; #{locals}| #{name} = #{ring}.replace(#{got}); #{b.body && inner(b.body)} };#{clear} #{out})"
      end)
    end

    # --- Struct ---

    # ブロックなしの each_pair を持つ値に、続けてブロックを渡す呼び出しか。Struct の each_pair は、値を配列にまとめて1つ渡す
    def struct_pairs?(n)
      return false unless @src.include?("Struct") && blockless?(r = resolve(n.receiver), %i[each_pair])

      !resolve(r.receiver).is_a?(Prism::HashNode) && !(n.name == :each && n.block.is_a?(Prism::BlockNode))
    end

    def struct_pairs(n)
      r = resolve(n.receiver)
      return if n.block.is_a?(Prism::BlockNode) && plain?(n.block) && %i[map collect select filter reject find detect any? all? none? sum].include?(n.name)

      direct = r.equal?(bare(n.receiver))
      direct ? stop_if(n, "%s.is_a?(Struct)", at: r.receiver) : stop(n)
    end

    def struct_to_h?(n)
      r = resolve(n.receiver)
      !r.is_a?(Prism::ArrayNode) && !r.is_a?(Prism::HashNode) && !r.is_a?(Prism::RangeNode) && !called_class?(r) && !blockless?(r, r.is_a?(Prism::CallNode) && r.name == :each_pair ? [] : [r.is_a?(Prism::CallNode) ? r.name : nil]) || struct_new?(r)
    end

    # `S.new(…)` の S が、このファイルの Struct か
    def struct_new?(r)
      r.is_a?(Prism::CallNode) && r.name == :new && r.receiver.is_a?(Prism::ConstantReadNode) && struct_names.include?(r.receiver.name)
    end

    def struct_names
      @struct_names ||= @nodes.grep(Prism::ConstantWriteNode).select { |w| struct_made?(w.value) }.map(&:name) + @nodes.grep(Prism::ClassNode).select { |c| c.superclass && struct_made?(c.superclass) }.map { _1.constant_path.slice.to_sym }
    end

    def struct_made?(v) = v.is_a?(Prism::CallNode) && v.name == :new && v.receiver.is_a?(Prism::ConstantReadNode) && v.receiver.name == :Struct

    # 必須の引数が1つか2つだけの形（意味論の Struct の to_h も、同じ値を渡す）か
    def exact?(b) = b && [[1, 0, false, false], ([2, 0, false, false] if b.is_a?(Prism::BlockNode))].include?(shape(b.parameters))

    # ブロックが、Struct のメンバーを書き換えうるか
    def writes?(b)
      descendants(b).any? do |x|
        x.is_a?(Prism::CallNode) && (x.name.end_with?("=") && !%i[== != <= >= ===].include?(x.name) || %i[send __send__ public_send].include?(x.name) || defined_names.include?(x.name)) ||
          x.is_a?(Prism::CallOperatorWriteNode) || x.is_a?(Prism::CallOrWriteNode) || x.is_a?(Prism::CallAndWriteNode) ||
          x.is_a?(Prism::IndexOperatorWriteNode) || x.is_a?(Prism::IndexOrWriteNode) || x.is_a?(Prism::IndexAndWriteNode) || x.is_a?(Prism::YieldNode)
      end
    end

    # ファイルが定義する名前（`alias select run`・`define_method(:select) { … }` も）
    def defined_names
      @defined_names ||= @nodes.grep(Prism::DefNode).map(&:name) + @nodes.grep(Prism::AliasMethodNode).map { |a| a.new_name.unescaped.to_sym if a.new_name.is_a?(Prism::SymbolNode) } +
                         @nodes.of(Prism::SymbolNode, Prism::StringNode).map { |x| x.unescaped.to_sym if named_in_definer?(x) }
    end

    # Struct の to_h は、Hash の to_h と同じに、名前と値の2つを渡す。先に写しを作るので、途中でメンバーが変わる形は止める
    def struct_to_h(n)
      return passed(n) if shape_node(n).nil?
      return stop_if(n, "%s.is_a?(Struct)") unless struct_new?(resolve(n.receiver))
      return stop(n) if writes?(shape_node(n))

      r = n.receiver
      @edits[r] = -> { "#{inner(r)}.to_h" } unless @nodes.grep(Prism::DefNode).any? { %i[to_h each_pair].include?(_1.name) }
    end

    # --- 書き換えを重ねる ---

    # n の文面を body にする。n の値を、外側の呼び出しがもう一時変数に入れていれば、その代入の右辺を body にする
    def edit(n, body) = (written_later.key?(n) ? written_later : @edits)[n] = body

    # 式 e のあった所を変数 k にする。e の値は、呼び出しの前に `written(e)` で k に入れる
    def capture(e, k)
      raise GiveUp if written_later.key?(e)

      written_later[e] = @edits[e]
      @edits[e] = -> { k }
    end

    def written(e) = (body = written_later[e]) ? instance_exec(&body) : inner(e)

    # 一時変数に入れた式と、その式の書き換え（なければ nil）
    def written_later = @written_later ||= {}.compare_by_identity

    # --- 止める ---

    WHY = "a block or a lambda that a built-in method calls in its own way"

    def stop(n) = edit n, -> { "#{PREFIX}out_of_model(\"#{WHY}\")" }

    # 渡す Proc が test を満たすなら止める
    def stop_when(n, test)
      return stop_if(n, test) if @handed&.key?(n)

      edit n, -> { "(#{kind_tests(test)} ? #{PREFIX}out_of_model(\"#{WHY}\") : #{inner(n)})" }
    end

    # 変数でない式の Proc を渡す呼び出しの、引数と Proc を、書いた順に一時変数に入れる文。入れられない引数があれば nil
    def hoisted(n)
      return -> {} unless @handed&.key?(n)

      as = n.arguments&.arguments.to_a
      return if as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) } || heredocs_in?(n)

      sets = [*as.map { [_1, temp] }, [n.block.expression, @handed[n]]]
      sets.each { |e, k| capture(e, k) }
      -> { sets.map { |e, k| "#{k} = (#{written(e)}); " }.join }
    end

    # 受け手 at が test を満たすなら止める。受け手は1度だけ計算する
    def stop_if(n, test, given = nil, at: n.receiver)
      return stop(n) unless (rest = hoisted(n))

      r = bare(at)
      if !@handed&.key?(n) && (r.is_a?(Prism::LocalVariableReadNode) || r.is_a?(Prism::ConstantReadNode))
        who = r.name.to_s
      else
        who = temp
        capture(at, who)
        set = -> { "#{who} = #{written(at)}; " }
      end
      checks = [test.gsub("%s", who), given].compact.map { "(#{kind_tests(_1)})" }.join(" && ")
      edit n, (lambda do
        first = "#{set&.call}#{rest.call}"
        "(#{first}#{checks} ? #{PREFIX}out_of_model(\"#{WHY}\") : #{inner(n)})"
      end)
    end
  end
end
