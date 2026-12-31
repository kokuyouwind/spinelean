# frozen_string_literal: true

require_relative "implicit_callers"

module SourceRewrite
  # 組み込みのクラスの `==` を定義し直したファイルの `a != b` を、`!(a == b)` にする（BasicObject#!= は `==` を呼んで、真偽を逆にする）
  class NotEqualPass < Pass
    private

    def plan
      return unless @nodes.grep(Prism::DefNode).any? { |n| n.name == :== && n.receiver.nil? && (c = owner_class(n)) && (CORE_NAMES.include?(c.name) || (c.is_a?(Prism::ClassNode) && c.superclass.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(c.superclass.name))) }
      return if @nodes.of(Prism::DefNode, Prism::SymbolNode).any? { |n| (n.is_a?(Prism::DefNode) && %i[!= !].include?(n.name)) || (n.is_a?(Prism::SymbolNode) && n.unescaped == "!=") }

      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && n.name == :!= && n.receiver && n.arguments&.arguments&.size == 1 && !n.safe_navigation? && n.block.nil? && !heredocs_in?(n)

        # 引数が `*x` の形は、演算子では書けない
        @edits[n] = -> { "(!(#{text(n.receiver)} == #{text(n.arguments.arguments[0])}))" } if n.call_operator_loc.nil?
      end
    end
  end

  # 開いたクラスのメソッドを、このファイルが使う組み込みのメソッドや構文が中で呼びうるか（docs/decisions/2026-12-24-implicit-callers.md）。
  #
  # 中で呼ぶものがなければ、`Integer#to_s` や `Array#each` の定義し直しも、文面に書いた呼び出しからしか呼ばれないので、CorePass が関数にできる。
  # 何が何を呼ぶかは、CRuby で実測した表 IMPLICIT_CALLERS（harness/implicit_callers.rb）で見る。
  module ImplicitCalls
    # 表に入れず、いつも断る名前
    ALWAYS = %i[initialize initialize_copy initialize_dup initialize_clone allocate new inherited included class respond_to? instance_of? exception backtrace set_backtrace
                full_message detailed_message to_str to_int to_open to_json to_yaml pretty_print pretty_print_cycle marshal_dump marshal_load _dump __id__ instance_variables
                call name cause].freeze

    # その値が関わるときだけ呼ぶ操作（表の `op@Time`）について、その値がこのファイルにありうるか
    RARE = {
      "Rational" => /\b(?:Rational|to_r|rationalize|quo|Time)\b|\d+ri?\b|\bpow\b/n,
      "Complex" => /\b(?:Complex|to_c|polar|rect|rectangular|pow)\b|\d(?:i|ri)\b/n,
      "Time" => /\b(?:Time|File|Process)\b/n,
      "Set" => /\b(?:Set|SortedSet|to_set)\b/n,
      "Enumerator" => /\b(?:Enumerator|to_enum|enum_for|lazy|each_entry|loop|chunk|chunk_while|slice_when|slice_before|slice_after)\b/n
    }.freeze
    # 呼べば、その値になりうる名前（`**h` や、ブロックの引数の `i` は数えない）
    RARE_CALLS = { "Rational" => %i[**], "Complex" => %i[** i] }.freeze
    # ブロックなしで呼ぶと Enumerator を返すもの
    ENUMERATORS = %i[each each_with_index each_index each_slice each_cons each_with_object each_char each_byte each_line each_key each_value each_pair each_codepoint
                     each_grapheme_cluster reverse_each times upto downto step cycle map map! collect collect! flat_map collect_concat select select! filter filter!
                     reject reject! filter_map partition group_by sort_by sort_by! min_by max_by minmax_by find detect find_index find_all delete_if keep_if
                     take_while drop_while gsub gsub! permutation combination transform_values transform_keys].freeze

    # 構文の印と、それにあたるノード
    TOKENS = {
      "%interp" => [Prism::EmbeddedStatementsNode, Prism::EmbeddedVariableNode],
      "%splat" => [Prism::SplatNode],
      "%dsplat" => [Prism::AssocSplatNode],
      "%masgn" => [Prism::MultiWriteNode, Prism::MultiTargetNode],
      "%block_arg" => [Prism::BlockArgumentNode],
      "%for" => [Prism::ForNode],
      "%hash" => [Prism::HashNode],
      "%rescue" => [Prism::RescueNode, Prism::RescueModifierNode],
      "%in" => [Prism::CaseMatchNode, Prism::MatchPredicateNode, Prism::MatchRequiredNode],
      "%case" => [Prism::CaseNode, Prism::RescueNode],
      "%range" => [Prism::RangeNode, Prism::FlipFlopNode]
    }.freeze
    # ノードで見分けない印（表に出たら、いつもあるとみなす）
    EVERYWHERE = %w[%not %safe %defined %yield].freeze

    # 中で呼ぶ操作のうち、呼び出しを文面に書き出せるもの（text_call・proc_call）
    SPELLED = { to_s: %w[%interp puts print join * String to_s], to_proc: %w[%block_arg], inspect: %w[p inspect to_s %interp puts print join String], :== => %w[== include? member? index], :<=> => %w[<=>] }.freeze

    ARITHMETIC = %w[+ - * / % ** & | ^].freeze

    # `Float(x)` などが中で呼ぶ変換のメソッドと、返すはずの値のクラス
    CONVERTS = { to_f: :Float, to_r: :Rational, to_c: :Complex }.freeze

    private

    # クラス k で定義し直した name を、書き出せない形で、組み込みが中で呼びうるか
    def called_inside?(k, name)
      return !told_apart?(k, name) if ALWAYS.include?(name)
      return true if name == :to_s && odd_message?
      # Numeric を継承したクラスの値などは、実測していない。組み込みにない名前なら、どの値でも中では呼ばれない
      return true if (IMPLICIT_CALLERS.key?(name.to_s) || BUILTIN[name] || CoreFacts::UNWRITTEN.include?(name)) && !GENERAL_MODULES.include?(k) && bases.any? { |b| b <= k }

      (IMPLICIT_CALLERS[name.to_s] || {}).any? do |classes, ops|
        classes.split.any? { |c| reaches_value?(k, Object.const_get(c), name) } && ops.split.any? { |op| used_operation?(op) && !unrelated?(k, name, op) && !replaced?(k, op) && !spelled?(name, op) && !(%i[== <=>].include?(name) && apart?(name, op)) }
      end
    end

    # 組み込みが中で呼ぶところを測っていない名前でも、このファイルでは、文面に書いた呼び出しからしか呼ばれないか
    def told_apart?(k, name)
      case name
      # 値の new。クラスの new は、もっと近い Class#new
      when :new then !(k <= Module)
      when :instance_variables then !code.match?(/\b(?:pp|pretty_inspect|Marshal)\b/n)
      when :respond_to? then quiet_answer?
      # 組み込みが name を聞くのは、クラス・例外・時差を表すもの
      when :name then [Module, Exception].none? { |c| k <= c || c <= k } && !code.match?(/\b(?:Time|Marshal)\b/n)
      else false
      end
    end

    # 変換のメソッドを呼ぶ前に、組み込みは respond_to? を聞く。答えのほかに何も変えず、変換のメソッドを足してもいないなら、結果は同じ
    CONVERSIONS = %i[to_ary to_str to_hash to_proc to_a to_int to_io to_path to_open to_sym to_r to_i to_f to_c to_h coerce method_missing respond_to_missing? marshal_dump begin_with exception
                     each call to_json to_yaml deconstruct deconstruct_keys].to_h { [_1, true] }.freeze
    ANSWER_NODES = %w[StatementsNode SymbolNode StringNode TrueNode FalseNode NilNode IntegerNode AndNode OrNode ParenthesesNode LocalVariableReadNode SuperNode ForwardingSuperNode ArgumentsNode IfNode
                      ElseNode ArrayNode].map { Prism.const_get(_1) }.freeze

    def quiet_answer?
      ds = @nodes.grep(Prism::DefNode)
      ds.none? { |d| CONVERSIONS[d.name] } && @nodes.of(Prism::AliasMethodNode, Prism::SymbolNode).none? { |a| a.is_a?(Prism::AliasMethodNode) ? CONVERSIONS[a.new_name.slice.delete_prefix(":").to_sym] : a.unescaped == "respond_to?" } &&
        ds.select { |d| d.name == :respond_to? }.all? do |d|
          d.parameters&.optionals.to_a.all? { |o| ANSWER_NODES.any? { |k| o.value.is_a?(k) } } && d.parameters&.block.nil? &&
            descendants(d.body).all? { |x| ANSWER_NODES.any? { |k| x.is_a?(k) } || (x.is_a?(Prism::CallNode) && %i[== !=].include?(x.name) && x.block.nil? && [x.receiver, *x.arguments&.arguments].all? { |y| y.is_a?(Prism::SymbolNode) || y.is_a?(Prism::LocalVariableReadNode) || y.is_a?(Prism::StringNode) }) }
        end
    end

    # 組み込みの op は、k の値では、このファイルが足した同じ名前のメソッドに置き換わっているか（op を使うのは、足した後だけ）
    def replaced?(k, op)
      return false unless op.match?(/\A[a-z]\w*[?!]?\z/) && @subs.empty?
      # Range・Rational・例外などの to_s は、中身の to_s を呼ぶ
      return false if op == "to_s" && inner_calls?

      at = @opens.filter_map { |o| top_index(o) if core(o.name).equal?(k) && (o.body&.body || []).any? { |d| d.is_a?(Prism::DefNode) && d.name.to_s == op && d.receiver.nil? && descendants(d).none? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) } } }.min
      return false if at.nil?

      name = op.to_sym
      @nodes.none? do |n|
        next enumerator?(n) && !answered_here?(n) || n.is_a?(Prism::AliasMethodNode) && n.old_name.slice.delete_prefix(":") == op unless called_names(n).include?(name)

        # 引数の中身にも、組み込みの op は届きうる
        !n.is_a?(Prism::CallNode) || n.arguments || n.block.is_a?(Prism::BlockArgumentNode) || top_index(n) <= at || n.receiver.nil?
      end
    end

    def spelled?(name, op)
      op = op.sub(/(?<=.)@[A-Z]\w+\z/, "")
      return convert_only?(name) && (@spelled = true) if CONVERTS[name].to_s == op && !op.empty?
      return false unless SPELLED.fetch(name, []).include?(op)
      return @nodes.none? { |n| called_names(n).include?(:*) && !product?(n) } if op == "*"
      # 文面の `x.to_s` の先で、組み込みの to_s が中身の to_s を呼ぶのは、Range の両端と、文字列でない値で作った例外
      # （`Range#to_s` も定義し直していて元のものを呼ばなければ、残るのは例外だけ）
      return !inner_calls? if op == "to_s" && name == :to_s

      @spelled = true
    end

    # 文面の op が、組み込みの op でも name を呼ばない書き方だけか
    def unrelated?(k, name, op)
      op = op.sub(/(?<=.)@[A-Z]\w+\z/, "")
      calls = @nodes.grep(Prism::CallNode).select { |n| n.name.to_s == op }
      return true if own_method_only?(op, calls)

      case op
      # 鍵が1つの dig は、取り出した値の dig を呼ばない
      when "dig" then name == :dig && calls.any? && @nodes.none? { |n| !n.is_a?(Prism::CallNode) && called_names(n).include?(:dig) && !passes_on?(@parent[n], :dig) } && calls.all? { |n| n.arguments&.arguments&.size == 1 && !n.arguments.arguments[0].is_a?(Prism::SplatNode) }
      # 鍵が Symbol・文字列・整数なら、鍵どうしを `==` で比べない
      when "%hash" then %i[== hash eql?].include?(name) && @nodes.grep(Prism::HashNode).all? { |n| n.elements.all? { |e| e.is_a?(Prism::AssocNode) && plain_key?(e.key) } }
      # 数の演算子を呼ぶのは、`(1.0..3.0).step(1.0)` のような数列で取り出すとき
      when "[]" then ARITHMETIC.include?(name.to_s) ? !rare_value?("Enumerator") && calls.all? { |n| n.arguments&.arguments&.size == 1 && !n.arguments.arguments[0].is_a?(Prism::SplatNode) } : %i[== hash eql?].include?(name) && calls.all? { |n| (n.arguments&.arguments || []).all? { |a| plain_key?(a) || (a.is_a?(Prism::RangeNode) && [a.left, a.right].compact.all? { |x| plain_key?(x) }) } } && @nodes.none? { |n| n.class.name.match?(/Index\w*(?:Write|Target)Node/) }
      # Kernel の `<=>` だけが `==` を呼ぶ。両端が整数の Range は、両端を比べない
      when "<=>" then name == :== && @opens.any? { |o| core(o.name).equal?(k) && (o.body&.body || []).any? { |d| d.is_a?(Prism::DefNode) && d.name == :<=> && descendants(d).none? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) } } }
      # 例外クラスの名前を並べた rescue が呼ぶのは、Module の `===`
      when "%case" then %i[== === <=>].include?(name) && !(k <= Module) && @nodes.grep(Prism::CaseNode).all? { |n| n.predicate.nil? || (compared_apart?(k) && n.conditions.grep(Prism::WhenNode).all? { |w| w.conditions.all? { |e| CoreEqualsPass.fixed?(e, @nodes) } }) } && @nodes.grep(Prism::RescueNode).all? { |n| n.exceptions.all?(Prism::ConstantReadNode) }
      when "%range" then %i[== <=>].include?(name) && @nodes.of(Prism::RangeNode, Prism::FlipFlopNode).all? { |n| n.is_a?(Prism::RangeNode) && [n.left, n.right].all? { |x| x.nil? || x.is_a?(Prism::IntegerNode) } }
      when "===" then name == :== && compared_apart?(k) && calls.all? { |n| case_held?(n) || (n.receiver && CoreEqualsPass.fixed?(n.receiver, @nodes)) } && @nodes.none? { |n| n.is_a?(Prism::SymbolNode) && n.unescaped == "===" }
      # 数に直せない相手の inspect を呼ぶのは、例外の文面だけ。Enumerator の `+` は、意味論の対象外で止まる
      when *ARITHMETIC then op == "%" && ARITHMETIC.include?(name.to_s) && calls.any? && whole_numbers?(calls) || op == "+" && name == :each && k.equal?(Enumerator) || own_operator?(k, name, op, calls) || name == :inspect && [NilClass, TrueClass, FalseClass].any? { |c| k.equal?(c) } && calls.all? { |n| number?(n.arguments&.arguments&.first) } && @nodes.all? { |n| !n.respond_to?(:binary_operator) || n.binary_operator.to_s != op || number?(n.value) }
      # 文字列などの大小の比較が `<=>` や `==` を呼ぶのは、右辺
      when "<", "<=", ">", ">=" then %i[<=> ==].include?(name) && [NilClass, TrueClass, FalseClass].any? { |c| k.equal?(c) } && calls.all? { |n| number?(n.arguments&.arguments&.first) } && @nodes.none? { |n| n.respond_to?(:binary_operator) && n.binary_operator.to_s == op }
      # クラスの名前を並べた rescue が呼ぶのは、Module の `===`
      when "%rescue" then name != :=== && !(k <= Module) && @nodes.grep(Prism::RescueNode).all? { |n| n.exceptions.all?(Prism::ConstantReadNode) }
      # Range#minmax は自分の min と max を呼ぶ。受け手がほかのクラスの値なら呼ばない
      when "minmax" then %i[min max].include?(name) && calls.any? && calls.all? { |n| (c = held_class(n.receiver)) && !(c <= k) && n.arguments.nil? } && @nodes.none? { |n| !n.is_a?(Prism::CallNode) && called_names(n).include?(:minmax) }
      # ブロックの引数が1つなら、渡した値を分けない
      when *EACH_ONE then name == :to_ary && one_value_blocks?(calls) && @nodes.none? { |n| !n.is_a?(Prism::CallNode) && called_names(n).include?(op.to_sym) }
      # このファイルのクラスの new は、自分の initialize を呼ぶだけ
      when "new" then (%i[each each_pair to_a to_h inspect].include?(name) || ARITHMETIC.include?(name.to_s)) && calls.all? { |n| own_class?(n.receiver) || (name == :inspect && (struct_new?(n) || (n.receiver.is_a?(Prism::ConstantReadNode) && (%i[Array Hash String Object].include?(n.receiver.name) || (!CORE_NAMES.include?(n.receiver.name) && !code.match?(/Error|Exception/n)))))) }
      # String と Regexp の =~ が、相手の =~ を呼ぶ
      when "=~" then name == :=~ && calls.all? { |n| (c = held_class(n.arguments&.arguments&.first)) && !(c <= k) } && @nodes.none? { |n| !n.is_a?(Prism::CallNode) && called_names(n).include?(:=~) }
      # 組み込みの inspect のうち to_s を呼ぶのは例外だけで、inspect も定義していれば、`__sr_core_inspect` が例外を対象外にする
      when "inspect", "p" then name == :to_s && @opens.any? { |o| (o.body&.body || []).any? { |d| d.is_a?(Prism::DefNode) && d.name == :inspect } }
      # each に届く前に、引数の数で例外になる
      when "sum" then %i[each +].include?(name) && calls.any? && calls.all? { |n| (as = n.arguments&.arguments || []).size > 1 && as.none? { |a| spreads?(a) } } && @nodes.none? { |n| !n.is_a?(Prism::CallNode) && called_names(n).include?(:sum) }
      # 名前が正しくないときの例外の文面だけ
      when "instance_variable_get" then name == :inspect && calls.any? && calls.all? { |n| (a = n.arguments&.arguments&.first).is_a?(Prism::SymbolNode) && a.unescaped.match?(/\A@[a-z_]\w*\z/) }
      else false
      end
    end

    # `C.new.step` のように、受け手がどれも、その名前の def を持つこのファイルのクラスの新しい値か。組み込みの step は動かない
    def own_method_only?(op, calls)
      op.match?(/\A[a-z]\w*[?!]?\z/) && calls.any? && calls.all? { |n| new_with_own?(n.receiver, op.to_sym) } &&
        @nodes.none? { |n| !n.is_a?(Prism::CallNode) && !n.is_a?(Prism::DefNode) && called_names(n).include?(op.to_sym) }
    end

    # `C.new` で、C は name の def を持つ、このファイルのクラスか
    def new_with_own?(r, name)
      r.is_a?(Prism::CallNode) && r.name == :new && own_class?(r.receiver) && !method_names.include?(:new) &&
        @nodes.grep(Prism::DefNode).any? { |d| d.name == name && d.receiver.nil? && owner_class(d)&.name == r.receiver.name && descendants(d).none? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) } }
    end

    # 整数どうしの `a % b` だけか。中でほかの演算子を呼ぶのは、Range や Rational の `%`
    def whole_numbers?(calls)
      calls.all? { |n| held_class(n.receiver) == Integer && n.arguments&.arguments&.size == 1 && n.arguments.arguments.all? { |a| literal_class(a) == Integer } } &&
        @nodes.none? { |n| (n.respond_to?(:binary_operator) && n.binary_operator == :%) || (!n.is_a?(Prism::CallNode) && !n.is_a?(Prism::DefNode) && called_names(n).include?(:%)) }
    end

    # `alias __sr_under_f f; def f(*a) = __sr_under_f(*a)` の別名か。別名は、f を呼んだときの引数でしか呼ばれない
    def passes_on?(a, name)
      return false unless a.is_a?(Prism::AliasMethodNode) && a.new_name.slice.start_with?("#{PREFIX}under_")

      under = a.new_name.slice.to_sym
      @nodes.of(Prism::CallNode, Prism::SymbolNode).all? { |c| c.is_a?(Prism::SymbolNode) ? c.unescaped != under.to_s || @parent[c].is_a?(Prism::AliasMethodNode) : c.name != under || enclosing(c, Prism::DefNode)&.name == name }
    end

    # 渡された値を、配列として分けないブロックだけを付けた呼び出しか
    def one_value_blocks?(calls)
      calls.any? && calls.all? do |n|
        next false unless n.is_a?(Prism::CallNode) && (b = n.block).is_a?(Prism::BlockNode)

        ps = b.parameters
        ps.nil? || ps.is_a?(Prism::ItParametersNode) || (ps.is_a?(Prism::NumberedParametersNode) ? ps.maximum == 1 : ps.parameters.nil? || (!spread?(ps) && ps.parameters.rest.nil?))
      end
    end
    EACH_ONE = %w[each each_entry map map! collect collect! select filter reject find detect find_all find_index any? all? none? one? count partition reverse_each times upto downto tap then].freeze

    # 文面の op の受け手が、どれも op を定義し直した k の値か
    def own_operator?(k, name, op, calls) = name.to_s == op && calls.all? { |n| (c = held_class(n.receiver)) && c <= k } && @nodes.none? { |n| (n.respond_to?(:binary_operator) && n.binary_operator.to_s == op) || (!n.is_a?(Prism::CallNode) && !n.is_a?(Prism::DefNode) && called_names(n).include?(name)) }

    # 書いた値のクラスが分かる受け手
    LITERAL = { Prism::ArrayNode => Array, Prism::HashNode => Hash, Prism::StringNode => String, Prism::InterpolatedStringNode => String, Prism::SymbolNode => Symbol,
                Prism::IntegerNode => Integer, Prism::FloatNode => Float, Prism::NilNode => NilClass, Prism::TrueNode => TrueClass, Prism::FalseNode => FalseClass,
                Prism::RangeNode => Range, Prism::RegularExpressionNode => Regexp }.freeze

    def literal_class(r)
      r = r.body.body[0] while r.is_a?(Prism::ParenthesesNode) && r.body.is_a?(Prism::StatementsNode) && r.body.body.size == 1
      LITERAL[r.class]
    end

    # 式 x の値の、文面から決まるクラス。トップレベルのローカル変数は、同じクラスの書いた値だけを入れるもの
    def held_class(x)
      return literal_class(x) unless x.is_a?(Prism::LocalVariableReadNode)
      return unless [Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::ClassNode, Prism::ModuleNode].none? { |k| enclosing(x, k) }

      ws = @nodes.select { |w| w.class.name.match?(/LocalVariable\w*(?:Write|Target)Node/) && w.name == x.name && enclosing(w, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode).nil? }
      ks = ws.map { |w| w.is_a?(Prism::LocalVariableWriteNode) ? literal_class(w.value) : nil }.uniq
      return ks[0] if ks.size == 1

      last_written(x, ws)
    end

    # 入れ直す変数でも、いちばん外側に並べた文の1つ前の `a = 1` が、そこまでの最後の代入なら、その値
    def last_written(x, ws)
      return if code.match?(/\bbinding\b/n) || ws.any? { |w| !w.is_a?(Prism::LocalVariableWriteNode) || !@parent[@parent[w]].is_a?(Prism::ProgramNode) }

      w = ws.select { |v| v.location.end_offset <= x.location.start_offset }.last
      literal_class(w.value) if w
    end

    def compared_apart?(k) = CoreEqualsPass::OWNERS.any? { |c| core(c).equal?(k) }

    def case_held?(n) = n.is_a?(Prism::CallNode) && n.name == :=== && n.receiver.is_a?(Prism::LocalVariableReadNode) && n.receiver.name.start_with?(CoreEqualsPass::HELD)

    # `Struct.new(:a)` と、それで作ったクラスの new
    def struct_new?(n) = n.is_a?(Prism::CallNode) && n.name == :new && ((n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Struct) || struct_new?(n.receiver))

    def plain_key?(n) = n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode) || n.is_a?(Prism::IntegerNode)

    # 組み込みのクラスを継承しない、このファイルのクラスの名前か
    def own_class?(r)
      r.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(r.name) && (cs = @nodes.grep(Prism::ClassNode).select { |c| c.name == r.name }).any? && cs.all? { |c| c.superclass.nil? || own_class?(c.superclass) }
    end

    # name を定義したのが、変換の関数がふつうに変換のメソッドを呼ぶクラスだけで、関数には値を1つだけ渡すか
    def convert_only?(name)
      fn = CONVERTS[name]
      @opens.all? { |o| %i[Array Hash Range].include?(o.name) || (o.body&.body || []).none? { |d| d.is_a?(Prism::DefNode) && d.name == name } } &&
        @nodes.grep(Prism::CallNode).select { |n| n.name == fn }.all? { |n| n.receiver.nil? && n.block.nil? && (as = n.arguments&.arguments || []).any? && (as.size == 1 ? !as[0].is_a?(Prism::SplatNode) : as.all? { |a| number?(a) }) }
    end

    def convert_call(n, name)
      return unless n.is_a?(Prism::CallNode) && n.name == CONVERTS[name] && n.arguments.arguments.size == 1

      spell(n) { "#{PREFIX}core_#{name}(#{argument_text(n.arguments.arguments[0])})" }
    end

    # 要素の `==`・`<=>` を呼びうる操作 op が、このファイルでは、数か、このファイルのクラスにだけ使われているか
    def apart?(name, op)
      return false unless [*%w[- % & | < <= > >= new], *(%w[[] ==] if name == :<=>)].include?(op) && @nodes.none? { |n| n.class.name.match?(/OperatorWriteNode/) || (n.is_a?(Prism::SymbolNode) && n.unescaped == op) }

      calls = @nodes.grep(Prism::CallNode).select { |n| n.name.to_s == op }
      # 書式にする文字列がない
      return true if op == "%" && @nodes.grep(Prism::StringNode).none? { |n| n.unescaped.b.include?("%") }
      # 添字の Range は、両端を比べる
      return calls.all? { |n| (n.arguments&.arguments || []).all? { |a| a.is_a?(Prism::IntegerNode) || a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) } } if op == "[]"
      # `<=>` を呼ぶのは Range.new だけ
      return calls.all? { |n| n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name != :Range } if op == "new" && name == :<=>
      return calls.all? { |n| n.receiver.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(n.receiver.name) && @nodes.grep(Prism::ClassNode).any? { |c| c.name == n.receiver.name } } if op == "new"

      calls.all? { |n| number?(n.receiver) && (!op.match?(/[<>=]/) || number?(n.arguments&.arguments&.first)) }
    end

    def number?(n)
      case n
      when Prism::ParenthesesNode then n.body.is_a?(Prism::StatementsNode) && number?(n.body.body.last)
      when Prism::IntegerNode, Prism::FloatNode then true
      when Prism::SelfNode then %i[Integer Float].include?(enclosing(n, Prism::ClassNode)&.name)
      when Prism::CallNode then (%i[+ - * / % abs -@].include?(n.name) && number?(n.receiver)) || (%i[size length].include?(n.name) && (n.receiver || %i[Array Hash String].include?(owner_class(enclosing(n, Prism::DefNode) || n)&.name)) && @nodes.grep(Prism::DefNode).none? { |d| d.name == n.name })
      end
    end

    # Range か例外の値がありうるか
    # 配列が自分を含みうるか（配列を書き換える書き方があるか）
    def cyclic? = code.match?(/<<|\b(?:push|append|unshift|prepend|insert|concat|replace|fill|map!|collect!)\b|\]\s*=[^=~]/n)

    # 自分を含む配列の2回目は、CRuby と同じく `[...]`
    def core_once
      seen = "$#{PREFIX}core_seen"
      "#{seen} = []; def #{PREFIX}core_once(r); return \"[...]\" if #{seen}.any? { |v| v.equal?(r) }; begin; #{seen}.push(r); yield; ensure; #{seen}.pop; end; end; "
    end

    def inner_error? = operations.key?("%rescue") || code.match?(/\b(?:Exception|\w*Error)\b/n)

    def range_text_replaced?
      ds = @opens.select { |o| o.name == :Range }.flat_map { |o| o.body&.body.to_a }
      ds.any? { |d| d.is_a?(Prism::DefNode) && d.name == :to_s && d.receiver.nil? && descendants(d).none? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) } } && ds.all?(Prism::DefNode)
    end

    # 引数の数が文面から決まらない引数
    def spreads?(a) = [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { |k| a.is_a?(k) }

    def inner_text? = operations.key?("%range") || operations.key?("%rescue") || code.match?(/\b(?:Range|Exception|\w*Error)\b/n) || parts_text?

    # 組み込みの to_s が、中身の to_s を呼びうるか。Range の to_s を定義し直していれば、Range は呼ばない
    def inner_calls? = inner_text? && (inner_error? || parts_text? || !range_text_replaced?)

    # Rational と Complex の to_s は、中の数の to_s を呼ぶ
    def parts_text?
      %w[Rational Complex].any? { rare_value?(_1) } && @nodes.of(Prism::DefNode, Prism::AliasMethodNode).any? do |d|
        %i[Integer Float].include?(owner_class(d)&.name) && (d.is_a?(Prism::DefNode) ? d.name.to_s : d.new_name.slice.delete_prefix(":")) == "to_s"
      end
    end

    # 例外に、文字列とわからない値を渡すか（`RuntimeError.new(3)`）。例外の inspect と message は、その値の to_s を呼ぶ
    def odd_message?
      @nodes.grep(Prism::CallNode).any? do |n|
        as = n.arguments&.arguments || []
        value = n.receiver.nil? && n.name == :raise ? as[1] : (as[0] if %i[new exception].include?(n.name) && error_name?(n.receiver))
        value && [Prism::StringNode, Prism::InterpolatedStringNode, Prism::KeywordHashNode, Prism::NilNode, Prism::SymbolNode].none? { |t| value.is_a?(t) }
      end
    end

    def error_name?(r) = (r.is_a?(Prism::ConstantReadNode) || r.is_a?(Prism::ConstantPathNode)) && r.slice.match?(/(?:Error|Exception|Interrupt)\z/)

    # Rational と Complex の中の数の name を、定義し直したか
    def of_parts?(name) = (@groups[name] || []).any? { |m| %i[Integer Float].include?(m.klass) }

    # `*` のうち、配列を join する形（`[1, 2] * ","`）でないとわかるもの
    def product?(n)
      n.is_a?(Prism::CallNode) && (text_literal?(n.receiver) || [n.receiver, n.arguments&.arguments&.first].any? { |x| x.is_a?(Prism::IntegerNode) || x.is_a?(Prism::FloatNode) })
    end

    # to_s・to_proc を中で呼ぶ操作に、足したメソッドの呼び出しを書き出す
    def spell_calls
      return unless @spelled

      (SPELLED.keys + CONVERTS.keys).each do |name|
        ms = @groups[name] or next
        # 定義がそろう前に動く操作は、どの定義を呼ぶかを追わない
        raise GiveUp unless sub_only?(name) || @flags.key?(name) || unspelled_before?(name, *ms.map { top_index(_1.open) }.minmax)

        next equal_calls if name == :==
        next compare_calls if name == :<=>

        first = ms.map { top_index(_1.open) }.min
        @nodes.each do |n|
          case name
          when :to_s then text_call(n)
          when :to_proc then proc_call(n) unless before?(n, first)
          when *CONVERTS.keys then convert_call(n, name)
          when :inspect
            text_call(n) unless @groups.key?(:to_s)
            shown_call(n)
          end
        end
      end
    end

    # トップレベルの first 番目の文より前に、書いた順に1度だけ動く式か
    def before?(n, first) = top_index(n) < first && enclosing(n, Prism::DefNode).nil? && at_once?(n)

    # トップレベルの last 番目の文より前に動きうるところに、name を中で呼ぶ操作がないか。最初の定義より前の `a == b` と `&x` は、
    # 組み込みのまま残す
    def unspelled_before?(name, first, last)
      loud = loud_before(last)
      return true if loud.empty?

      ops = [name, *SPELLED.fetch(name, []).map(&:to_sym), *CONVERTS[name]]
      kinds = %w[%interp %block_arg].select { |t| SPELLED.fetch(name, []).include?(t) }.flat_map { |t| TOKENS[t] }
      called = called_before(last)
      ops.none? { |o| called.include?(o) } && loud.none? { |i| direct_nodes(i).any? { |n| ops.intersect?(called_names(n)) && !(name == :== && early?(n)) } } &&
        @nodes.none? { |n| kinds.any? { |k| n.is_a?(k) } && top_index(n) < last && !(name == :to_proc && before?(n, first)) }
    end

    # `p x` と、配列と Hash の to_s。どちらも、中身の inspect を呼ぶ
    def shown_call(n)
      return shown_symbol(n) if n.is_a?(Prism::SymbolNode) && n.unescaped == "to_s" && !@groups.key?(:to_s)
      return unless n.is_a?(Prism::CallNode)

      as = n.arguments&.arguments || []
      if n.name == :p && n.receiver.nil?
        return if as.empty? || as.all? { |a| text_literal?(a) || (plain_key?(a) && !covers?(:inspect, Symbol) && !covers?(:inspect, Integer)) } && !covers?(:inspect, String)
        raise GiveUp if n.block || as.any? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { |k| a.is_a?(k) } }

        spell(n) { as.size == 1 ? "#{PREFIX}core_p(#{argument_text(as[0])})" : "[#{as.map { argument_text(_1) }.join(", ")}].each { |v| #{PREFIX}core_p(v) }" }
      elsif n.name == :to_s && as.empty? && n.receiver && !@groups.key?(:to_s) && !text_literal?(n.receiver)
        raise GiveUp if n.block || n.safe_navigation?

        spell(n) { "#{PREFIX}core_to_s(#{argument_text(n.receiver)})" }
      end
    end

    # `xs.map(&:to_s)`。ブロックに渡る値が1つの呼び出しだけを書き出す
    def shown_symbol(n)
      return if @parent[n].is_a?(Prism::AliasMethodNode) || (c = @parent[@parent[n]]).nil?
      raise GiveUp unless @parent[n].is_a?(Prism::BlockArgumentNode) && c.is_a?(Prism::CallNode) && c.receiver && !c.safe_navigation? && CorePass::ONE.include?(c.name) && !@groups.key?(c.name)

      x = temp
      @edits[@parent[n]] = -> { "" }
      spell(c) { "#{text(c.receiver)}.#{c.name}#{"(#{c.arguments.arguments.map { argument_text(_1) }.join(", ")})" if c.arguments} { |#{x}| #{PREFIX}core_to_s(#{x}) }" }
    end

    # 文面の `a == b` は、呼び分ける関数が、足した定義か __sr_core_equal を呼ぶ。`!=` は NotEqualPass が `!(a == b)` にした
    def equal_calls
      raise GiveUp if @stage.keys.any? { |n| n.is_a?(Prism::CallNode) && n.name == :== } || code.match?(/\b(?:Struct|Data|Set|to_str)\b|\bdef !/n)
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| n.name == :!= }

      # 同じ名前を定義し直していれば、呼び分ける関数が、組み込みの値の枝で下の関数を呼ぶ（`native_find`）。組み込みの値とわかる
      # 受け手への呼び出しは、呼び分けずに残っている（`@edits` にない）ので、ここで書き出す
      own = FINDS.keys.select { @groups.key?(_1) }
      raise GiveUp if own.any? && code.match?(LAZY_FINDS)

      own.each { |name| (@finds ||= {})[name] = true }
      @nodes.grep(Prism::CallNode).each { |n| found_call(n) if FINDS.key?(n.name) && n.receiver && !(@groups.key?(n.name) && @edits.key?(n)) }
    end

    # 配列の要素の `==` を前から呼ぶメソッドと、代わりの関数の名前
    FINDS = { include?: :include, member?: :member, index: :index }.freeze
    # 配列のほかにも要素の `==` を呼ぶ受け手があるファイル
    LAZY_FINDS = /\b(?:Enumerable|Enumerator|lazy|to_enum|enum_for)\b/n

    # `xs.include?(x)`・`xs.index(x)`。配列は、要素の `==` を前から呼ぶ
    def found_call(n)
      as = n.arguments&.arguments || []
      return if n.block || text_literal?(n.receiver) || (n.name == :index && as.size != 1)
      raise GiveUp if as.size != 1 || as[0].is_a?(Prism::SplatNode) || as[0].is_a?(Prism::KeywordHashNode) || n.safe_navigation? || code.match?(LAZY_FINDS)

      raise GiveUp if n.name == :index && last_match_beside?(n, as[0])

      (@finds ||= {})[n.name] = true
      spell(n) { "#{PREFIX}core_#{FINDS[n.name]}(#{argument_text(n.receiver)}, #{argument_text(as[0])})" }
    end

    # 文面の `a <=> b` は、呼び分ける関数が、足した定義か __sr_core_compare を呼ぶ
    def compare_calls
      raise GiveUp if @stage.keys.any? { |n| n.is_a?(Prism::CallNode) && n.name == :<=> } || code.match?(/\b(?:Struct|Data|Set|Time|to_str|to_ary|def\s+coerce)\b/n)
    end

    # 文字列にするところ。String はそのまま使い、to_s を呼ばない
    def text_call(n)
      case n
      when Prism::EmbeddedVariableNode
        spell(n) { "\#{#{wrap(:text, n.variable.slice)}}" }
      when Prism::EmbeddedStatementsNode
        return if n.statements.nil? || text_literal?(n.statements.body.last)

        spell(n) { "\#{#{wrap(:text, "(#{text(n.statements)})")}}" }
      when Prism::CallNode
        as = n.arguments&.arguments || []
        return if as.all? { text_literal?(_1) } && n.name != :join

        case n.name
        when :puts, :print, :String
          return if n.name == :String && n.receiver
          raise GiveUp unless n.receiver.nil? && n.block.nil? && as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }

          kind = n.name == :puts ? :show : :text
          return spell(n) { wrap(:text, argument_text(as[0])) } if n.name == :String

          # 出力する to_s・inspect があれば、`puts a, b` は a を出してから b を文字列にする
          if (as.size > 1 || kind == :show) && (loud_to_s? || loud_text?(:inspect))
            # 1つずつ出すと、print は `$,`・`$\` の付き方が変わり、puts は値の to_ary を呼ばない
            raise GiveUp if code.match?(kind == :text ? /\$[,\\]|\bEnglish\b/n : /\b(?:to_ary|method_missing)\b/n)

            (@writes ||= {})[kind] = true
            return spell(n) { "#{PREFIX}core_#{n.name}([#{as.map { |a| argument_text(a) }.join(", ")}])" }
          end
          spell(n) { "#{n.name}(#{as.map { |a| text_literal?(a) ? argument_text(a) : wrap(kind, argument_text(a)) }.join(", ")})" }
        when :join
          raise GiveUp unless n.receiver && n.block.nil? && !n.safe_navigation? && as.size <= 1 && as.none?(Prism::SplatNode)

          # join があるのは Array だけ。ほかの値は文字列にせずに join を呼び、NoMethodError になる
          @joins ||= !n.receiver.is_a?(Prism::ArrayNode)
          spell(n) { "#{wrap(n.receiver.is_a?(Prism::ArrayNode) ? :show : :row, text(n.receiver))}.join(#{as.map { argument_text(_1) }.join})" }
        end
      end
    end

    # `&x` に渡す値。nil はブロックなし、Proc と Symbol は組み込みのまま
    def proc_call(n)
      return unless n.is_a?(Prism::BlockArgumentNode) && n.expression && !block_parameter?(n)

      if n.expression.is_a?(Prism::SymbolNode)
        # `&:m` は、ほかの書き換えがブロックに直す。Symbol の to_proc を定義し直したときは、その定義を呼ぶので直せない
        raise GiveUp if covers?(:to_proc, Symbol)

        return
      end

      spell(n) { "&#{wrap(:proc, "(#{text(n.expression)})")}" }
    end

    def text_literal?(n) = n.is_a?(Prism::StringNode) || n.is_a?(Prism::InterpolatedStringNode)

    def spell(n, &body)
      raise GiveUp if @edits[n] || heredocs_in?(n) || in_heredoc?(n)

      @edits[n] = body
    end

    def wrap(kind, value)
      "#{PREFIX}core_#{kind}(#{value})"
    end

    # spell_calls の文面が呼ぶ関数
    def spelled_helpers
      return {} unless @spelled || (@groups.key?(:dig) && @subs.any?)

      out = {}
      CONVERTS.each do |name, fn|
        next unless @groups.key?(name) && @spelled

        ks = @groups[name].map(&:klass).uniq.map { |k| "r.is_a?(#{k})" }.join(" || ")
        out[name] = "def #{PREFIX}core_#{name}(r) = #{ks} ? (t = #{helper(name, 0, nil)}(r); t.is_a?(#{fn}) ? t : #{PREFIX}out_of_model(\"#{name} that does not return a #{fn}\")) : #{fn}(r)"
      end
      if @groups.key?(:inspect) && @spelled
        fn = helper(:inspect, 0, nil)
        show = "#{PREFIX}core_inspect"
        # Rational と Complex の inspect は、中の数の inspect を呼ぶ
        kinds = [Integer, Float, String, Symbol, NilClass, TrueClass, FalseClass, *([Rational, Complex] unless of_parts?(:inspect))].map { |k| "r.is_a?(#{k})" }.join(" || ")
        kinds += " || r.class.to_s == \"Regexp\"" if code.include?("/")
        kinds += " || %w[Class Module].include?(r.class.to_s)" if class_values?
        own = own_classes(:inspect).map { |c| "r.is_a?(#{c})" }
        # 組み込みの inspect。配列・Hash・Range・Struct は、中身の inspect を呼ぶ。自分を含む配列と Hash は、CRuby と同じく `[...]`・`{...}`
        nest = "#{show}_nest"
        # 文字列でない値は、その to_s を使う（rb_obj_as_string）
        shown = @groups.key?(:to_s) ? "" : "#{%w[Array Hash Integer Float Symbol NilClass TrueClass FalseClass].map { |k| "t.is_a?(#{k})" }.join(" || ")} ? #{PREFIX}core_to_s(t) : "
        out[:inspect] = "$#{nest} = []; def #{nest}(r, s); return s if $#{nest}.any? { |v| v.equal?(r) }; begin; $#{nest}.push(r); yield; ensure; $#{nest}.pop; end; end; " \
                        "def #{show}(r) = (t = #{fn}(r); t.is_a?(String) ? t : #{shown}#{PREFIX}out_of_model(\"inspect that does not return a String\")); " \
                        "def #{show}_key(k); return \"\#{#{show}(k)} => \" unless k.is_a?(Symbol); s = k.to_s; return #{PREFIX}out_of_model(\"inspect of a Hash with this key\") unless s.ascii_only?; s.match?(/\\A[A-Za-z_][A-Za-z_0-9]*[?!]?\\z/) ? s + \": \" : s.inspect + \": \"; end; " \
                        "def #{show}_in(r) = r.is_a?(Array) ? #{nest}(r, \"[...]\") { \"[\" + r.map { |v| #{show}(v) }.join(\", \") + \"]\" } : r.is_a?(Hash) ? (r.empty? ? \"{}\" : #{nest}(r, \"{...}\") { \"{\" + r.map { |k, v| #{show}_key(k) + #{show}(v) }.join(\", \") + \"}\" }) : " \
                        "r.is_a?(Range) ? (r.begin.nil? ? \"\" : #{show}(r.begin)) + (r.exclude_end? ? \"...\" : \"..\") + (r.end.nil? ? \"\" : #{show}(r.end)) : " \
                        "#{"r.is_a?(Struct) ? \"#<struct \" + (r.class.name.nil? ? \"\" : r.class.name + \" \") + r.to_h.map { |k, v| k.to_s + \"=\" + #{show}(v) }.join(\", \") + \">\" : " if code.match?(/\bStruct\b/n)}" \
                        "#{[kinds, *own].join(" || ")} ? r.inspect : #{PREFIX}out_of_model(\"inspect of this value\"); " \
                        "def #{PREFIX}core_to_s(r) = r.is_a?(Array) || r.is_a?(Hash) || r.is_a?(Struct) ? #{show}_in(r) : r.to_s; " \
                        "def #{PREFIX}core_p(v); print(#{show}(v), \"\\n\"); v; end"
        unless @groups.key?(:to_s)
          out[:inspect] += "; def #{PREFIX}core_text(r) = r.is_a?(String) ? r : #{PREFIX}core_to_s(r); def #{PREFIX}core_show(r) = r.is_a?(Array) ? #{nest}(r, \"[...]\") { r.map { |v| #{PREFIX}core_show(v) } } : #{PREFIX}core_text(r)"
        end
      end
      if @groups.key?(:to_s)
        range = "r.is_a?(Range) ? #{PREFIX}core_text(r.begin) + (r.exclude_end? ? \"...\" : \"..\") + #{PREFIX}core_text(r.end) : " if inner_text? && !covers?(:to_s, Range)
        errors = @groups[:to_s].map(&:klass).uniq.select { |k| core(k) <= Exception }.map { |k| "r.is_a?(#{k}) ? #{PREFIX}core_str(#{helper(:to_s, 0, nil)}(r)) : " }.join
        error = "#{errors unless @flags.key?(:to_s)}r.is_a?(Exception) ? #{PREFIX}out_of_model(\"to_s of an exception\") : " if inner_text?
        out[:to_s] = "def #{PREFIX}core_str(t) = t.is_a?(String) ? t : #{PREFIX}out_of_model(\"to_s that does not return a String\"); " \
                     "def #{PREFIX}core_text(r) = r.is_a?(String) ? r : #{range}#{error}#{"r.is_a?(Rational) || r.is_a?(Complex) ? #{PREFIX}out_of_model(\"to_s of a Rational or a Complex\") : " if of_parts?(:to_s)}#{PREFIX}core_str(#{helper(:to_s, 0, nil)}(r)); " \
                     "#{core_once if cyclic?}def #{PREFIX}core_show(r) = r.is_a?(Array) ? #{cyclic? ? "#{PREFIX}core_once(r) { r.map { |v| #{PREFIX}core_show(v) } }" : "r.map { |v| #{PREFIX}core_show(v) }"} : #{PREFIX}core_text(r)"
      end
      (@writes || {}).each_key do |kind|
        k = @groups.key?(:to_s) ? :to_s : :inspect
        out[k] += if kind == :text then "; def #{PREFIX}core_print(rs); rs.each { |r| print(#{PREFIX}core_text(r)) }; nil; end"
                  else
                    once = @groups.key?(:to_s) ? "#{PREFIX}core_once(r)" : "#{PREFIX}core_inspect_nest(r, \"[...]\")"
                    walk = @groups.key?(:to_s) && !cyclic? ? "#{PREFIX}core_puts(r)" : "(s = #{once} { #{PREFIX}core_puts(r) }; puts(s) if s)"
                    "; def #{PREFIX}core_puts(rs); rs.each { |r| r.is_a?(Array) ? #{walk} : puts(#{PREFIX}core_text(r)) }; nil; end"
                  end
      end
      if @joins
        k = @groups.key?(:to_s) ? :to_s : :inspect
        out[k] += "; def #{PREFIX}core_row(r) = r.is_a?(Array) ? #{PREFIX}core_show(r) : r"
      end
      if @groups.key?(:==)
        # 組み込みの `==`。配列などは要素の `==` を呼ぶ。数と数でない値の比較は、右辺の `==` を呼ぶ
        # 配列と Hash の `==` が組み込みのままなら、配列どうしは要素を前から比べられる
        rows = @groups[:==].all? { |m| @subs.key?(m.klass) || (!(Array <= core(m.klass)) && !(Hash <= core(m.klass)) && !code.match?(/\b(?:to_ary|to_hash)\b/n)) }
        fn = helper(:==, 1, nil)
        # 数の `==` は、知らない種類の右辺なら、右辺の `==` を呼ぶ
        numbers = "(r.is_a?(Integer) || r.is_a?(Float)) && !x.is_a?(Integer) && !x.is_a?(Float) ? (#{fn}(x, r) ? true : false) : "
        if %i[Rational Complex Numeric].any? { |k| @groups[:==].any? { |m| m.klass == k } }
          numbers += "r.is_a?(Rational) && !x.is_a?(Integer) && !x.is_a?(Float) && !x.is_a?(Rational) ? (#{fn}(x, r) ? true : false) : r.is_a?(Complex) ? #{PREFIX}out_of_model(\"== of a Complex\") : "
        end
        array = "r.is_a?(Array) && x.is_a?(Array) ? #{PREFIX}core_same(r, x) : r.is_a?(Hash) && x.is_a?(Hash) ? r.equal?(x) || (r.size == x.size && (r.empty? || r.compare_by_identity? == x.compare_by_identity?) && r.all? { |k, v| x.key?(k) && (v.equal?(x[k]) || #{fn}(v, x[k])) }) : " if rows
        array += "r.is_a?(Array) || r.is_a?(Hash) ? false : " if rows && !code.match?(/\b(?:to_ary|to_hash)\b/n)
        out[:==] = "#{"def #{PREFIX}core_same(r, x); return true if r.equal?(x); return false if r.size != x.size; i = 0; while i < r.size; return false unless r[i].equal?(x[i]) || #{fn}(r[i], x[i]); i += 1; end; true; end; " if rows}def #{PREFIX}core_equal(r, x) = #{array}r.is_a?(Array) || r.is_a?(Hash) || r.is_a?(Range) || r.is_a?(Exception) ? " \
                   "#{PREFIX}out_of_model(\"== of a value that compares its parts\") : " \
                   "#{numbers}r == x"
        out[:==] += (@finds || {}).keys.map { |f| "; def #{PREFIX}core_#{FINDS[f]}(r, x) = r.is_a?(Array) ? r.#{f == :index ? "index" : "any?"} { |v| v.equal?(x) || #{fn}(v, x) } : r.#{f}(x)" }.join
      end
      if @groups.key?(:<=>)
        # 組み込みの `<=>`。文字列は、文字列でない右辺の `<=>` を呼んで符号を逆にする。配列は要素の `<=>` を前から呼ぶ
        out[:<=>] = "def #{PREFIX}core_turn(c) = c.nil? ? nil : c > 0 ? -1 : c < 0 ? 1 : 0; " \
                    "def #{PREFIX}core_rows(r, x); return 0 if r.equal?(x); i = 0; while i < r.size && i < x.size; c = #{helper(:<=>, 1, nil)}(r[i], x[i]); return c unless c.is_a?(Integer) && c == 0; i += 1; end; r.size <=> x.size; end; " \
                    "def #{PREFIX}core_compare(r, x) = r.is_a?(String) ? (x.is_a?(String) ? r <=> x : #{PREFIX}core_turn(#{helper(:<=>, 1, nil)}(x, r))) : " \
                    "r.is_a?(Array) ? (x.is_a?(Array) ? #{PREFIX}core_rows(r, x) : nil) : " \
                    "r.is_a?(Integer) || r.is_a?(Float) ? (x.is_a?(Integer) || x.is_a?(Float) || x.is_a?(Rational) ? r <=> x : nil) : " \
                    "r.is_a?(Symbol) ? (x.is_a?(Symbol) ? r <=> x : nil) : r <=> x"
      end
      if @groups.key?(:dig) && @subs.any?
        out[:dig] = "def #{PREFIX}core_dig(r, k, *ks); v = r.is_a?(Array) || r.is_a?(Hash) ? r[k] : (return r.dig(k, *ks)); ks.empty? || v.nil? ? v : #{helper_dig}; end"
      end
      if @groups.key?(:to_proc)
        others = [TrueClass, FalseClass, Integer, Float, String, Array, Range, Exception].reject { |c| @groups[:to_proc].any? { |m| c <= core(m.klass) || core(m.klass) <= c } }
        error = "(#{others.map { "r.is_a?(#{_1})" }.join(" || ")}) ? raise(TypeError, \"no implicit conversion of \#{r.class} into Proc\") : " unless others.empty?
        out[:to_proc] = "def #{PREFIX}core_block(b) = b.is_a?(Proc) ? b : #{PREFIX}out_of_model(\"to_proc that does not return a Proc\"); " \
                        "def #{PREFIX}core_proc(r) = r.nil? ? nil : #{error}#{PREFIX}core_block(#{branches(:to_proc, "r", evaluated: false) { |m| m ? invoke(m, "r", []) : native("r", :to_proc, []) }})"
      end
      out
    end

    # 中の値の dig。持たない値は TypeError
    def helper_dig
      none = "v.is_a?(Integer) || v.is_a?(String) || v.is_a?(Symbol) || v.is_a?(Float) || true == v || false == v ? raise(TypeError, \"\#{v.class} does not have #dig method\") : #{PREFIX}core_dig(v, *ks)"
      "(#{branches(:dig, "v") { |m| m ? invoke(m, "v", "*ks") : "(#{none})" }})"
    end

    # 足した name が、クラス c の値に届くか
    def covers?(name, c) = @groups[name].any? { |m| c <= core(m.klass) }

    # クラス c の値の name の呼び出しが、k で定義し直したものに届くか
    def reaches_value?(k, c, name)
      # 実測の Object は、このファイルのクラスの値と、Class や Method のような、測っていないクラスの値も代表する
      return GENERAL_MODULES.any? { k.equal?(_1) } || MEASURED.none? { |m| k <= m || m <= k } if c == Object
      return k <= c unless c <= k

      # c の側に、もっと近い定義がある
      !(c.method_defined?(name) && (owner = c.instance_method(name).owner) != k && owner <= k && !@opens.any? { |o| core(o.name).equal?(owner) })
    end

    # 表で値を測ったクラス
    MEASURED = (IMPLICIT_CALLERS.values.flat_map(&:keys).flat_map(&:split).uniq - ["Object"]).map { Object.const_get(_1) }.freeze
    GENERAL_MODULES = [Object, Kernel, Comparable, Enumerable].freeze

    def used_operation?(op)
      op, rare = $~[1], $~[2] if op.match(/\A(.+)@([A-Z]\w+)\z/)
      return false if rare && !rare_value?(rare)

      operations.include?(op)
    end

    def rare_value?(name)
      (@rare_values ||= {}).fetch(name) do
        @rare_values[name] = code.match?(RARE.fetch(name)) || rare_call?(name) ||
                             (name == "Enumerator" && @nodes.any? { |n| enumerator?(n) && !answered_here?(n) || stepped?(n) })
      end
    end

    # Rational・Complex を返すメソッドを呼びうるか。名前を計算する呼び出しがなければ、文字列（`"i#{x}"` の i）は名前にならない
    def rare_call?(name)
      calls = RARE_CALLS.fetch(name, [])
      calls.any? { |c| operations.key?(c.to_s) } || @nodes.any? { |n| (!n.is_a?(Prism::StringNode) || code.match?(/\b(?:to_sym|intern)\b/n)) && mentioned_names(n).intersect?(calls) }
    end

    # 組み込みでは Integer だけが持つ名前。ほかの値では、このファイルのメソッドか NoMethodError になる
    INTEGER_ONLY = { times: Integer, downto: Integer }.freeze

    # 書いた値の `[1].each(*xs)` が、このファイルが前に足したメソッドを呼ぶか
    def answered_here?(n)
      return true if new_with_own?(n.receiver, n.name)
      return false unless (c = literal_class(n.receiver) || INTEGER_ONLY[n.name])

      @opens.any? { |o| core(o.name).equal?(c) && top_index(o) < top_index(n) && (o.body&.body || []).any? { |d| d.is_a?(Prism::DefNode) && d.name == n.name && d.receiver.nil? && descendants(d).none? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) } } }
    end

    # Enumerator を返しうる呼び出しか。`(1..5) % 2` は step と同じ
    def enumerator?(n)
      n.is_a?(Prism::CallNode) && n.block.nil? && n.receiver && (ENUMERATORS.include?(n.name) || (n.name == :% && !text_literal?(n.receiver) && code.match?(/\.\.|\bRange\b/n)))
    end

    # ブロックを書いていない `step`。`&b` の b は nil かもしれない
    def stepped?(n)
      return false unless called_names(n).include?(:step)

      !n.is_a?(Prism::CallNode) || !n.block.is_a?(Prism::BlockNode) && !(n.block.nil? && n.receiver && answered_here?(n))
    end

    # このファイルが使う、メソッドの名前と構文の印
    def operations
      @operations ||= begin
        any_name = @nodes.grep(Prism::CallNode).any? { |n| CoreFacts::NAMED.include?(n.name) && n.arguments && !name_literal?(n.arguments.arguments[0]) }
        out = EVERYWHERE.dup
        @nodes.each do |n|
          # CoreEqualsPass が書き出した、定義し直したクラスの値には届かない `===`
          next if case_held?(n)

          out.concat((any_name ? mentioned_names(n) : called_names(n)).map(&:to_s))
          TOKENS.each { |t, kinds| out << t if kinds.any? { |k| n.is_a?(k) } }
          out << "%params" if (n.is_a?(Prism::BlockParametersNode) || n.is_a?(Prism::NumberedParametersNode)) && spread?(n)
          out << enclosing(n, Prism::DefNode)&.name.to_s if n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode)
        end
        out.to_h { [_1, true] }
      end
    end

    # 渡された1つの値を、配列として分けうるブロックの引数か
    def spread?(n)
      return n.maximum > 1 if n.is_a?(Prism::NumberedParametersNode)

      ps = n.parameters or return false
      ps.requireds.size + ps.optionals.size + ps.posts.size + (ps.rest ? 1 : 0) > 1 || (ps.requireds + ps.posts).any?(Prism::MultiTargetNode)
    end
  end
end
