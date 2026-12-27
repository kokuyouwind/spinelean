# frozen_string_literal: true

module SourceRewrite
  # ListPass の続き。値にしたクラスに尋ねる `k.instance_methods(false)`・`k.method_defined?(n)` などを、クラスごとの答えで呼び分ける関数にする
  # （docs/decisions/2026-12-27-reflection-calls.md）。
  #
  #   k.instance_methods(false).sort     __sr_list_1(k).sort     k が C なら [:f, :g]、このファイルにないクラスなら対象外、クラスでなければ NoMethodError
  #   k.method_defined?(m)               __sr_list_2(k, m)
  module ListValues
    LISTS = %i[instance_methods public_instance_methods private_instance_methods protected_instance_methods singleton_methods methods].freeze
    ASKS = %i[method_defined? public_method_defined? private_method_defined? protected_method_defined?].freeze
    VISIBILITY = %i[public private protected].freeze
    # 値になりうる組み込みのクラス
    CORE_VALUES = %w[String Symbol Integer Float Array Hash Range NilClass Object].freeze

    # 組み込みのクラスを開いたもの。写しを作れないので、足した名前だけを覚える
    Core = Struct.new(:real)

    # 問いの答え。result は true・false か、名前の並びか、[:by_class, クラスごとの答え]。builtin は、組み込みのメソッドも入った並びか
    Answer = Struct.new(:result, :builtin, :path)

    private

    # RespondPass が答えられない、クラスそのものへの `C.respond_to?(:f)`。後で開き直すクラスと、クラスの本体の途中
    def class_asks
      asks = @nodes.grep(Prism::CallNode).select { |n| n.name == :respond_to? && n.block.nil? && !n.safe_navigation? && arguments(n).size.between?(1, 2) && literal(arguments(n)[0]) && [nil, Prism::TrueNode, Prism::FalseNode].include?(arguments(n)[1]&.class) }
      return [] if asks.empty? || method_names.intersect?(%i[respond_to? respond_to_missing? method_missing]) && asks.none? { |n| n.receiver.nil? }

      opened = @nodes.of(Prism::ClassNode, Prism::ModuleNode).map(&:name).tally
      later = @nodes.grep(Prism::DefNode).filter_map { |d| d.receiver.name if d.receiver.is_a?(Prism::ConstantReadNode) }
      bare = asks.any? { |n| n.receiver.nil? && enclosing(n, Prism::DefNode).nil? }
      asks.select do |n|
        case n.receiver
        when nil, Prism::SelfNode then enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode).then { |c| c && !c.is_a?(Prism::DefNode) }
        when Prism::ConstantReadNode then bare || opened.fetch(n.receiver.name, 0) > 1 || later.include?(n.receiver.name)
        end
      end
    end

    # 写しに、同じ名前を尋ねた答え
    def responds(n, space, path)
      k = receiver(n, space, path)
      return if k.nil? || k == Object || method_names.intersect?(%i[respond_to? respond_to_missing?])

      k = k.real if k.is_a?(Core)
      m, all = literal(arguments(n)[0]), arguments(n)[1].is_a?(Prism::TrueNode)
      raise GiveUp if @tops.include?(m) || k.singleton_class.ancestors.any? { |c| @core.key?(c) && @core[c].key?(m) }

      out = k.respond_to?(m, all)
      # harness が読み込んだライブラリのメソッドは、このプログラムにはない
      raise GiveUp if out && !builtin_or_own?(k.singleton_class, m)

      Answer.new(out, false, path)
    end

    # 受け手が値の問い n の答え（クラスの名前から、そのクラスでの答え）。答えられない形なら nil
    def by_class(n, path)
      r = n.receiver
      return if r.nil? || r.is_a?(Prism::SelfNode) || r.is_a?(Prism::ConstantReadNode) || r.is_a?(Prism::ConstantPathNode) || n.block || heredocs_in?(n)

      as = arguments(n)
      return if as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }
      return if reverse_redefined?
      return unless ASKS.include?(n.name) ? as.size.between?(1, 2) : %i[instance_methods public_instance_methods private_instance_methods protected_instance_methods].include?(n.name) && as.size == 1 && as[0].is_a?(Prism::FalseNode)

      return if renewed_constants?

      answers = asked_spaces.to_h do |name, k|
        [name, answer_of(n, k, path)]
      end
      Answer.new([:by_class, answers], false, path)
    end

    # 値になりうるクラスとモジュール。組み込みのクラスは、文面に名前があるものだけ
    def asked_spaces
      own = @spaces.reject { |name, k| k.is_a?(Core) || (!k.is_a?(Class) && !module_value?(name)) }
      @core_values ||= (@nodes.grep(Prism::ConstantReadNode).map { |c| c.name.to_s } + @nodes.grep(Prism::StringNode).map { |c| c.unescaped }).uniq.select { |c| CORE_VALUES.include?(c) && !own_name?(c) }
      own.merge(@core_values.to_h { |c| [c, Object.const_get(c)] })
    end

    # クラスの名前に、別のクラスを入れ直しうるか。値がどちらのクラスかは、名前ではわからない
    def renewed_constants?
      made = @nodes.of(Prism::ConstantWriteNode).map(&:name)
      code.match?(/\bremove_const\b/n) || made.uniq.size != made.size || made.intersect?(@nodes.of(Prism::ClassNode, Prism::ModuleNode).map(&:name))
    end

    def own_name?(name) = @nodes.of(Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode).any? { |c| c.name.to_s == name }

    def module_value?(name)
      @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).any? do |c|
        c.slice == name && !@parent[c].is_a?(Prism::ModuleNode) && !(@parent[c].is_a?(Prism::CallNode) && c.equal?(@parent[c].receiver)) && !(@parent[c].is_a?(Prism::ArgumentsNode) && %i[include extend prepend].include?(@parent[@parent[c]].name))
      end
    end

    def answer_of(n, k, path)
      as = arguments(n)
      # 組み込みのクラスの一覧は、名前が多く、処理系の版で変わる
      return :unknown if !ASKS.include?(n.name) && k.name

      v = if ASKS.include?(n.name)
            inherit = as.size < 2 || (as[1].is_a?(Prism::TrueNode) ? true : as[1].is_a?(Prism::FalseNode) ? false : (return :unknown))
            names_or_answer(k, n.name, literal(as[0]), inherit)
          else listed_names(k, n.name, true, path)&.result&.sort
          end
      v.nil? ? :unknown : v
    rescue GiveUp
      :unknown
    end

    def names_or_answer(k, name, m, inherit)
      return asked(k, name, m, inherit) if m
      return every(k, name, inherit)&.sort unless name.start_with?("private") && inherit
      return nil if k.name || k.ancestors.any? { @core.key?(_1) && !@core[_1].empty? }

      # トップレベルの def は、Object の private のメソッド
      (k.private_instance_methods.select { |m| builtin_or_own?(k, m) } | @tops).sort - k.public_instance_methods - k.protected_instance_methods
    end

    # 処理系の起動のしかたで、あるかどうかが変わる private のメソッド
    LOOSE = Object.private_instance_methods.select { |m| (at = Object.instance_method(m).source_location) && !at[0].start_with?("<internal:") }.map(&:to_s).freeze
    private_constant :LOOSE

    # 本体に、呼び出しの動きうる文がないクラス・モジュールか。その途中の表は、だれにも見えない
    def quiet?(c)
      stmts = c.body
      return true if stmts.nil?
      return false unless stmts.is_a?(Prism::StatementsNode)

      stmts.body.all? do |s|
        case s
        when Prism::DefNode, Prism::AliasMethodNode then true
        when Prism::SingletonClassNode, Prism::ClassNode, Prism::ModuleNode then quiet?(s)
        when Prism::CallNode then s.receiver.nil? && s.block.nil? && (VISIBILITY + %i[include attr_reader attr_writer attr_accessor alias_method module_function]).include?(s.name)
        when Prism::ConstantWriteNode, Prism::InstanceVariableWriteNode then descendants(s.value).none?(Prism::CallNode) && !s.value.is_a?(Prism::CallNode)
        else false
        end
      end
    end

    # 後で動く問い n が動きうる、最初と最後のトップレベルの文の番号
    def runs(n)
      all = @root.statements.body
      top = n
      top = @parent[top] until @parent[@parent[top]].is_a?(Prism::ProgramNode)
      made = case top
             when Prism::DefNode then top.name if top.receiver.nil?
             when Prism::LocalVariableWriteNode then top.name if at_top_block?(n, top)
             end
      # `initialize`・`to_s` などは、名前を書かなくても組み込みの操作が呼ぶ
      return [0, all.size] if made.nil? || top.is_a?(Prism::DefNode) && called_unnamed?(made)

      at = all.each_index.reject { |i| all[i].equal?(top) || [all[i], *descendants(all[i])].none? { |x| mentions?(x, made) } }
      return [all.size + 1, all.size + 1] if at.empty?

      # 名前を書いた文が、その場で呼ぶだけなら、その後では動かない
      last = !kept?(n, top) && at.all? { |i| [all[i], *descendants(all[i])].all? { |x| !mentions?(x, made) || called_now?(x) } }
      [at[0] + 1, last ? at[-1] + 1 : all.size]
    end

    def called_unnamed?(name) = IMPLICIT_CALLERS.key?(name.to_s) || CoreMethods::OBJECT.include?(name.to_s) || %i[initialize initialize_copy initialize_dup initialize_clone method_missing respond_to_missing? inherited].include?(name)

    # 問い n が、top の中の、後で動きうるブロックか Enumerator の中にあるか。top を呼んだ後でも動く
    def kept?(n, top)
      return true if top.is_a?(Prism::DefNode) && descendants(top).any? { |x| x.is_a?(Prism::CallNode) && %i[to_enum enum_for].include?(x.name) }

      up = n
      own = top.is_a?(Prism::DefNode) ? 0 : 1
      late = 0
      late += 1 if up.is_a?(Prism::LambdaNode) || (up.is_a?(Prism::BlockNode) && !at_once?(up)) until (up = @parent[up]).equal?(top)
      late > own
    end

    # トップレベルの文が、その場で動かす呼び出しか
    def called_now?(x)
      return false unless x.is_a?(Prism::CallNode) || (x.is_a?(Prism::LocalVariableReadNode) && (c = @parent[x]).is_a?(Prism::CallNode) && c.name == :call && x.equal?(c.receiver))

      up = x
      while (up = @parent[up])
        return false if up.is_a?(Prism::DefNode) || up.is_a?(Prism::LambdaNode) || up.is_a?(Prism::PostExecutionNode) || (up.is_a?(Prism::BlockNode) && !at_once?(up))
      end
      true
    end

    # `pr = proc { … }` の中か
    def at_top_block?(n, w)
      v = w.value
      b = v.is_a?(Prism::CallNode) && v.receiver.nil? && %i[proc lambda].include?(v.name) ? v.block : v
      (b.is_a?(Prism::BlockNode) || b.is_a?(Prism::LambdaNode)) && descendants(b).any? { _1.equal?(n) }
    end

    def mentions?(x, name)
      case x
      when Prism::CallNode then x.name == name || %i[send __send__ public_send method].include?(x.name) && !literal(arguments(x)[0])
      when Prism::SymbolNode, Prism::StringNode then x.unescaped == name.to_s
      when Prism::LocalVariableReadNode, Prism::LocalVariableWriteNode, Prism::LocalVariableTargetNode then x.name == name
      else false
      end
    end

    # 動きうる間に、答えが was から now に変わったときの答え。値にしたクラスへの問いは、変わったクラスだけをわからないことにする。
    # 新しくできたクラスは、それまで値になっていない
    def merged(was, now)
      return was == now ? now : :unknown unless [was, now].all? { |v| v.is_a?(Answer) && v.result.is_a?(Array) && v.result[0] == :by_class }

      old = was.result[1]
      Answer.new([:by_class, now.result[1].to_h { |k, v| [k, old.key?(k) && old[k] != v ? :unknown : v] }], false, now.path)
    end

    # このファイルのクラスのオブジェクトに、名前の値で呼ぶか。クラスの表は変わらない
    def sent_to_object?(n)
      r = n.receiver
      return arguments(n).size == 1 && (d = enclosing(n, Prism::DefNode)) && d.receiver.nil? && @parent[@parent[d]].is_a?(Prism::ClassNode) if r.nil? || r.is_a?(Prism::SelfNode)

      made = ->(v) { v.is_a?(Prism::CallNode) && v.name == :new && v.receiver.is_a?(Prism::ConstantReadNode) && !maker?(v) }
      return made.(r) unless r.is_a?(Prism::LocalVariableReadNode)

      ws = @nodes.select { |w| w.class.name.match?(/::LocalVariable\w*(?:Write|Target)Node\z/) && w.name == r.name }
      ws.any? && ws.all? { |w| w.is_a?(Prism::LocalVariableWriteNode) && made.(w.value) } && @nodes.none? { |p| p.class.name.include?("Parameter") && p.respond_to?(:name) && p.name == r.name }
    end

    # `E = Data.define(*names)` の E を、E.new にだけ使うか
    def only_made?(s)
      return false unless %i[Struct Data].include?(s.value.receiver.name) && s.value.block.nil? && arguments(s.value).any?(Prism::SplatNode)

      @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).none? { |c| c.name == s.name && !((up = @parent[c]).is_a?(Prism::CallNode) && c.equal?(up.receiver) && %i[new []].include?(up.name)) }
    end

    def by_class_edit(n, answers)
      lists = !ASKS.include?(n.name)
      name = "#{PREFIX}list_#{(@list_count = (@list_count || 0) + 1)}"
      # 名前の並びは、ほかの段が `send` などの名前を見て止まらないように、逆さに書く。並びの順は決められない
      ordered = lists && !unordered_value?(n)

      as = arguments(n)
      asks = !lists && literal(as[0]).nil?
      extra = as.size == 2 && !as[1].is_a?(Prism::TrueNode) && !as[1].is_a?(Prism::FalseNode)
      stop = "#{PREFIX}out_of_model(\"the methods of a class outside this file\")"
      rows = answers.map do |c, v|
        # 空白の入った名前は、空白で区切る一覧に入れられない
        value = if v == :unknown || (ordered && v.size > 1) || (asks && v.any? { |m| m.match?(/\s/) }) then stop
                elsif lists then "[#{v.map(&:inspect).join(", ")}]"
                elsif asks then "(#{"#{Listed.text(LOOSE, "m.to_s")} ? #{stop} : " if n.name.start_with?("private")}m.is_a?(Symbol) || m.is_a?(String) ? \"#{" #{v.join(" ")} ".reverse}\".reverse.split(\" \").include?(m.to_s) : #{PREFIX}out_of_model(\"the methods of a class with this name\"))"
                else v.to_s
                end
        "#{class_value_test("k", c, @spaces[c].is_a?(Module) && !@spaces[c].is_a?(Class))} ? #{value} : "
      end
      # ほかの段が、名前だけを見て止まらないように、逆さに書く
      message = "\"undefined method '\#{\"#{n.name.to_s.reverse}\".reverse}' for \#{k.nil? ? \"nil\" : k == true ? \"true\" : k == false ? \"false\" : \"an instance of \#{k.class}\"}\""
      # 自分の method_missing が答えることがある
      missing = "true ? #{PREFIX}out_of_model(\"a method that may be missing\") : " if method_names.include?(:method_missing)
      (@list_helpers ||= []) << "def #{name}(k#{", m" if asks}#{", i" if extra}) = #{rows.join}k.class == Class || k.class == Module ? #{stop} : #{missing}raise(NoMethodError, #{message}); "

      @edits[n] = lambda do
        call = ->(r) { "#{name}(#{[r, *(text(as[0]) if asks), *(text(as[1]) if extra)].join(", ")})" }
        next call.(text(n.receiver)) unless n.safe_navigation?

        t = temp
        "((#{t} = #{text(n.receiver)}).nil? ? nil : #{call.(t)})"
      end
    end

    # 並びの順を見せない使い方か。トップレベルの def の値なら、その呼び出しの使い方を見る
    def unordered_value?(n)
      n = unwrapped(n)
      return true if unordered_use?(n) || sorted_later?(n) || unordered_local?(n)

      d = @parent[@parent[n]]
      return false unless d.is_a?(Prism::DefNode) && d.receiver.nil? && @parent[@parent[d]].is_a?(Prism::ProgramNode) && @parent[n].body.last.equal?(n) && method_names.count(d.name) <= 1

      @nodes.of(Prism::CallNode, Prism::SymbolNode).all? { |c| c.is_a?(Prism::SymbolNode) ? c.unescaped != d.name.to_s : c.name != d.name || unordered_use?(c) || sorted_later?(c) }
    end

    # `ms = …` の ms を、順を見せない使い方だけに使うか
    def unordered_local?(n)
      w = @parent[n]
      w.is_a?(Prism::LocalVariableWriteNode) && @parent[w].is_a?(Prism::StatementsNode) && !@parent[w].body.last.equal?(w) && @nodes.of(Prism::LocalVariableReadNode).all? { |r| r.name != w.name || unordered_use?(r) || sorted_later?(r) }
    end

    # 値を作るだけの文。`return`・`break`・代入などは、並びの順が見える
    VALUE_NODES = [Prism::BlockNode, Prism::StatementsNode, Prism::BlockParametersNode, Prism::ParametersNode, Prism::RequiredParameterNode, Prism::NumberedParametersNode, Prism::ItParametersNode, Prism::LocalVariableReadNode,
                   Prism::ItLocalVariableReadNode, Prism::StringNode, Prism::InterpolatedStringNode, Prism::EmbeddedStatementsNode, Prism::SymbolNode, Prism::IntegerNode, Prism::ParenthesesNode].freeze
    private_constant :VALUE_NODES

    # `ms.map(&:to_s).sort` か。ブロックは、値だけから決まる呼び出しを1つずつするだけ
    def sorted_later?(n)
      up = @parent[n]
      return false unless up.is_a?(Prism::CallNode) && n.equal?(up.receiver) && up.name == :map && up.arguments.nil?

      b = up.block
      pure = case b
             when Prism::BlockArgumentNode then b.expression.is_a?(Prism::SymbolNode) && %w[to_s to_sym size length].include?(b.expression.unescaped)
             when Prism::BlockNode then descendants(b).all? { |x| x.is_a?(Prism::CallNode) ? x.receiver && x.block.nil? && x.arguments.nil? && %i[to_s to_sym size length].include?(x.name) : VALUE_NODES.include?(x.class) }
             else false
             end
      pure && unordered_use?(up)
    end
  end
end
