# frozen_string_literal: true

module SourceRewrite
  # 書き換えが足したクラスのオブジェクトを `p o` で表示するときの inspect。書かないと、足したクラスの名前が表示に出る
  # （docs/decisions/2026-12-25-hidden-mistakes.md）。
  #
  #   ivars が空なら     def inspect = "#<Object:0x0000000000000000>"（番地は、意味論が出す決まった文字列。Eval.lean の objAddrShown）
  #   そうでなければ     Object.new なら書かない（意味論の既定の表示）。ほかは def inspect = 意味論の対象外
  module AddressText
    # インスタンス変数を、クラスの外から足しうる書き方
    IVARS_ADDED = /\binstance_(?:variable_set|eval|exec)\b|\bdefine_method\b|\bdefine_singleton_method\b/n
    # `p` のほかの、inspect の文字列を値にする書き方。同じ文字列かを比べると、番地の違いが見える
    TEXT_ASKED = /\binspect\b|%[-+\d.<>\w{}]*p\b/n

    private

    def address_inspect(up, ivars:)
      undefined = @nodes.of(Prism::UndefNode, Prism::CallNode).any? { |n| undefine?(n) && n.slice.match?(/\binspect\b/) }
      raise GiveUp if @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |n| (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && n.unescaped == "inspect" && !undefine?(@parent[@parent[n]]) && !undefine?(@parent[n]) }
      return if up != :Object && (undefined || @nodes.grep(Prism::DefNode).any? { |n| n.name == :inspect })
      raise GiveUp if undefined && @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && %w[Object Kernel].include?(n.constant_path.slice) }

      # Object に足した inspect（トップレベルの def も）があれば、そちらが呼ばれる
      plain = up == :Object && !ivars && !code.match?(IVARS_ADDED) && !@src.match?(TEXT_ASKED)
      # `Object#inspect` のままでよい（docs/decisions/2026-12-28-object-methods.md）
      return if up == :Object && !plain && !undefined && @nodes.grep(Prism::DefNode).none? { |n| n.name == :inspect }

      " def inspect = #{plain ? "\"#<Object:0x0000000000000000>\"" : "#{PREFIX}out_of_model(\"inspect of an object with a class of its own\")"};"
    end

    def undefine?(n) = n.is_a?(Prism::UndefNode) || (n.is_a?(Prism::CallNode) && %i[undef_method remove_method].include?(n.name))
  end

  # 書き換えが足したクラスの名前が、`x.class` と、例外のメッセージに出ないようにする
  # （docs/decisions/2026-12-24-record-class-methods.md）。使う側は、名前を見せるほかの形（`ancestors` など）を先に断る。
  #
  #   x.class                               (K__sr_1 == (t = x.class) ? K : t)
  #   x.inspect                             x.inspect.gsub("K__sr_1", "K")
  #   e.message                             ((t = e.message).include?("K__sr_1") ? 意味論の対象外 : t)
  module HiddenClass
    # rescue した例外に聞いてよいもの。ほかは、メッセージに出たクラスの名前を見せうる
    CAUGHT = %i[message inspect class backtrace is_a? kind_of? instance_variable_set instance_variable_get].freeze

    # `&:class` を `{ |x| x.class }` にしてよいもの。ブロックに値を1つずつ渡す
    ONE_BY_ONE = %i[map collect group_by each sort_by min_by max_by uniq filter_map flat_map to_h sum count tally_by partition all? any? none? select filter reject find].freeze
    PAIRS = /with_index|with_object|each_pair|\Achunk_while\z|\Aslice_when\z|\Aeach_entry\z|\A(?:to_enum|enum_for)\z/

    private

    # hidden: 足したクラスの名前から、見せる名前。bare: そのうち、to_s が番地になるもの。
    # shown: 足したクラスの inspect に、その名前が出るか
    def hide_classes(hidden, bare = [], shown: true)
      caught = @nodes.grep(Prism::RescueNode).filter_map(&:reference)
      raise GiveUp unless caught.all?(Prism::LocalVariableTargetNode)
      # 自作の inspect・message は、文字列を返すとは限らない
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |n| (shown ? %i[inspect message class] : %i[message class]).include?(n.name) && !n.slice.include?(PREFIX) && !added?(n) }

      caught = caught.map(&:name).uniq
      @nodes.of(Prism::CallNode, Prism::BlockArgumentNode, Prism::SymbolNode, Prism::LocalVariableReadNode, Prism::GlobalVariableReadNode).each do |n|
        case n
        when Prism::CallNode
          asked_class(n, hidden) if n.name == :class && n.receiver && !class_name?(n.receiver) && !constant_value?(n.receiver)
          addressed(n, bare) if n.name == :to_s && bare.any? && n.receiver && arguments_none?(n) && !class_name?(n.receiver) && !constant_value?(n.receiver)
          next unless shown && n.name == :inspect && !n.receiver.nil? && !n.safe_navigation? && !constant_value?(n.receiver) || n.name == :message && exception?(n.receiver, caught)

          n.name == :message ? shown_message(n, hidden) : @edits[n] = -> { inner(n) + names_back(hidden).b }
        when Prism::BlockArgumentNode then asked_each(n, hidden, bare, shown) if n.expression.is_a?(Prism::SymbolNode)
        when Prism::SymbolNode
          raise GiveUp if n.unescaped == "class" && (up = @parent[@parent[n]]).is_a?(Prism::CallNode) && %i[send __send__ public_send method public_method].include?(up.name)
        when Prism::LocalVariableReadNode, Prism::GlobalVariableReadNode
          next if !exception?(n, caught) || (up = @parent[n]).is_a?(Prism::CallNode) && up.receiver.equal?(n) && CAUGHT.include?(up.name)
          next if noted?(n)
          raise GiveUp if shown

          # 同じ名前の変数に、例外でない値が入っていることもある
          @edits[n] = -> { "(#{inner(n)}.is_a?(Exception) && (#{hidden.keys.map { |c| "#{inner(n)}.to_s.include?(\"#{c}\")" }.join(" || ")}) ? #{PREFIX}out_of_model(\"an exception with the name of a class that the rewriting added\") : #{inner(n)})" }
        end
      end
    end

    # `xs.map(&:class)`
    def asked_each(n, hidden, bare, shown)
      name = n.expression.unescaped.to_sym
      return unless name == :class || (shown && name == :inspect) || (bare.any? && name == :to_s)

      c = @parent[n]
      raise GiveUp unless c.is_a?(Prism::CallNode) && c.block.equal?(n) && ONE_BY_ONE.include?(c.name) && c.arguments.nil? && c.receiver && !(c.receiver.is_a?(Prism::CallNode) && c.receiver.name.match?(PAIRS)) && !@edits[c]

      v = temp
      shown_text = case name
                   when :class then class_text("#{v}.class", hidden)
                   when :inspect then "#{v}.inspect#{names_back(hidden)}"
                   else address_text(v, bare)
                   end
      @edits[c] = -> { "#{text(c.receiver)}#{c.call_operator}#{c.name} { |#{v}| #{shown_text} }" }
    end

    def names_back(hidden) = hidden.sort_by { |c, _| -c.size }.map { |c, k| ".gsub(\"#{c}\", \"#{k}\")" }.join

    def arguments_none?(n) = n.arguments.nil? && n.block.nil? && !n.safe_navigation?

    def addressed(n, bare)
      bare = bare.select { |c| hidden_at?(c, n) }
      @edits[n] = -> { address_text(text(n.receiver), bare).b } if bare.any?
    end

    def address_text(x, bare)
      t = temp
      first, *more = bare
      "((#{t} = #{x}).is_a?(#{first})#{more.map { |c| " || #{t}.is_a?(#{c})" }.join} ? #{PREFIX}out_of_model(\"to_s with the address of an object\") : #{t}.to_s)"
    end

    def class_name?(n)
      n.is_a?(Prism::ConstantReadNode) && (CORE_NAMES.include?(n.name) || @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.name == n.name })
    end

    # 足したクラスの値にはならない、リテラル
    def constant_value?(n) = !n.is_a?(Prism::SelfNode) && constant?(n)

    def exception?(n, caught) = (n.is_a?(Prism::LocalVariableReadNode) && caught.include?(n.name) && rescue_variable?(n)) || (n.is_a?(Prism::GlobalVariableReadNode) && n.name == :$!)

    # `def o.f` のあるオブジェクトのエラーは、メッセージに番地が出る（`undefined method 'g' for #<K:0x…>`）
    def shown_message(n, hidden)
      t = temp
      @edits[n] = -> { "(#{hidden.keys.map { |c| "(#{t} = ".b + inner(n) + ").include?(\"#{c}\")".b }.first}#{hidden.keys.drop(1).map { |c| " || #{t}.include?(\"#{c}\")" }.join} ? #{PREFIX}out_of_model(\"a message with the address of an object\") : #{t})".b }
    end

    def asked_class(n, hidden)
      hidden = hidden.select { |c, _| hidden_at?(c, n) }
      return if hidden.empty?
      raise GiveUp if n.safe_navigation?

      @edits[n] = -> { class_text(inner(n), hidden).b }
    end

    # n が動くときに、足したクラス c の値がありうるか
    def hidden_at?(_c, _n) = true

    def class_text(x, hidden)
      t = temp
      first, *more = hidden.keys
      "(#{first} == (#{t} = #{x}) ? #{hidden[first]} : #{more.map { |c| "#{c} == #{t} ? #{hidden[c]} : " }.join}#{t})"
    end
  end
end
