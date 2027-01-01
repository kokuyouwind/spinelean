# frozen_string_literal: true

require "prism"

module SourceRewrite
  # `r.f(a, b)` の直前に、受け手と引数を見る文を入れるための道具。2度書けない受け手と引数は、書いた順に一時変数に入れる
  module Hoist
    private

    # [一時変数に入れる文, 受け手の文面, 引数の文面の並び] を作る手続き。順番を保てない形なら nil。作った後の `inner(n)` は、一時変数を使う
    def hoist(n)
      as = n.arguments&.arguments || []
      return -> { ["", inner(n.receiver), as.map { |a| shown(a, nil) }] } if [n.receiver, *as].all? { |a| plain?(a) }
      return nil if n.safe_navigation? && !as.all? { |a| plain?(a) }
      return nil if as.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) || (a.is_a?(Prism::SplatNode) && a.expression.nil?) }
      return nil if n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression && !plain?(n.block.expression)

      front = []
      # self に送る呼び出しは、private のメソッドも呼べる。受け手を変数に入れない
      kept = [(n.receiver if n.receiver.is_a?(Prism::SelfNode))].compact
      vars = ([n.receiver, *as] - kept).to_h do |a|
        node = a.is_a?(Prism::SplatNode) ? a.expression : a
        was = @edits[node]
        v = temp
        front << -> { (was ? instance_exec(&was) : inner(node)).then { |t| "#{v} = #{node.equal?(a) ? t : "[*#{t}]"}; " } }
        @edits[node] = -> { v }
        [a, v]
      end
      -> { [front.map { |f| instance_exec(&f) }.join, vars[n.receiver] || "self", as.map { |a| shown(a, vars[a]) }] }
    end

    def shown(a, var)
      case a
      when Prism::SplatNode then "*#{var || inner(a.expression)}"
      when Prism::KeywordHashNode then "{#{inner(a)}}"
      else var || inner(a)
      end
    end

    # 2度書いても同じもの。String や Array のリテラルは、書くたびに別のものになる
    def plain?(n)
      case n
      when Prism::SplatNode then n.expression && read_only?(n.expression) && !n.expression.is_a?(Prism::ArrayNode)
      when Prism::KeywordHashNode then n.elements.all? { |e| e.is_a?(Prism::AssocNode) && plain?(e.key) && plain?(e.value) }
      when Prism::ConstantReadNode then true
      when Prism::StringNode, Prism::ArrayNode, Prism::HashNode, Prism::ParenthesesNode then false
      else read_only?(n)
      end
    end

    # 例外が rescue に届きうる所か。トップレベルの、begin の外の文は、例外が起きればそこで終わる
    def guarded?(n) = !enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::BeginNode, Prism::RescueModifierNode).nil?

    # クラスが自分で定義した name・to_s・inspect があるか。message の中のクラスの書き方が、これで変わる
    def renamed_kind?
      @nodes.grep(Prism::DefNode).any? { |n| %i[name to_s inspect].include?(n.name) && (n.receiver || enclosing(n, Prism::SingletonClassNode, Prism::ClassNode, Prism::ModuleNode).is_a?(Prism::SingletonClassNode)) }
    end

    # `class B < BasicObject` の名前。下のクラスから順に。この値には、class も nil? もない
    def blank_kinds
      @blank_kinds ||= @nodes.grep(Prism::ClassNode).select { |n| n.is_a?(Prism::ClassNode) }.each_with_object([]) { |c, ks| ks.unshift(c.name) if c.superclass.respond_to?(:name) && (c.superclass.name == :BasicObject || ks.include?(c.superclass.name)) }
    end

    # 例外の message の、受け手の書き方
    def kind_text(v)
      # 定義する前のクラスの名前は NameError になる
      first = @nodes.of(Prism::RescueNode, Prism::RescueModifierNode).find { |n| n.is_a?(Prism::RescueNode) || n.is_a?(Prism::RescueModifierNode) }
      raise GiveUp if first && @nodes.grep(Prism::ClassNode).any? { |n| blank_kinds.include?(n.name) && n.location.start_offset > first.location.start_offset }

      # トップレベルの self（main）は、`Object` でなく `main` と書く
      return "\"#{described(v)}\"" if blank_kinds.empty? && (method_names.include?(:nil?) || @nodes.grep(Prism::SelfNode).any? { |n| enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).nil? })

      "(#{blank_kinds.map { |k| "#{v}.is_a?(#{k}) ? \"an instance of #{k}\" : " }.join}#{v}.nil? ? \"nil\" : #{v}.is_a?(TrueClass) ? \"true\" : #{v}.is_a?(FalseClass) ? \"false\" : %w[Class Module].index(#{v}.class.to_s) ? \"\#{#{v}.class.to_s == \"Class\" ? \"class\" : \"module\"} \#{#{v}}\" : \"an instance of \#{#{v}.class}\")"
    end
  end

  # 例外の `e.receiver`・`e.args`・`e.key`（docs/decisions/2026-12-25-error-fields.md）。例外を起こしうる呼び出しの直前に、受け手・名前・
  # 引数を控え、rescue の先頭で例外と組にして覚える。
  #
  #   begin; x.foo(1)                       begin; ($__sr_call = [x, "oof", [1]]; x.foo(1))
  #   rescue NoMethodError => e             rescue NoMethodError => e
  #     p e.receiver                          __sr_error_note(e); p __sr_error_receiver(e)
  #   end                                   end
  #
  # 控えたものがその例外を起こした呼び出しかどうかは、例外の message を控えた名前と受け手から作り直して確かめる。合わなければ対象外で止める。
  # 名前は逆さに書く（後の段が、文字列の中の send などを呼び出しと取り違えないように）
  class ErrorFieldsPass < Pass
    include Prelude
    include Hoist

    FIELDS = %i[receiver args key].freeze
    CALL = "$#{PREFIX}call"
    ERRORS = "$#{PREFIX}errors"
    # 起こし直した例外を、2度覚えないための印
    AGAIN = "$#{PREFIX}again"
    # どのオブジェクトにもある名前。NoMethodError にも FrozenError にもならない
    EVERYWHERE = %i[to_s inspect class == != ! nil? is_a? kind_of? instance_of? equal? object_id hash respond_to? frozen? itself === message full_message].freeze
    # BasicObject の値にもある名前
    ANYWHERE = %i[== != ! equal? message full_message].freeze
    SENDS = %i[send __send__ public_send].freeze
    # 受け手などを渡して作れる例外と、`new` に渡せる位置引数の数・キーワード
    MADE = { NameError: [2, %w[receiver]], NoMethodError: [4, %w[receiver]], KeyError: [1, %w[receiver key]], FrozenError: [1, %w[receiver]] }.freeze
    # 作った例外と、渡した名前・引数・受け手などを覚える表
    BUILT = "$#{PREFIX}built"

    # そのまま読むと、receiver などを読むところで止まるファイルか（harness/ast.rb の read_each_way）
    def self.better?(source) = source.b.match?(/\brescue\b/n) && source.b.match?(/\.(?:receiver|args|key|private_call\?)/n) && new(source, Prism.parse(source).value, nil).reads?

    def reads?
      reads = fields
      check
      reads.any?
    rescue GiveUp
      false
    end

    private

    def fields
      @built = @nodes.grep(Prism::CallNode).select { |n| made?(n) }
      @built = [] unless @built.any? { |n| (n.arguments&.arguments || []).then { |as| as.size > 1 || as.any?(Prism::KeywordHashNode) } }
      # 前の段が足した関数の中は、プログラムの読み方ではない
      found = @nodes.grep(Prism::CallNode).select { |n| field?(n) && !(@built.any? && enclosing(n, Prism::DefNode)&.name&.start_with?(PREFIX)) }
      # 位置の引数で渡した名前の `name` だけなら、harness/exception_names.rb が読む
      found.all? { _1.name == :name } && @built.none? { keywords?(_1) } ? [] : found
    end

    def plan
      reads = fields
      return if reads.empty?

      check
      @fields = reads.map(&:name).uniq
      build
      note(reads)
      prepend_definitions { definitions }
    rescue GiveUp
      @edits.clear
    end

    # 控えたものから答えを決められない形なら諦める
    def check
      raise GiveUp if renamed_kind? || @nodes.of(Prism::DefNode, Prism::CallNode, Prism::SuperNode).any? { |n| own_field?(n) || n.is_a?(Prism::SuperNode) && enclosing(n, Prism::DefNode)&.name == :method_missing }

      # `class Object; private :frozen?; end`。足す関数の中の呼び出しと、CRuby が例外の文を作るところも、断られて method_missing に行く
      raise GiveUp if @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |k| %w[Object Kernel BasicObject].include?(k.constant_path.slice) && descendants(k).any? { |n| n.is_a?(Prism::CallNode) && n.receiver.nil? && %i[private protected].include?(n.name) && n.arguments&.arguments.to_a.any? { |a| !a.is_a?(Prism::DefNode) } } }

      # `inspect` が値を変えると、message を作り直せない。BasicObject は、上のクラスに書いたものだけを扱う（BlankSlatePass と同じ）
      raise GiveUp if helpers_redefined? || reverse_redefined? || @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).any? { |n| basic_value?(n) } || @nodes.of(Prism::CallNode, Prism::DefNode).any? { |n| built?(n) || n.is_a?(Prism::DefNode) && n.name == :inspect && descendants(n).any? { |x| x.class.name.match?(/Variable\w*WriteNode\z/) } }

    end

    # `NoMethodError.new(m, name, args, private, receiver: r)` を、`new(m)` と、ほかの引数を覚える呼び出しに分ける
    def build
      return if @built.empty?
      # 名前で呼ぶ読み方は、覚えた値を見られない
      raise GiveUp if blank_kinds.any? || code.match?(/\b(?:detailed_message|full_message|Fiber|Thread|Marshal)\b/n) || @nodes.grep(Prism::SymbolNode).any? { |x| [*FIELDS, :private_call?, :name].include?(x.unescaped.to_sym) && names_a_call?(x) }

      @built.each do |n|
        as = (n.arguments&.arguments || []).dup
        raise GiveUp if n.block || heredocs_in?(n) || n.safe_navigation? || as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

        given = as.last.is_a?(Prism::KeywordHashNode) ? as.pop.elements : []
        most, keys = MADE.fetch(n.receiver.name)
        names = given.map { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && !e.value.is_a?(Prism::ImplicitNode) ? e.key.unescaped : raise(GiveUp) }
        raise GiveUp if as.size > most || names.uniq != names || (names - keys).any?

        @edits[n] = lambda do
          named = names.zip(given).to_h { |k, e| [k, "[#{text(e.value)}]"] }
          # 書いた順に値を作る
          parts = { "name" => as[1] && text(as[1]), "args" => as[2] && text(as[2]), "private" => as[3] && "(#{text(as[3])}) ? true : false", **named }.compact
          "#{PREFIX}error_made(#{n.receiver.name}.new(#{text(as[0]) if as[0]}), {#{parts.map { |k, v| "#{k}: #{v}" }.join(", ")}})"
        end
      end
    end

    # 名前 x を呼び出しに使いうるか。例外に渡す名前と引数、Hash のキーは、値として持つだけ
    def names_a_call?(x)
      up = @parent[x]
      return false if up.is_a?(Prism::AssocNode) || up.is_a?(Prism::AliasMethodNode)
      return true unless up.is_a?(Prism::ArgumentsNode)

      c = @parent[up]
      !(c.is_a?(Prism::CallNode) && (made?(c) || (c.receiver.nil? && %i[attr attr_reader attr_writer attr_accessor alias_method p puts print].include?(c.name))))
    end

    def made?(n) = n.is_a?(Prism::CallNode) && n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && MADE.key?(n.receiver.name)

    def note(reads)
      reads.each do |n|
        next built_name(n) if n.name == :name

        r = n.receiver
        # 例外を受け取った rescue の中なら、そこで控えたものを使う。外なら、同じ class と message の例外を探す
        at = own_rescue(n)
        @searched ||= at.nil?
        v = temp unless at || read_only?(r)
        @edits[n] = lambda do
          e = v || text(r)
          read = "#{PREFIX}error_#{n.name.to_s.delete_suffix("?")}(#{e}, #{at ? @notes[at] : "#{PREFIX}error_find(#{e})"})"
          # その名前のメソッドを持つ、例外でない値かもしれない
          read = "(#{e}.is_a?(Exception) ? #{read} : #{e}.#{n.name})" if elsewhere?(n.name) && !rescue_variable?(r) && !last_error?(r)
          "(#{"#{v} = (#{text(r)}); " if v}#{read})"
        end
      end
      # 内側から順に。外側の呼び出しは、内側の書き換えた文面を一時変数に入れる
      @nodes.reverse_each { |n| record(n) }
      # rescue ごとの、控えたものを入れる変数。@listed は、例外と組にして覚えるもの
      @notes = {}.compare_by_identity
      @listed = {}.compare_by_identity
      @nodes.each { |n| rescued(n) }
    end

    # 作った例外の `e.name`。ほかの例外のために `e.name` をこの場所に残す（harness/exception_names.rb は、足した関数の中を見ない）
    def built_name(n)
      e, h = temp, temp
      @edits[n] = -> { "(#{e} = (#{text(n.receiver)}); #{h} = #{PREFIX}error_named(#{e}); #{h}.nil? ? #{e}.name : #{h}[:name])" }
    end

    def keywords?(n) = n.arguments&.arguments.to_a.any?(Prism::KeywordHashNode)

    def basic_value?(n) = (n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)) && n.name == :BasicObject && !(@parent[n].is_a?(Prism::ClassNode) && n.equal?(@parent[n].superclass))

    # 例外のクラスが自分で定義した receiver など
    def own_field?(n)
      return false unless n.is_a?(Prism::DefNode) && FIELDS.include?(n.name) || n.is_a?(Prism::CallNode) && n.receiver.nil? && %i[attr attr_reader attr_accessor].include?(n.name) && (n.arguments&.arguments || []).any? { |a| a.respond_to?(:unescaped) && FIELDS.include?(a.unescaped.to_sym) }

      up = enclosing(n, Prism::ClassNode)&.superclass
      !up.nil? && up.slice.match?(/Error|Exception|Exit|Iteration|Interrupt/)
    end

    def field?(n)
      return false unless n.is_a?(Prism::CallNode) && (FIELDS.include?(n.name) || @built.any? && %i[private_call? name].include?(n.name)) && n.receiver && n.arguments.nil? && n.block.nil? && !n.safe_navigation?
      return !n.receiver.is_a?(Prism::SelfNode) && !n.receiver.is_a?(Prism::ConstantReadNode) && !(n.receiver.is_a?(Prism::CallNode) && n.receiver.name == :class) if n.name == :name

      rescue_variable?(n.receiver) || last_error?(n.receiver) || !elsewhere?(n.name) || (@built.any? && !n.receiver.is_a?(Prism::SelfNode))
    end

    # 読む例外を受け取った、いちばん内側の rescue
    def own_rescue(n, e = n.receiver)
      up = n
      while (up = enclosing(up, Prism::RescueNode, Prism::RescueModifierNode, Prism::DefNode))
        case up
        when Prism::DefNode then return nil
        when Prism::RescueNode
          next if up.statements.nil? || !inside?(up.statements, n)
          return up if last_error?(e) ? up.reference.nil? : up.reference.respond_to?(:name) && e.respond_to?(:name) && up.reference.name == e.name && !rewritten?(up, e.name)
          return nil if last_error?(e)
        when Prism::RescueModifierNode
          return up if last_error?(e) && inside?(up.rescue_expression, n)
        end
      end
    end

    def inside?(at, n) = at.location.start_offset <= n.location.start_offset && n.location.end_offset <= at.location.end_offset

    # rescue の中で、受け取った変数に別の値を入れるか
    def rewritten?(r, name) = descendants(r.statements).any? { |x| x.class.name.match?(/::\w*Variable\w*(?:Write|Target)Node\z/) && x.name == name }

    # 例外のほかにも、その名前のメソッドを持つ値がありうるか（Method の receiver も）
    def elsewhere?(name)
      method_names.include?(name) || @nodes.grep(Prism::CallNode).any? { |x| %i[method instance_method public_method singleton_method binding].include?(x.name) }
    end

    def last_error?(n) = n.is_a?(Prism::GlobalVariableReadNode) && n.name == :$!

    # `NameError.exception(msg, name, receiver: r)` のように、受け手などを渡して作る例外
    def built?(n)
      n.is_a?(Prism::CallNode) && n.name == :exception && n.receiver.is_a?(Prism::ConstantReadNode) && MADE.key?(n.receiver.name) && (n.arguments&.arguments || []).then { |as| as.size > 1 || as.any?(Prism::KeywordHashNode) }
    end

    # rescue の先頭
    def rescued(n)
      case n
      when Prism::RescueNode
        note = note_text(n, n.reference && target_name(n.reference), n.statements)
        if n.statements
          first = n.statements.body[0]
          before(first, "#{note}; ")
        else
          at = n.reference || n.exceptions.last
          raise GiveUp if at.nil? || n.then_keyword_loc

          was = @edits[at]
          @edits[at] = -> { "#{was ? instance_exec(&was) : inner(at)}; #{note}; nil" }
        end
      when Prism::RescueModifierNode
        e = n.rescue_expression
        was = @edits[e]
        note = note_text(n, nil, e)
        @edits[e] = -> { "(#{note}; #{was ? instance_exec(&was) : inner(e)})" }
      end
    end

    def before(n, front)
      was = @edits[n]
      @edits[n] = -> { "#{front}#{was ? instance_exec(&was) : inner(n)}" }
    end

    def target_name(t)
      raise GiveUp unless t.is_a?(Prism::LocalVariableTargetNode) || t.is_a?(Prism::InstanceVariableTargetNode) || t.is_a?(Prism::GlobalVariableTargetNode)

      t.name.to_s
    end

    def note_text(at, var, body)
      inside = body ? descendants(body) : []
      var ||= "$!" if inside.any? { |x| last_error?(x) }
      @listed[at] = true if var
      return "#{@notes[at] = temp} = #{PREFIX}error_note(#{var})" if var
      return "#{CALL} = nil#{"; #{AGAIN} = false" if @searched}" unless inside.any? { |x| x.is_a?(Prism::CallNode) && x.receiver.nil? && %i[raise fail].include?(x.name) && x.arguments.nil? }

      "#{@notes[at] = temp} = #{CALL}; #{CALL} = nil#{"; #{AGAIN} = false" if @searched}"
    end

    # --- 呼び出しの記録 ---

    def record(n)
      # 前の段が足した関数
      return if enclosing(n, Prism::DefNode)&.name&.start_with?(PREFIX)

      case n
      when Prism::CallNode
        return if @parent[n].is_a?(Prism::MatchWriteNode) || heredocs_in?(n) || !guarded?(n)
        return raising(n) if n.receiver.nil? && %i[raise fail].include?(n.name)

        n.receiver.nil? ? bare(n) : call(n)
      when Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode, Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode
        return unless guarded?(n)

        simple = n.receiver && read_only?(n.receiver)
        was = @edits[n]
        name = n.respond_to?(:write_name) ? n.write_name : :[]=
        @edits[n] = -> { "(#{CALL} = #{simple ? "[#{text(n.receiver)}, #{backward(name)}]" : "nil"}; #{was ? instance_exec(&was) : inner(n)})" }
      end
    end

    def backward(name) = "\"#{name.to_s.reverse}\""

    # 自分で起こす例外は、受け手を持たない
    def raising(n)
      a = n.arguments&.arguments&.first
      at = again(n)
      if made?(a) && @built.any? { |b| b.equal?(a) } && n.arguments.arguments.size == 2 && !n.block
        # `raise e, "文"` は、文だけを替えた写しを起こす
        m = n.arguments.arguments[1]
        raise GiveUp if m.is_a?(Prism::KeywordHashNode) || m.is_a?(Prism::SplatNode)

        @edits[n] = -> { "(#{CALL} = []; #{n.name}(#{PREFIX}error_over(#{text(a)}, #{a.receiver.name}.new(#{text(m)}))))" }
      elsif at
        # 受け取った例外を起こし直すと、受け手も元のまま
        @edits[n] = -> { "(#{CALL} = #{@notes[at] || "nil"}; #{"#{AGAIN} = true; " if @searched && @listed[at]}#{inner(n)})" }
      elsif a
        fresh = a.is_a?(Prism::ConstantReadNode) || a.is_a?(Prism::StringNode) || a.is_a?(Prism::InterpolatedStringNode) || (a.is_a?(Prism::CallNode) && a.name == :new && a.receiver.is_a?(Prism::ConstantReadNode))
        @edits[n] = -> { "(#{CALL} = #{fresh ? "[]" : "nil"}; #{inner(n)})" }
      end
    end

    # `raise`・`raise e` が起こし直す例外を受け取った rescue
    def again(n)
      as = n.arguments&.arguments || []
      return own_rescue(n, as[0]) if as.size == 1 && as[0].is_a?(Prism::LocalVariableReadNode)
      return nil unless as.empty?

      up = enclosing(n, Prism::RescueNode, Prism::RescueModifierNode, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)
      up if up.is_a?(Prism::RescueNode) && inside?(up.statements, n)
    end

    def bare(n)
      return if n.name.start_with?(PREFIX) || method_names.include?(n.name) || Object.private_method_defined?(n.name) || Object.method_defined?(n.name) || !(n.arguments&.arguments || []).all? { |a| read_only?(a) }

      @edits[n] = -> { "(#{CALL} = [self, #{backward(n.name)}, [#{(n.arguments&.arguments || []).map { |a| inner(a) }.join(", ")}]]; #{inner(n)})" }
    end

    def call(n)
      return if (blank_kinds.empty? ? EVERYWHERE : ANYWHERE).include?(n.name) || field?(n) || rescue_variable?(n.receiver)
      return if n.receiver.is_a?(Prism::ConstantReadNode) && (n.name == :new || CORE_NAMES.include?(n.receiver.name))

      as = n.arguments&.arguments || []
      sent = SENDS.include?(n.name)
      return if sent && as.empty?

      if (h = hoist(n))
        @edits[n] = lambda do
          front, r, shown = instance_exec(&h)
          name = sent ? "#{shown.shift}.to_s.reverse" : backward(n.name)
          "(#{front}#{CALL} = [#{environment?(n) ? ":#{PREFIX}env" : r}, #{name}, [#{shown.join(", ")}]]; #{inner(n)})"
        end
      elsif read_only?(n.receiver)
        # 引数は控えられない。受け手だけなら控えられる
        name = sent ? "nil" : backward(n.name)
        @edits[n] = -> { "(#{CALL} = [#{text(n.receiver)}, #{name}]; #{inner(n)})" }
      end
    end

    # ENV は値として扱えない。`e.key` と `e.message` に要る分だけ控える
    def environment?(n) = n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :ENV && n.name == :fetch

    # --- 足す関数 ---

    def definitions
      unknown = "#{PREFIX}out_of_model(\"receiver of an exception raised by an unknown call\")"
      out = "#{CALL} = nil; #{"#{ERRORS} = []; #{AGAIN} = false; " if @searched}" \
        "def #{PREFIX}error_note(e); a = #{CALL}; #{CALL} = nil; #{"#{ERRORS} << [e.class, e.message, a] unless #{AGAIN}; #{AGAIN} = false; " if @searched}a; end; " \
        "def #{PREFIX}error_call(e, a); #{unknown} if a.nil?; " \
        "unless a.empty?; m = e.message; " \
        "if e.is_a?(FrozenError); ok = m == \"can't modify frozen \#{a[0].class}: \#{a[0].inspect}\"; " \
        "elsif e.is_a?(KeyError); h = a[0]; " \
        "a = [h, a[1], a[2].reject { |k| h.key?(k) }] if a.size == 3 && a[1] == \"seulav_hctef\" && h.is_a?(Hash); " \
        "ok = a.size == 3 && (a[1] == \"hctef\" || a[1] == \"seulav_hctef\") && (h.is_a?(Hash) || :#{PREFIX}env == h) && !a[2].empty? && m == \"key not found: \#{a[2][0].inspect}\"; " \
        "elsif a[1].nil?; ok = false; " \
        "else; n = a[1].reverse; r = a[0]; k = #{kind_text("r")}; ok = [\"undefined method '\#{n}' for \#{k}\", \"private method '\#{n}' called for \#{k}\", \"protected method '\#{n}' called for \#{k}\", \"undefined local variable or method '\#{n}' for \#{k}\"].index(m); end; " \
        "#{unknown} unless ok; end; a; end; "
      if @built.any?
        # 意味論は、equal? を書くプログラムでだけ例外に番号をつける（harness/exception_identity.rb）
        out = "#{BUILT} = []; nil.equal?(#{BUILT}); def #{PREFIX}error_made(e, h); #{BUILT} << [e, h]; e; end; def #{PREFIX}error_given(e); x = #{BUILT}.find { |y| y[0].equal?(e) }; x.nil? ? nil : x[1]; end; #{out}"
        out << "def #{PREFIX}error_over(e, c); #{BUILT} << [c, #{PREFIX}error_given(e)]; c; end; "
        out << "def #{PREFIX}error_named(e); e.is_a?(NameError) ? #{PREFIX}error_given(e) : nil; end; " if @fields.include?(:name)
      end
      # 同じ class と message の例外が2つあれば、どちらかを決めない
      out << "def #{PREFIX}error_find(e); rs = #{ERRORS}.select { |x| x[0] == e.class && x[1] == e.message }; rs.size == 1 ? rs[0][2] : nil; end; " if @searched
      { receiver: ["NameError", "KeyError", "FrozenError"], args: ["NoMethodError"], key: ["KeyError"], private_call?: ["NoMethodError"] }.each do |name, owners|
        next unless @fields.include?(name)

        value = case name
                when :receiver then "raise(ArgumentError, \"no receiver is available\") if a.empty?; #{PREFIX}out_of_model(\"ENV as the receiver of an exception\") if :#{PREFIX}env == a[0]; a[0]"
                when :key then "raise(ArgumentError, \"no key is available\") if a.empty?; a[2][0]"
                when :private_call? then "#{PREFIX}out_of_model(\"private_call? of an exception\")"
                else "#{PREFIX}out_of_model(\"args of an exception\") if a.size < 3; a[2]"
                end
        lacks = "#{"#{PREFIX}out_of_model(\"key of an exception\") if e.class.to_s == \"NoMatchingPatternKeyError\"; " if name == :key && code.include?("NoMatchingPattern")}#{"raise(ArgumentError, \"wrong number of arguments (given 0, expected 1)\") if e.is_a?(Hash); " if name == :key}raise(NoMethodError, \"undefined method '#{name}' for \#{#{kind_text("e")}}\")"
        # 作ったときに渡した値
        if @built.any?
          given = case name
                  when :receiver, :key then "h.key?(:#{name}) ? h[:#{name}][0] : raise(ArgumentError, \"no #{name} is available\")"
                  when :private_call? then "h.key?(:private) ? h[:private] : false"
                  else "h[:args]"
                  end
          value = "h = #{PREFIX}error_given(e); return(#{given}) unless h.nil?; a = #{PREFIX}error_call(e, c); #{value}"
        else value = "a = #{PREFIX}error_call(e, c); #{value}"
        end
        out << "def #{PREFIX}error_#{name.to_s.delete_suffix("?")}(e, c); unless #{owners.map { |k| "e.is_a?(#{k})" }.join(" || ")}; #{lacks}; end; #{value}; end; "
      end
      out
    end
  end
end
