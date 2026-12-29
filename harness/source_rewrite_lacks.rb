# frozen_string_literal: true

require_relative "core_methods"
require_relative "source_rewrite_error_fields"
require_relative "source_rewrite_respond"
require_relative "source_rewrite_send_names"

module SourceRewrite
  # 受け手が持たないメソッドの呼び出し（docs/decisions/2026-12-25-error-fields.md）。意味論は、ふつうのクラスのオブジェクトにないメソッドを
  # 呼ぶと対象外で止まり、どのクラスにもない名前の呼び出しは読めない。呼ぶ前に、クラスごとのメソッドの一覧（RespondPass）で調べ、
  # NoMethodError を起こす。
  #
  #   o.push(1)     (__sr_lacks_1(o, "hsup"); o.push(1))
  #   o.zork        __sr_lacks(o, "kroz")
  class LacksPass < RespondPass
    include Hoist

    LACKS = "#{PREFIX}lacks"
    # NoMethodError とその上のクラス
    RAISED = %i[NoMethodError NameError StandardError Exception].freeze
    # 例外の起こし方と見え方を変えるメソッド
    SHOWN = %i[initialize message to_s full_message detailed_message inspect exception new class backtrace set_backtrace cause == ===].freeze
    # rescue に書いてあれば、NoMethodError を受け取るクラス
    CAUGHT = %i[NoMethodError NameError StandardError].freeze
    # この書き方のあるファイルでは、名前がどこで定義されるかが文面から決まらない
    DYNAMIC = /\b(?:method_missing|OpenStruct|const_missing|eval|instance_eval|class_eval|module_eval|define_method|define_singleton_method|Forwardable|Delegator|SimpleDelegator|DelegateClass|BasicObject|refine|undef|undef_method|remove_method|require_relative|respond_to_missing\?)(?!\w)/n

    # ブロックがなければ、いつも Enumerator を返す組み込みのメソッド
    ENUMERATORS = %i[times upto downto each_with_index each_slice each_cons each_entry each_char each_byte each_line each_key each_value each_pair each_index reverse_each
                     map collect flat_map collect_concat select filter reject filter_map partition group_by].freeze

    # このファイルのメソッドにも組み込みのメソッドにもない名前の呼び出しを、NoMethodError を起こす文にしてよいか（CorePass も使う）
    def self.tells?(source) = new(source, Prism.parse(source).value, nil).tells?

    def tells?
      return false if code.match?(DYNAMIC) || code.match?(ADDING) || helpers_redefined? || renamed_kind?

      # 足した関数が起こす例外は、受け手・名前・引数を持たない。例外のクラスを開き直していれば、起こし方も変わる
      @nodes.of(Prism::DefNode, Prism::CallNode).none? { |n| n.is_a?(Prism::DefNode) && %i[class nil?].include?(n.name) || n.is_a?(Prism::DefNode) && SHOWN.include?(n.name) && RAISED.include?(enclosing(n, Prism::ClassNode, Prism::ModuleNode)&.name) || detail?(n) }
    end

    private

    def plan
      return if reverse_redefined? || !tells?

      @asks = []
      @names = nil
      calls = @nodes.grep(Prism::CallNode).select { |n| n.receiver && !@parent[n].is_a?(Prism::MatchWriteNode) && !heredocs_in?(n) && !sure_proc_call?(n) }
      @guards = {}
      # 内側から順に
      # 例外を受け取らないファイルでは、どこにもない名前だけを書き換える
      caught = code.match?(/\brescue\b|NoMethodError|NameError/n)
      calls.reverse_each { |n| unknown?(n) ? missing(n) : (lacking(n) if caught) }
      return if @guards.empty? && !@any && !@block_check

      prepend_definitions { "#{"def #{LACKS}(v, n); #{env_value}raise(NoMethodError, \"undefined method '\#{n.reverse}' for \#{#{kind_text("v")}}\"); end; " if @any}#{@guards.map { |ks, fn| "def #{fn}(v, n#{", b = nil" if own_to_proc?}); #{"#{LACKS}_block(b) if #{within_list(ks)}; " if own_to_proc? && @block_check}raise(NoMethodError, \"undefined method '\#{n.reverse}' for an instance of \#{v.class}\") if #{within_list(ks)}; end; " }.join}#{block_check_text}" }
    rescue GiveUp
      @edits.clear
    end

    # lambda・proc だけを入れた変数の `f.call(…)`。引数を一時変数に移すと、ProcPass が Proc の中身を追えなくなる
    def sure_proc_call?(n)
      return false unless n.name == :call && n.receiver.is_a?(Prism::LocalVariableReadNode) && !method_names.include?(:call)

      v = n.receiver.name
      sets = @nodes.select { |x| (x.class.name.include?("::LocalVariable") || x.class.name.include?("Parameter")) && !x.is_a?(Prism::LocalVariableReadNode) && x.respond_to?(:name) && x.name == v }
      sets.any? && sets.all? { |w| w.is_a?(Prism::LocalVariableWriteNode) && w.location.end_offset <= n.location.start_offset && whole_proc?(w.value) && !conditional?(w) }
    end

    # 途中の行で飛ばされずに、必ず代入するか
    def conditional?(w) = !@parent[w].is_a?(Prism::StatementsNode) || ![Prism::ProgramNode, Prism::DefNode].any? { |k| @parent[@parent[w]].is_a?(k) }

    def whole_proc?(v) = v.is_a?(Prism::LambdaNode) || v.is_a?(Prism::CallNode) && v.receiver.nil? && %i[lambda proc].include?(v.name) && v.block.is_a?(Prism::BlockNode) && !method_names.include?(v.name)

    # ENV にないメソッドの NoMethodError の文には、そのときのアドレスが出る
    def env_value = @nodes.grep(Prism::ConstantReadNode).any? { |n| env?(n) && !((c = @parent[n]).is_a?(Prism::CallNode) && c.receiver.equal?(n)) } ? "#{PREFIX}out_of_model(\"a method that ENV does not have\") if v.equal?(ENV); " : ""

    def env?(n) = n.is_a?(Prism::ConstantReadNode) && n.name == :ENV

    # 例外から、受け手・名前・引数を読みうるか（ErrorFieldsPass が書き換えて残ったもの）
    def detail?(n)
      return false unless n.is_a?(Prism::CallNode) && %i[receiver args key private_call? name].include?(n.name) && arguments(n).empty? && n.block.nil? && n.receiver
      return false if enclosing(n, Prism::DefNode)&.name&.start_with?("#{PREFIX}error_")
      return true if n.receiver.is_a?(Prism::GlobalVariableReadNode) && n.receiver.name == :$! || rescue_variable?(n.receiver)

      !method_names.include?(n.name) && (n.name != :name || !n.receiver.is_a?(Prism::ConstantReadNode) && !(n.receiver.is_a?(Prism::CallNode) && n.receiver.name == :class))
    end

    # （`include?` と書くと、クラスの上のモジュールを見る呼び出しと取り違える段がある）
    def within_list(ks) = "[#{ks.map { |k| k.to_s.inspect }.join(", ")}].index(v.class.to_s)"

    def requires? = @requires.nil? ? @requires = code.match?(/\brequire\b/n) : @requires

    # 固定した CRuby の組み込みのクラスにも、このファイルにもない名前か
    def unknown?(n)
      name = n.name.to_s
      return false if !name.match?(/\A[a-z_]\w*[?!=]?\z/) || name.start_with?(PREFIX) || requires? || computed_names?

      @known ||= SourceRewrite.core_names.merge(method_names.to_h { [_1.to_s, true] }, @nodes.grep(Prism::DefNode).to_h { [_1.name.to_s, true] })
      @symbols ||= @nodes.of(Prism::SymbolNode, Prism::StringNode).map(&:unescaped)
      !@known[name] && !@symbols.include?(name) && !@symbols.include?(name.delete_suffix("="))
    end

    # `attr_reader name`・`Struct.new(:a, name)` のように、計算した名前のメソッドを作るか
    def computed_names?
      return @computed_names unless @computed_names.nil?

      # `alias :"f#{n}" f`・`alias_method "f#{n}", :f`
      @computed_names = @nodes.grep(Prism::AliasMethodNode).any? { |n| !n.new_name.is_a?(Prism::SymbolNode) } || @nodes.grep(Prism::CallNode).any? do |n|
        # `C.send(:attr_reader, "fo" + "o")`
        next true if CoreSendPass::SENDS.include?(n.name) && defines_computed?(arguments(n))
        next true if n.name == :alias_method && !arguments(n)[0].then { |a| a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) }
        next false unless n.receiver.nil? && %i[attr attr_reader attr_writer attr_accessor].include?(n.name) || n.receiver.is_a?(Prism::ConstantReadNode) && { Struct: :new, Data: :define }[n.receiver.name] == n.name

        arguments(n).any? { |a| ![Prism::SymbolNode, Prism::StringNode, Prism::KeywordHashNode, Prism::TrueNode, Prism::FalseNode].any? { |k| a.is_a?(k) } }
      end
    end

    # 送る引数が、計算した名前のメソッドを作りうるか
    def defines_computed?(as)
      literal = ->(a) { a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) }
      return false if as.empty?
      # 送る名前も計算するなら、`:attr_reader` などをどこかに書いているか
      names = literal.(as[0]) ? [as[0]] : @nodes.of(Prism::SymbolNode, Prism::StringNode)
      return false if names.none? { |a| CoreSendPass::DEFINES.any? { |d| d.to_s == a.unescaped } }

      as.drop(1).any? { !literal.(_1) }
    end

    # `&(式)` の式は、メソッドがないことの例外より先に動く
    def still_block?(n) = quiet_block?(n.block) || read_only?(n.block.expression)

    def missing(n)
      return if n.safe_navigation? || env?(n.receiver) || !still_block?(n) || !(h = hoist(n) || read_all(n))

      checked_block?(n)
      if n.receiver.is_a?(Prism::SelfNode) && enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::ClassNode, Prism::ModuleNode).nil?
        # トップレベルの self は、メッセージでは main になる
        @edits[n] = -> { instance_exec(&h).then { |front, *| "(#{front}#{block_check(n)}raise(NoMethodError, \"undefined method '#{n.name}' for main\"))" } }
        return
      end
      @any = true
      @edits[n] = -> { instance_exec(&h).then { |front, r, _| "(#{front}#{block_check(n)}#{LACKS}(#{r}, \"#{n.name.to_s.reverse}\"))" } }
    end

    # hoist が扱わない、キーワードのある呼び出し。引数はだれも受け取らないので、書いた順に読むだけにする
    def read_all(n)
      *as, kh = arguments(n)
      return if n.safe_navigation? || !kh.is_a?(Prism::KeywordHashNode) || kh.elements.any? { |e| e.is_a?(Prism::AssocSplatNode) && e.value.nil? }
      return if as.any? { |a| a.is_a?(Prism::ForwardingArgumentsNode) || (a.is_a?(Prism::SplatNode) && a.expression.nil?) } || n.receiver.is_a?(Prism::SelfNode)

      v = temp
      lambda do
        front = as.map { |a| "#{temp} = #{a.is_a?(Prism::SplatNode) ? "[*#{text(a.expression)}]" : text(a)}; " }
        ["#{v} = #{text(n.receiver)}; #{front.join}#{temp} = #{hash_text(kh.elements)}; ", v, []]
      end
    end

    # `&x` の x が Proc にできない値なら、Ruby はメソッドを探す前に TypeError を起こす
    def block_check(n) = checked_block?(n) ? "#{LACKS}_block(#{text(n.block.expression)}); " : ""

    def checked_block?(n)
      e = n.block.is_a?(Prism::BlockArgumentNode) ? n.block.expression : nil
      return false if e.nil? || [Prism::NilNode, Prism::SymbolNode, Prism::LambdaNode].any? { e.is_a?(_1) }

      @block_check = true
    end

    def own_to_proc? = @nodes.grep(Prism::DefNode).any? { _1.name == :to_proc }

    # 自分の to_proc を持つ値は、ここでは読まない
    def block_check_text
      return "" unless @block_check

      other = own_to_proc? ? "#{PREFIX}out_of_model(\"& on a value of a file with its own to_proc\")" : "raise(TypeError, \"no implicit conversion of \#{v.class} into Proc\")"
      "def #{LACKS}_block(v); #{other} unless #{%w[NilClass Proc Symbol Hash Method].map { "v.is_a?(#{_1})" }.join(" || ")}; end; "
    end

    def lacking(n)
      return if computed_names?
      return unless guarded?(n) && n.receiver && !constant?(n.receiver) && !n.receiver.is_a?(Prism::ConstantReadNode) && !(n.receiver.is_a?(Prism::ConstantPathNode) && n.receiver.slice.start_with?("Enumerator::")) && !rescue_variable?(n.receiver)
      # 前の段が足した文面
      return if enclosing(n, Prism::DefNode)&.name&.start_with?(PREFIX) || arguments(n).any? { |a| a.is_a?(Prism::StringNode) && a.unescaped.b.include?(PREFIX) }

      name = n.name.to_s
      return if name.start_with?(PREFIX) || RespondNames::OBJECT.any? { _1.include?(name) } || top_names.include?(name)

      ks = plain_classes.reject { |k| (t = known_methods(k)).nil? || t.include?(name) }
      known = made(n.receiver)
      ks &= known if known
      return if ks.empty? || skipped?(n) || common?(n) || !still_block?(n)
      return unless (h = hoist(n))

      checked_block?(n)

      fn = @guards[ks] ||= "#{LACKS}_#{@guards.size + 1}"
      @edits[n] = -> { instance_exec(&h).then { |front, r, _| "(#{front}#{guard_text(fn, r, name, n)}; #{inner(n)})" } }
    end

    # 自分の to_proc を持つ値は、メソッドがあれば、本物の呼び出しが変換する
    def guard_text(fn, r, name, n)
      # `a&.f(&x)` の a が nil なら、x が Proc にできるかも見ない
      check = block_check(n)
      check = "(#{check.delete_suffix("; ")} unless #{r}.nil?); " if n.safe_navigation? && !check.empty?
      return "#{check}#{fn}(#{r}, \"#{name.reverse}\")" unless own_to_proc? && checked_block?(n)

      "#{fn}(#{r}, \"#{name.reverse}\", #{text(n.block.expression)})"
    end

    def common?(_) = false

    # クラス k の値が持つメソッドの名前。文面から決まらなければ nil
    def known_methods(k)
      (@known_methods ||= {}).fetch(k) do
        @known_methods[k] = begin
          t = table(k, false)
          (t.open + t.hidden).to_h { [_1, true] }
        rescue GiveUp
          nil
        end
      end
    end

    # 起きた例外を、このファイルが受け取りうる呼び出しだけを調べる。ふつうの呼び出しの読み方は変えない
    def skipped?(n)
      up = n
      while (up = @parent[up])
        case up
        when Prism::BeginNode then return false if rescues?(up) && within?(up.statements, n)
        when Prism::RescueModifierNode then return false if within?(up.expression, n)
        when Prism::BlockNode
          c = @parent[up]
          return false if c.is_a?(Prism::CallNode) && c.receiver.nil? && tops.any? { |d| d.is_a?(Prism::DefNode) && d.name == c.name && descendants(d).any? { |b| b.is_a?(Prism::BeginNode) && rescues?(b) } }
        # どこで呼ばれるかわからない。このファイルには rescue がある
        when Prism::LambdaNode then return false
        when Prism::ClassNode, Prism::ModuleNode then return true
        when Prism::DefNode then return !caught_defs.include?(up)
        end
      end
      true
    end

    def within?(at, n) = at && at.location.start_offset <= n.location.start_offset && n.location.end_offset <= at.location.end_offset

    def rescues?(b)
      r = b.rescue_clause
      while r
        return true if r.exceptions.empty? || r.exceptions.any? { |e| e.is_a?(Prism::ConstantReadNode) && CAUGHT.include?(e.name) }

        r = r.subsequent
      end
      false
    end

    # 例外を受け取る所から、名前だけで呼ぶトップレベルのメソッド
    def caught_defs
      @caught_defs ||= begin
        found = []
        all = tops.grep(Prism::DefNode)
        @caught_defs = found
        calls = @nodes.grep(Prism::CallNode).select { |n| n.receiver.nil? && all.any? { |d| d.name == n.name } }
        loop do
          more = calls.reject { |n| skipped?(n) }.flat_map { |n| all.select { |d| d.name == n.name } }.uniq - found
          break if more.empty?

          found.concat(more)
        end
        found
      end
    end

    # 文面からわかる、値のクラスの並び。リテラルなら空。わからなければ nil
    def made(v)
      case v
      # Method と Proc の値。`harness/ast.rb` が `o.method(:f).call(…)` をまとめて読む形も、そのまま残る
      when Prism::CallNode then return [] if %i[method instance_method to_proc proc lambda].include?(v.name) && !method_names.include?(v.name)
                                # ブロックのないくり返しの値は Enumerator。変数に入れると、`3.times.map(&g)` のような形で読めなくなる
                                return [] if v.receiver && v.block.nil? && ENUMERATORS.include?(v.name) && !method_names.include?(v.name)
                                v.name == :new && v.receiver.is_a?(Prism::ConstantReadNode) ? [v.receiver.name] : nil
      when Prism::ArrayNode, Prism::HashNode, Prism::InterpolatedStringNode then []
      when Prism::LocalVariableReadNode
        bs = bindings(v)
        bs && bs.all? { |b| b.is_a?(Prism::LocalVariableWriteNode) && !b.value.is_a?(Prism::LocalVariableReadNode) } ? bs.map { |b| made(b.value) }.then { |xs| xs.include?(nil) ? nil : xs.flatten.uniq } : nil
      else constant?(v) && !v.is_a?(Prism::SelfNode) ? [] : nil
      end
    end

    # このファイルのクラスと、`Object.new` の値の Object
    def plain_classes
      @plain_classes ||= begin
        read_file
        # 例外のオブジェクトの、message などのほかの呼び出しは調べない
        ks = spaces.keys.select { |k| spaces[k][0].is_a?(Prism::ClassNode) && !CORE_NAMES.include?(k) && (ups(k) & CORE_ERRORS).empty? }
        raise GiveUp if spaces.keys.any? { |k| CORE_NAMES.include?(k) && %i[Object Kernel Enumerable Comparable Struct Data].include?(k) }

        ks.concat(@nodes.grep(Prism::ConstantWriteNode).select { |n| record?(n.value) && top_write?(n) }.map(&:name).uniq)
        ks << :Object if @nodes.grep(Prism::CallNode).any? { |n| n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Object }
        ks
      end
    end
  end
  # そのままで読めるファイルに使うもの。数の演算の読み方を変えないように、計算や比較の演算子は調べない
  class FillLacksPass < LacksPass
    private

    def common?(n) = !n.name.match?(/\A\w/) && !%i[[] []= <<].include?(n.name)
  end
end
