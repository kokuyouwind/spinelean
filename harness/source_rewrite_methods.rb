# frozen_string_literal: true

module SourceRewrite
  # Method と UnboundMethod の値（docs/decisions/2026-12-24-instance-exec.md・2026-12-25-method-values.md）。
  #
  #   o.method(:f)  K.instance_method(:f)  method(:puts)  m.unbind.bind(o)  m.super_method  m.arity
  #
  # 意味論は Method の値を、必須の引数だけのメソッドを呼ぶ lambda としてだけ持つ。そこで、メソッドごとに値を作る `__sr_mN(o)` を
  # 置き、呼び方・持ち主・引数の並びをこのファイルの def から決めたオブジェクトを返す。どのクラスの f が見つかるかは、実行時に
  # 受け手のクラスで決める。組み込みのクラスのメソッドなら、同じ引数を渡して呼び、arity などは CRuby に聞いた答えを書く。
  class MethodPass < Pass
    include Prelude
    include MethodNames

    BOUND = "Method#{PREFIX}object"
    VALUE = "#{BOUND}_proc"
    MODULE = "Module#{PREFIX}object"
    UNBOUND = "Unbound#{PREFIX}object"
    NAME = /\A[a-z_]\w*[?!=]?\z/
    # 書くときに `o.f(…)` の形にしない名前
    UNARY = %i[+@ -@ ~ !].freeze
    BINARY = %i[+ - * / % ** == != < <= > >= <=> << >> & | ^ === =~ !~].freeze
    INDEX = %i[[] []=].freeze
    # 組み込みのメソッドの arity・owner・parameters を CRuby に聞く、受け手のクラス
    FACTS = [Integer, Float, Rational, Complex, String, Symbol, Array, Hash, Range, NilClass, TrueClass, FalseClass].freeze
    # 聞くために使う、クラスごとの値
    SAMPLES = FACTS.zip([1, 1.0, 1r, 1i, "", :a, [], {}, 1..2, nil, true, false]).to_h.freeze
    ASKED = { arity: ->(x) { x.arity.to_s }, parameters: ->(x) { x.parameters.inspect } }.freeze
    # `o[…]`・`o[…] = v` の、引数の数の [下限, 上限]
    INDEX_SIZES = { [Array, :[]] => [1, 2], [String, :[]] => [1, 2], [Symbol, :[]] => [1, 2], [Integer, :[]] => [1, 2], [Hash, :[]] => [1, 1],
                    [Array, :[]=] => [2, 3], [String, :[]=] => [2, 3], [Hash, :[]=] => [2, 2] }.freeze
    # レシーバなしで呼ぶ組み込みのメソッドと、[渡せる引数の数の下限, 上限（nil はいくつでも）, arity, parameters]
    KERNEL = { puts: [0, nil, -1, "[[:rest]]"], p: [0, nil, -1, "[[:rest]]"], print: [0, nil, -1, "[[:rest]]"], format: [0, nil, -1, "[[:rest]]"], sprintf: [0, nil, -1, "[[:rest]]"],
               Integer: [1, 2, -2, "[[:req, :arg], [:opt, :base], [:key, :exception]]"], Float: [1, 1, -2, "[[:req, :arg], [:key, :exception]]"], Rational: [1, 2, -1, "[[:rest]]"], Complex: [1, 2, -1, "[[:rest]]"],
               String: [1, 1, 1, "[[:req]]"], Array: [1, 1, 1, "[[:req]]"] }.freeze
    # 見つかるメソッドを変えるもの、Method の値かを問うもの
    HIDDEN = /\b(?:private|private_class_method|protected|undef|undef_method|remove_method|class_eval|module_eval|class_exec|BasicObject|prepend|refine|define_method|define_singleton_method|ObjectSpace)\b/n
    # harness/ast.rb がクラスをヒープに置くもの
    HEAP = /\b(?:freeze|frozen\?|compare_by_identity|instance_exec|instance_eval)|\bdef\s+(?:==|eql\?|hash)/n
    RESERVED = %i[method public_method instance_method bind bind_call unbind super_method respond_to? method_missing respond_to_missing? is_a?].freeze
    LOOKUPS = %i[method public_method instance_method].freeze
    # Method の値にならない書き方
    PLAIN = [Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::InterpolatedStringNode, Prism::SymbolNode, Prism::ArrayNode, Prism::HashNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode].freeze
    # Method と UnboundMethod だけが持つメソッド。別の名前にして、後の書き換えが諦めないようにする
    RENAMED = %i[super_method unbind bind bind_call original_name].freeze
    REST_SIZE = 6
    ATTRS = %i[attr_reader attr_accessor attr_writer].freeze
    # 中で要素を `==` や `eql?` で比べる組み込みのメソッド
    COMPARING = %i[include? member? index find_index rindex delete count uniq uniq! union difference intersection intersect? assoc rassoc key tally group_by to_h to_set].freeze
    SETS = %i[- & |].freeze
    COMPARISONS = %i[== != eql?].freeze

    private

    def plan
      sites = @nodes.grep(Prism::CallNode).select { |n| LOOKUPS.include?(n.name) && n.block.nil? && n.arguments&.arguments&.size == 1 && !n.safe_navigation? }
      return if sites.empty? || helpers_redefined? || code.match?(HIDDEN) || @nodes.grep(Prism::DefNode).any? { |d| (RESERVED.include?(d.name) || enclosing(d, Prism::BlockNode)) }
      # alias や attr_reader が付ける名前
      return if (method_names & RESERVED).any?
      return if @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && %w[Object Kernel Comparable Enumerable].include?(n.constant_path.slice) }
      # Method の値にキーワード引数を渡すのは、`m.call(1, k: 2)` の形だけを読む
      return if @nodes.grep(Prism::CallNode).any? { |n| %i[call bind_call [] yield].include?(n.name) && (h = keywords(n)) && !(n.name == :call && n.block.nil? && keyword_names(h)) }
      # 代わりのオブジェクトの parameters は、`lambda:` を受け取らない
      return if @nodes.grep(Prism::CallNode).any? { |n| n.name == :parameters && n.arguments }
      # `f(**h, &x)` の x を先に読むと、x の to_proc が h を書き換えられる。`K.singleton_class` は、owner が返す代わりのオブジェクトと比べられない
      return if @nodes.grep(Prism::CallNode).any? { |n| n.block.is_a?(Prism::BlockArgumentNode) && keywords(n)&.elements&.any?(Prism::AssocSplatNode) }
      return if code.include?("singleton_class") && code.match?(/\b(?:owner|receiver)\b/n)
      return if code.include?(":===") || @nodes.grep(Prism::WhenNode).any? { |w| w.conditions.any? { |c| !fixed_pattern?(c) } }
      return if sites.all? { |n| n.receiver.nil? && !KERNEL.key?(literal(n)) && plain?(tops[literal(n)]) } && !blocks? && !code.match?(/\.\s*(?:owner|receiver|unbind|super_method|original_name|source_location)\b/n)

      classes or return
      @made = {}
      @copies = []
      edits = sites.to_h { |n| [n, site(n)] }.compare_by_identity
      edits.each_key { |n| edits[n] ||= oom("a Method value that is not read") if candidate?(n) }
      return if edits.value?(nil) || !method_constants

      edits.each { |n, new| @edits[n] = -> { new.respond_to?(:call) ? instance_exec(&new) : new } }
      @nodes.each { |n| guard(n) }
      @nodes.each { |n| shown(n) } if shows?
      guard_messages([BOUND, UNBOUND])
      front, after = @made.values.partition { |_, _, k| k.nil? }
      ms, cs = after.group_by { |_, _, k| k }, @copies.group_by(&:first)
      ms.each_key do |k|
        c = @nodes.of(Prism::ClassNode, Prism::ModuleNode).find { |x| (x.is_a?(Prism::ClassNode) || x.is_a?(Prism::ModuleNode)) && x.name == k }
        was = @edits[c]
        @edits[c] = lambda do
          copies = (cs[k] || []).map { |_, name, d| "; #{one_line(text(d)).sub(/\Adef(\s+)self\s*\.\s*\w+[?!]?/n) { "def self.#{name}" }}" }.join
          (was ? instance_exec(&was) : inner(c)).sub(/end\z/n) { "#{copies}; end" }.b + "; #{ms[k].map { _2 }.join(" ")}".b
        end
      end
      prepend_definitions { "#{prelude} #{front.map { _2 }.join(" ")}" }
    end

    # 必須の引数だけの def か（`method(:f)` を、意味論が lambda として読む）
    def plain?(d) = d.nil? || d.parameters.nil? || (ps = d.parameters).compact_child_nodes.size == ps.requireds.size && ps.requireds.all?(Prism::RequiredParameterNode)

    # `x.is_a?(Method)`・`when Method` の Method を、置いたクラスにする。ほかの使い方があれば nil。`m.class` が返す Method は、クラスの値のまま
    def method_constants
      @nodes.grep(Prism::ConstantReadNode).select { |n| %i[Method UnboundMethod].include?(n.name) }.each do |n|
        up = @parent[n]
        call = up.is_a?(Prism::ArgumentsNode) ? @parent[up] : up
        if call.is_a?(Prism::CallNode) && %i[== != equal? p puts].include?(call.name)
          @edits[n] = -> { module_value("UnboundMethod", "UnboundMethod") } if n.name == :UnboundMethod
          next
        end
        return nil unless up.is_a?(Prism::WhenNode) || (call.is_a?(Prism::CallNode) && (n.equal?(call.receiver) ? call.name == :=== : %i[is_a? kind_of? instance_of?].include?(call.name)))

        @edits[n] = -> { n.name == :Method ? BOUND : UNBOUND }
      end
    end

    # `when m` の m が Method でないと分かるもの
    def fixed_pattern?(c) = constant?(c) || c.is_a?(Prism::ConstantReadNode) || c.is_a?(Prism::RangeNode) || c.is_a?(Prism::RegularExpressionNode)

    # SendPass が候補の名前ごとに置いた `(:__sr_arm; o.method(:f))` か
    def candidate?(n) = (up = @parent[n]).is_a?(Prism::StatementsNode) && up.body.size == 2 && up.body[0].is_a?(Prism::SymbolNode) && up.body[0].slice == SendPass::ARM

    def literal(n) = (a = n.arguments.arguments[0]).is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) ? a.unescaped.to_sym : nil

    # 同じ本体で先に定義したメソッド old につけた、alias の名前。d は old の def か :reader など
    Alias = Struct.new(:d, :old)

    # このファイルのクラスの、名前 => [上のクラスの名前, { メソッド名 => def か :reader か Alias }, { クラスの関数の名前 => def }, 取り込むモジュールの名前]。
    # メソッドの見つかり方をここで決められないものがあれば nil
    def classes
      ks = @nodes.grep(Prism::ClassNode)
      mixins = @nodes.grep(Prism::CallNode).select { |n| n.receiver.nil? && %i[include extend].include?(n.name) }
      return unless mixins.all? { |n| mixin?(n) }
      return unless ks.all? { |k| k.constant_path.is_a?(Prism::ConstantReadNode) && @parent[@parent[k]].equal?(@root) } && ks.map(&:name).uniq.size == ks.size

      @classes = (ks + @nodes.grep(Prism::ModuleNode)).to_h do |k|
        ds = @nodes.grep(Prism::DefNode).select { |d| enclosing(d, Prism::ClassNode, Prism::ModuleNode).equal?(k) }
        own, cls = ds.reject { |d| enclosing(d, Prism::DefNode) }.partition { |d| d.receiver.nil? && !singleton_def?(d) }
        up = k.is_a?(Prism::ClassNode) ? k.superclass : nil
        members = readers(k).merge(own.to_h { [_1.name, _1] })
        members.merge!(aliases(k, members, own))
        mods = mixins.select { |n| enclosing(n, Prism::ClassNode).equal?(k) }.reduce([]) { |ms, n| n.arguments.arguments.map(&:name) + ms }
        [k.name, [up.is_a?(Prism::ConstantReadNode) ? up.name : up && :"?", members, cls.to_h { [_1.name, _1] }, mods]]
      end
    end

    # クラスの本体に直接書いた、このファイルのモジュールの include か。モジュールの中の include は読まない
    def mixin?(n)
      k = @parent[@parent[n]]
      n.name == :include && k.is_a?(Prism::ClassNode) && n.block.nil? && !n.arguments.nil? && n.arguments.arguments.all? { |a| a.is_a?(Prism::ConstantReadNode) && @nodes.grep(Prism::ModuleNode).any? { |m| m.name == a.name } }
    end

    # クラスの本体の alias のうち、先に1度だけ定義した同じクラスのメソッドにつけるもの
    def aliases(k, members, own)
      (k.body.is_a?(Prism::StatementsNode) ? k.body.body : []).each_with_object({}) do |n, out|
        new, old = alias_names(n)
        d = members[old]
        next if d.nil? || members.key?(new) || out.key?(new) || own.count { |x| x.name == old } > 1 || (d.is_a?(Prism::DefNode) && d.location.start_offset > n.location.start_offset)

        out[new] = Alias.new(d, old)
      end
    end

    def alias_names(n)
      pair = n.is_a?(Prism::AliasMethodNode) ? [n.new_name, n.old_name] : n.is_a?(Prism::CallNode) && n.name == :alias_method && n.receiver.nil? ? n.arguments&.arguments || [] : []
      pair.size == 2 && pair.all?(Prism::SymbolNode) ? pair.map { |x| x.unescaped.to_sym } : nil
    end

    # クラスの本体の attr_reader・attr_accessor・attr_writer が作るメソッド（def はないので :reader か :writer）
    def readers(k)
      calls = (k.body.is_a?(Prism::StatementsNode) ? k.body.body : []).select { |c| c.is_a?(Prism::CallNode) && c.receiver.nil? && ATTRS.include?(c.name) }
      calls.each_with_object({}) do |c, out|
        (c.arguments&.arguments || []).grep(Prism::SymbolNode).each do |a|
          out[a.unescaped.to_sym] = :reader unless c.name == :attr_writer
          out[:"#{a.unescaped}="] = :writer unless c.name == :attr_reader
        end
      end
    end

    def ancestors(k)
      out = []
      while k && @classes[k] && !out.include?(k)
        out << k
        k = @classes[k][0]
      end
      out
    end

    # クラス・モジュール k のインスタンスのメソッドを探す順
    def order(k)
      @order ||= {}
      @order[k] ||= begin
        rest = @classes[k][0] && @classes[@classes[k][0]] ? order(@classes[k][0]) : []
        [k, *(@classes[k][3] - rest), *rest]
      end
    end

    # k のインスタンスの f を定義するクラスかモジュール
    def definer(k, f) = order(k).find { |c| @classes[c][1].key?(f) }

    # クラスかモジュール k の f の次に見つかる f の持ち主。受け手のクラスによって違うなら :several
    def next_definer(k, f)
      nexts = @classes.keys.select { |c| order(c).include?(k) && class?(c) }.map { |c| o = order(c); o.drop(o.index(k) + 1).find { |x| @classes[x][1].key?(f) } }.uniq
      nexts.size <= 1 ? nexts[0] : :several
    end

    # alias で作るメソッドのうち、上の表にないもの
    def aliased
      @aliased ||= @nodes.filter_map do |n|
        a = n.is_a?(Prism::AliasMethodNode) ? n.new_name : (n.arguments&.arguments&.first if n.is_a?(Prism::CallNode) && n.name == :alias_method)
        name = a.unescaped.to_sym if a.respond_to?(:unescaped)
        name unless @classes[enclosing(n, Prism::ClassNode, Prism::ModuleNode)&.name]&.at(1)&.fetch(name, nil).is_a?(Alias)
      end
    end

    def class?(k) = @nodes.grep(Prism::ClassNode).any? { |x| x.name == k }

    # 上のクラスがどれもこのファイルにあるか
    def closed?(k) = @classes[ancestors(k).last][0].nil? && !CORE_NAMES.include?(ancestors(k).last)

    def tops = @tops ||= @root.statements.body.grep(Prism::DefNode).select { _1.receiver.nil? }.to_h { [_1.name, _1] }

    def site(n)
      f = literal(n)
      return if f.nil? || !(f.match?(NAME) || operator?(f) || KERNEL.key?(f)) || aliased.include?(f)
      return unbound(n, f) if n.name == :instance_method
      return bare(n, f) if n.receiver.nil?

      r = n.receiver
      return class_function(r.name, f) || no_function(r.name, f) if r.is_a?(Prism::ConstantReadNode) && @classes.key?(r.name)
      return if f == :new || heredocs_in?(n)

      v = temp
      body = found(v, f, n)
      -> { "(#{v} = (#{text(r)}); #{body})" }
    end

    # n が動くときに定義がすんでいるクラス。メソッドの中の n は、定義でない最初の文より前では動かない
    def defined_at(n)
      from = n.location.start_offset
      from = [from, first_run].max if enclosing(n, Prism::DefNode)
      @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |x| (x.is_a?(Prism::ClassNode) || x.is_a?(Prism::ModuleNode)) && x.location.start_offset < from }.map(&:name)
    end

    # トップレベルの、定義でない最初の文の位置
    def first_run
      @first_run ||= (@root.statements.body.find { |x| [Prism::ClassNode, Prism::ModuleNode, Prism::DefNode].none? { |k| x.is_a?(k) } } || @root).location.then { |l| l.start_offset.zero? ? l.end_offset : l.start_offset }
    end

    # v のクラスで見つかる f の Method
    def found(v, f, n)
      ready = defined_at(n)
      # メソッドの中では、後で定義するクラスのオブジェクトも来うる。クラスがまだないかもしれないので、定数でなく名前で比べる
      later = enclosing(n, Prism::DefNode) ? @classes.keys - ready : []
      raise GiveUp if later.any? { |k| @classes[k][2].key?(f) }

      # 見つかるメソッドが、上のクラスと違うクラス
      owners = ready.select { |k| class?(k) && (d = definer(k, f)) && (up = @classes[k][0]; !@classes.key?(up) || definer(up, f) != d) }.sort_by { |k| -ancestors(k).size }
      own = later.select { |k| class?(k) && definer(k, f) }.map { |k| "\"\#{#{v}.class}\" == \"#{k}\" ? #{maker(definer(k, f), f)}(#{v}) : " }.join
      own += owners.map { |k| "#{v}.is_a?(#{k}) ? #{maker(definer(k, f), f)}(#{v}) : " }.join
      holders = ready.select { |k| ancestors(k).any? { |c| @classes[c][2].key?(f) } }
      own += "#{holders.map { |k| "#{v} == #{k} ? #{class_function(k, f)} : " }.join}" if holders.any?
      "#{own}#{operator?(f) ? has_operator(v, f, n) : !CoreMethods::OBJECT.include?(f.to_s) && own_objects(v, n).any? ? "(!(#{own_objects(v, n).join(" || ")}) && #{has_text(v, f)})" : has_text(v, f)} ? #{builtin(f)}(#{v}) : #{missing(f, v)}"
    end

    # f を持たない受け手 v。トップレベルの def と Kernel の関数は、どのオブジェクトも private のメソッドとして持つ
    def missing(f, v)
      return oom("Object#method of a private method") if tops.key?(f) || DispatchPass::PRIVATE.include?(f)

      "raise(NameError, \"undefined method '#{f}' for class '\#{#{PREFIX}holder_of(#{v})}'\")"
    end

    def operator?(f) = UNARY.include?(f) || BINARY.include?(f) || INDEX.include?(f)

    # f の値を作る文面。演算子を定義するクラスがあるファイルの OperatorPass は、`:+` があると書き換えを諦める
    def symbol(f) = operator?(f) && @nodes.grep(Prism::DefNode).any? { |d| d.name == f } ? "#{f.to_s.dump}.to_sym" : ":#{f}"

    # 受け手 o の f を引数 as で呼ぶ文面
    def send_text(o, f, as)
      return "(#{o} #{f} #{as[0]})" if BINARY.include?(f)
      return f == :! ? "(!#{o})" : "#{o}.#{f}" if UNARY.include?(f)
      return "#{o}[#{as.join(", ")}]" if f == :[]
      # 代入の式にすると、値がメソッドの返した値でなく、代入した値になる
      return "#{o}.[]=(#{[as.size == 2 ? sent_index(as[0]) : as[0], *as.drop(1)].join(", ")})" if f == :[]=

      "#{o}.#{f}(#{as.join(", ")})"
    end

    # 意味論に値がないモジュールとクラス（Kernel・`#<Class:A>`・UnboundMethod）の代わりに置く、表示だけできる値。同じ名前なら同じ値
    def module_value(shown, name)
      (@modules ||= {})[shown] ||= ["Module#{PREFIX}#{@modules.size}", "#{MODULE}.new(#{shown.dump}, #{name ? name.dump : "nil"})"]
      @modules[shown][0]
    end

    def singleton_value(k) = module_value("#<Class:#{k}>", nil)

    # 組み込みのメソッドの持ち主
    def owner_value(x) = x.is_a?(Class) ? "(#{SendPass::ARM}; #{x.name})" : module_value(x.name, x.name)

    # 後の書き換えは、`arity` などの名前が文面にあると諦める。文字列の中の名前も同じ
    WORDS = { "arity" => "parameter count", "parameters" => "parameter list", "owner" => "defining module", "super_method" => "super method", "unbind" => "detaching", "bind" => "attaching", "bind_call" => "attaching",
              "instance_method" => "unbound method", "source_location" => "source position" }.freeze

    def oom(why) = "#{PREFIX}out_of_model(\"#{why.gsub(/(?<!\w)(?:#{WORDS.keys.join("|")})(?!\w)/, WORDS)}\")"

    # レシーバのない `method(:f)`
    def bare(n, f)
      # ブロックの中の self が替わる
      return if code.match?(/\binstance_(?:exec|eval)\b/n) && enclosing(n, Prism::BlockNode, Prism::LambdaNode)

      c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)
      d = enclosing(n, Prism::DefNode)
      if c
        return unless d && d.receiver.nil? && !singleton_def?(d) && c.is_a?(Prism::ClassNode)
        return "(#{v = temp} = self; #{found(v, f, n)})" if @classes.any? { |_, (_, own, _, _)| own.key?(f) }
      end
      return "#{top(f)}()" if tops.key?(f)

      "#{kernel(f)}()" if KERNEL.key?(f) && @nodes.grep(Prism::DefNode).none? { |x| x.name == f }
    end

    # key の Method を作る def の名前。k があれば、クラス k の定義の後に置く
    def made(key, k = nil)
      @made[key] ||= [temp, nil, k]
      return @made[key][0] if @made[key][1]

      @made[key][1] = ""
      @made[key][1] = yield(@made[key][0])
      @made[key][0]
    end

    # 上のクラスに f がないときの super_method。トップレベルの def は、どのクラスから見ても上の Object にある
    def nothing_above(f) = tops.key?(f) ? oom("Method#super_method of a method that a top-level def also has") : "nil"

    def top(f)
      # Method は、作ったときの定義を覚えている
      raise GiveUp if @root.statements.body.count { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? && d.name == f } > 1

      made([:top, f]) { |m| "def #{m}(); #{bound("nil", f, "Object", tops[f], Object.method_defined?(f) || Object.private_method_defined?(f) ? oom("Method#super_method of a top-level method") : "nil") { |as, b| "#{f}(#{as_list(as, b)})" }}; end;" }
    end

    def kernel(f)
      min, max, arity, ps = KERNEL[f]
      call = max ? arms(min, max - min, false, "") { |as, _| "#{f}(#{as})" } : "#{f}(*a)"
      made([:kernel, f]) { |m| "def #{m}(); #{value("nil", f, owner_value(Kernel), arity, ps, "->(a#{", b" if blocks?}) { #{call} }", "nil", nil, nil, id: "\"Kernel##{f}\"", shown: "#<Method: Object(Kernel)#{Kernel.instance_method(f).inspect[/#\w+\(.*/]}".dump, at: Kernel.instance_method(f).source_location.inspect)}; end;" }
    end

    # 組み込みの値のメソッド f の Method。意味論が読めないメソッドは、呼んだときに対象外で止まる
    def builtin(f)
      return "#{PREFIX}no_method" if f.match?(/\w=\z/)
      return "#{PREFIX}no_method" if !%i[equal? class].include?(f) && f.match?(SendPass::REFLECTIVE)

      made([:builtin, f]) do |m|
        # キーワード引数のある def と同じ名前を `*a` で呼ぶ文面があると、KeywordPass が諦める
        mixed = @nodes.grep(Prism::DefNode).any? { |d| d.name == f && d.parameters && (d.parameters.keywords.any? || d.parameters.keyword_rest) }
        run = mixed && FACTS.none? { |k| k.public_method_defined?(f) } ? oom("Method#call of a method outside this file") : "(#{SendPass::ARM}; #{operator?(f) ? native(f) : fixed_size(f) ? arms(fixed_size(f), 0, false, "") { |as, _| "o.#{f}(#{as})" } : "o.#{f}(*a)"})"
        body = blocks? ? "->(a, b) { #{operator?(f) ? run : "#{"b ? (#{SendPass::ARM}; o.#{f}(*a, &b)) : " unless mixed}#{run}"} }" : "->(a) { #{run} }"
        owner = fact(f, :owner) { |k| owner_value(k.instance_method(f).owner) }
        facts = [owner, *ASKED.map { |of, show| fact(f, of) { |k| show.(k.instance_method(f)) } }]
        shown = core_subclass? ? oom("Method#inspect of a builtin method") : fact(f, :inspect) { |k| SAMPLES[k].method(f).inspect.dump }
        unbound = fact(f, :inspect) { |k| k.instance_method(f).inspect.dump }
        at = fact(f, "source_location") { |k| k.instance_method(f).source_location.inspect }
        above = fact(f, :super_method) { |k| SAMPLES[k].method(f).super_method.nil? ? nothing_above(f) : oom("Method#super_method of a builtin method") }
        with = fixed_size(f) ? "->(a, h) { (a = a + [h]; #{run}) }" : nil
        "def #{m}(o); #{value("o", f, *facts, body, fixed_builtin(f), above, rebind(f), id: fact(f, :==) { |k| definition(k, f).dump }, shown:, unbound:, with:, at:)}; end;"
      end
    end

    # 組み込みの `K.instance_method(f)`
    def builtin_unbound(k, f)
      x = Object.const_get(k)
      return unless x.is_a?(Module) && (x.public_method_defined?(f) || x.private_method_defined?(f))

      make = builtin(f)
      return if make == "#{PREFIX}no_method"

      x = x.instance_method(f)
      made([:unbound, k, f]) do |m|
        facts = [owner_value(x.owner), *ASKED.map { |_, show| show.(x) }]
        bind = "->(o) { o.is_a?(#{x.owner}) ? #{x.owner == Object.const_get(k) || x.owner.is_a?(Class) ? "#{make}(o)" : oom("UnboundMethod#bind of a method of a module")} : raise(TypeError, \"bind argument must be an instance of #{x.owner}\") }"
        "def #{m}(); #{value("nil", f, *facts, "nil", "nil", oom("Method#super_method of a builtin method"), bind, id: definition(Object.const_get(k), f).dump, unbound: x.inspect.dump, at: x.source_location.inspect)}.#{PREFIX}its_unbind; end;"
      end
    end

    # 組み込みのクラス k の f の定義を区別する名前。別名どうし（map と collect）は同じになる
    def definition(k, f)
      x = k.instance_method(f)
      x.owner.instance_methods(false).sort.find { |g| x.owner.instance_method(g) == x }.then { |g| "#{x.owner}##{g || f}" }
    end

    # 組み込みの値のメソッドを、ほかの受け手につける lambda の文面。持ち主が同じクラスの値だけにつける
    def rebind(f)
      groups = FACTS.select { |k| k.public_method_defined?(f) }.group_by { |k| k.instance_method(f).owner }
      by_class(groups) do |owner, ks|
        other = owner.is_a?(Class) ? "x.is_a?(#{owner}) ? #{oom("UnboundMethod#bind to an object of a subclass")} : raise(TypeError, \"bind argument must be an instance of #{owner}\")" : oom("UnboundMethod#bind of a method of a module")
        "(#{SendPass::ARM}; ->(x) { #{ks.map { |k| "x.is_a?(#{k})" }.join(" || ")} ? #{builtin(f)}(x) : #{other} })"
      end + oom("Method#unbind of a builtin method")
    end

    # 組み込みのメソッド f の引数の数。どのクラスでも1つに決まらなければ nil
    def fixed_size(f)
      sizes = FACTS.select { |k| k.public_method_defined?(f) }.map { |k| k.instance_method(f).arity }.uniq
      sizes[0] if sizes.size == 1 && !sizes[0].negative?
    end

    # `m.to_proc` した値に、引数の名前を聞くことがあるか
    def names_asked?
      return @names_asked unless @names_asked.nil?

      asks = @nodes.grep(Prism::CallNode).select { |n| n.name == :parameters && !made_here?(n.receiver) }
      flows = @nodes.grep(Prism::CallNode).select { |n| n.name == :to_proc && n.receiver && !((up = @parent[n]).is_a?(Prism::CallNode) && up.receiver.equal?(n) && %i[call arity lambda?].include?(up.name)) }
      @names_asked = used?("parameters") && flows.any? && (asks.any? || code.match?(/:parameters|&:/n))
    end

    # e が、`o.method(:f)` を返すだけの def の呼び出しか
    def made_here?(e)
      return false unless e.is_a?(Prism::CallNode) && e.receiver.nil?

      ds = @nodes.grep(Prism::DefNode).select { _1.name == e.name }
      ds.size == 1 && (b = ds[0].body).is_a?(Prism::StatementsNode) && ds[0].receiver.nil? && method_only?(b.body.last) && descendants(b).none?(Prism::ReturnNode)
    end

    def method_only?(e)
      case e
      when Prism::IfNode then [e.statements, e.subsequent].all? { |x| x = x.statements if x.is_a?(Prism::ElseNode); x.is_a?(Prism::StatementsNode) && method_only?(x.body.last) }
      when Prism::CallNode then e.name == :method && !e.receiver.nil?
      when Prism::IntegerNode, Prism::NilNode then true
      end
    end

    # f の `to_proc` の値。代わりの lambda は引数の名前が違うので、`parameters` を聞くファイルでは作らない
    def fixed_builtin(f)
      return "nil" if fixed_size(f).nil? || blocks? || names_asked?

      as = Array.new(fixed_size(f)) { "x#{_1}" }
      "->(#{as.join(", ")}) { (#{SendPass::ARM}; #{operator?(f) ? send_text("o", f, as) : "o.#{f}(#{as.join(", ")})"}) }"
    end

    # 組み込みのクラスの f を CRuby に聞き、答えが同じクラスをまとめて、受け手 o のクラスで選ぶ文面
    def fact(f, of)
      groups = FACTS.select { |k| k.public_method_defined?(f) }.group_by { |k| yield(k) }
      by_class(groups) { |answer| "(#{SendPass::ARM}; #{answer})" } + oom("Method##{of} of a builtin method")
    end

    # v が、メソッドの全部がこのファイルに書いてあるクラスのオブジェクトか（f を持つクラスは、先に選んである）
    def own_objects(v, n) = defined_at(n).select { |k| class?(k) && closed?(k) }.map { |k| "#{v}.is_a?(#{k})" }

    # v が演算子 f を持つか
    def has_operator(v, f, n)
      has, lacks = [*FACTS, Proc].partition { |k| k.public_method_defined?(f) }.map { |ks| ks.map { |k| "#{v}.is_a?(#{k})" }.join(" || ") }
      lacks = [lacks, *own_objects(v, n)].reject(&:empty?).join(" || ")
      # 演算子を定義するクラスがあるファイルに `:+` を置くと、OperatorPass が諦める
      if defs?(f)
        return "(#{has} || (!(#{lacks}) && #{oom("an operator of an object of another class")}))"
      end

      "(#{has} || #{"!(#{lacks}) && " unless lacks.empty?}#{v}.respond_to?(:#{f}))"
    end

    def by_class(groups) = groups.map { |key, ks| "#{ks.map { |k| "o.is_a?(#{k})" }.join(" || ")} ? #{yield(key, ks)} : " }.join

    # 組み込みの値の演算子 f を、引数の配列 a で呼ぶ文面
    def native(f)
      if INDEX.include?(f)
        by_class(INDEX_SIZES.filter_map { |(k, g), sizes| [sizes, k] if g == f }.group_by(&:first).transform_values { |xs| xs.map(&:last) }) { |(min, max), _| arms(min, max - min, false, "") { |as, _| send_text("o", f, as.split(", ")) } } +
          (f == :[] ? "o.is_a?(Proc) ? o.call(*a) : " : "") + oom("Method#call of an index method")
      else
        n = UNARY.include?(f) ? 0 : 1
        arms(n, 0, false, "") { |as, _| send_text("o", f, [as]) }
      end
    end

    # クラス k が定義する f の、受け手 o の Method
    def maker(k, f)
      made([k, f], k) do |m|
        d = @classes[k][1][f]
        alone = @classes.keys.none? { |c| (o = order(c)).include?(k) && o.any? { |x| x != k && @classes[x][1].key?(f) } }
        up = next_definer(k, f)
        above = if up == :several || d.is_a?(Alias) then oom("Method#super_method of a method of a module or an alias")
                elsif up then "#{maker(up, f)}(o)#{".#{PREFIX}above" if shows?}"
                else @classes.keys.all? { |c| !order(c).include?(k) || closed?(c) } && !CoreMethods::OBJECT.include?(f.to_s) ? nothing_above(f) : oom("Method#super_method of a method of a builtin class")
                end
        "def #{m}(o); #{bound("o", f, k, d, above) { |as, b| own_call(k, f, d, alone, as, b) }}; end;"
      end
    end

    # クラス k が定義する f を、受け手 o で呼ぶ文面
    def own_call(k, f, d, alone, as, b)
      return "(o.#{f} #{as})" if d == :writer
      unless alone
        call = ->(xs) { "(#{SendPass::ARM}; #{k}.instance_method(#{PREFIX}own = :#{f}).bind_call(#{as_list("o", xs, b)}))" }
        return call.(as) unless as == "*a"

        # この形の呼び出しには `*a` を書けないので、引数の数で分ける
        return "(#{(0..REST_SIZE).map { |n| "a.size == #{n} ? #{call.(Array.new(n) { "a[#{_1}]" }.join(", "))} : " }.join}#{oom("more than #{REST_SIZE} arguments")})"
      end
      return "o.send(:#{f}, #{as})" if f.match?(/\w=\z/)

      operator?(f) ? send_text("o", f, as.split(", ")) : "o.#{f}(#{as_list(as, b)})"
    end

    # クラス k の関数 f の Method。above があれば、その上のクラスの f を、k を self にして呼ぶもの（super_method）
    def class_function(k, f, above = nil)
      up = above || ancestors(k).find { |c| @classes[c][2].key?(f) } or return
      d = @classes[up][2][f]
      made([:function, k, f, up], k) do |m|
        copy = above && temp
        @copies << [k, copy, d] if copy
        higher = ancestors(up).drop(1).find { |c| @classes[c][2].key?(f) }
        next_one = higher ? copied(k, f, higher) : closed?(up) && !Class.method_defined?(f) && !Class.private_method_defined?(f) ? nothing_above(f) : oom("Method#super_method of a method of Class")
        "def #{m}(); #{bound(class?(k) ? k : oom("Method#receiver of a module"), f, [k, up], d, next_one) { |as, b| "#{k}.#{copy || f}(#{as_list(as, b)})" }}; end;"
      end.then { "#{_1}()" }
    end

    # クラス k に関数 f がない `K.method(:f)`
    def no_function(k, f)
      return oom("Method of a method of Class") if !class?(k) || !closed?(k) || Module.method_defined?(f) || Class.method_defined?(f) || Module.private_method_defined?(f) || tops.key?(f)

      "raise(NameError, \"undefined method '#{f}' for class '#<Class:#{k}>'\")"
    end

    # クラス k から見た、上のクラス up の関数 f。up の def を、別の名前で k に写して呼ぶ
    def copied(k, f, up)
      d = @classes[up][2][f]
      return oom("Method#super_method of this class method") if !class?(k) || singleton_scope?(d) || descendants(d).any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) || (x.is_a?(Prism::DefNode) && !x.equal?(d)) } || constants_in?(up)

      class_function(k, f, up)
    end

    # `class << self` の中の def か
    def singleton_scope?(d) = !d.receiver.is_a?(Prism::SelfNode)

    # クラス k の本体に、定数の代入があるか（写した先で、同じ名前が別の定数を指しうる）
    def constants_in?(k) = @nodes.grep(Prism::ConstantWriteNode).any? { |x| enclosing(x, Prism::ClassNode)&.name == k }

    def unbound(n, f)
      r = n.receiver
      return unless r.is_a?(Prism::ConstantReadNode)
      # `o.f` と書くので、このファイルが同じ名前のメソッドを定義していれば、そちらへ届きうる
      return if CORE_NAMES.include?(r.name) && !@classes.key?(r.name) && @nodes.grep(Prism::DefNode).any? { |d| d.name == f }
      return builtin_unbound(r.name, f)&.then { "#{_1}()" } if (CORE_NAMES.include?(r.name) || %i[Kernel Comparable Enumerable Object Numeric].include?(r.name)) && !@classes.key?(r.name)

      return unless @classes.key?(r.name)

      k = definer(r.name, f)
      if k.nil?
        return if !closed?(r.name) || CoreMethods::OBJECT.include?(f.to_s) || tops.key?(f) || DispatchPass::PRIVATE.include?(f) || !defined_at(n).include?(r.name)

        return "raise(NameError, \"undefined method '#{f}' for #{class?(r.name) ? "class" : "module"} '#{r.name}'\")"
      end
      "#{maker(k, f)}(nil).#{PREFIX}its_unbind"
    end

    # def d を呼ぶ Method の値。block は、引数の文面と、渡すブロックの文面から、呼び出しの文面を作る
    # owner は、クラスの名前（Symbol）か、クラスの関数なら [受け手, 定義したクラス]
    def bound(recv, f, owner, d, up = "nil", &call)
      original = d.is_a?(Alias) ? d.old : f
      d = d.d if d.is_a?(Alias)
      ps = d.parameters unless d.is_a?(Symbol)
      keys = ps ? ps.keywords : []
      needed = keys.grep(Prism::RequiredKeywordParameterNode).map(&:name)
      return oom("Method of a method with these parameters") if ps && (ps.keyword_rest.is_a?(Prism::ForwardingParameterNode) || ps.keyword_rest.is_a?(Prism::NoKeywordsParameterNode))

      open = keys.any? || (ps && ps.keyword_rest.is_a?(Prism::KeywordRestParameterNode))
      min = ps ? ps.requireds.size + ps.posts.size : d == :writer ? 1 : 0
      opt = ps ? ps.optionals.size : 0
      rest = ps && ps.rest
      call = ->(as, b, *ks) { keyword_error(ps, needed, ks) || "(#{SendPass::ARM}; #{yield([as, *ks.map { |k| "#{k}: h[:#{k}]" }].reject(&:empty?).join(", "), b)})" } if open
      body = ->(b) { arms(min, opt, rest, b, needed, &call) }
      va = blocks? ? "->(a, b) { b ? #{body["&b"]} : #{body[""]} }" : "->(a) { #{body[""]} }"
      args = Array.new(min) { "x#{_1}" }.join(", ")
      # `to_proc` した値にブロックを渡して呼ぶと、渡らない
      fixed = opt.zero? && !rest && !blocks? && !open && !(min.positive? && names_asked?) ? "->(#{args}) { #{call.call(args, "")} }" : "nil"
      bind = owner.is_a?(Symbol) ? "->(x) { x.is_a?(#{owner}) ? #{@made[[owner, f]][0]}(x) : #{class?(owner) ? "raise(TypeError, \"bind argument must be an instance of #{owner}\")" : oom("bind of a method of a module to an object without it")} }" : nil
      # キーワードを受け取らないメソッドには、Hash にして最後の引数で渡る
      with = open ? keyword_sets.map { |ks| "h.keys == [#{ks.map { ":#{_1}" }.join(", ")}] ? #{arms(min, opt, rest, "", needed) { |as, b| call.(as, b, *ks) }} : " }.join + oom("these keyword arguments") : "(a = a + [h]; #{body.("")})"
      value(recv, f, owner.is_a?(Array) ? singleton_value(owner[1]) : owner.is_a?(Symbol) && !class?(owner) ? module_value(owner.to_s, owner.to_s) : owner, arity(min, opt, rest, needed.any?, open), d == :writer ? "[[:req]]" : list(ps), va, fixed, up, bind, id: (owner.is_a?(Symbol) ? "#{owner}##{original}" : "#{[recv, *owner].join("/")}##{original}").dump, original:, with: "->(a, h) { #{with} }", **(shows? || used?("source_location") ? place(recv, f, original, owner, d, ps) : {}))
    end

    # `inspect` と `source_location` の文面
    def place(recv, f, original, owner, d, ps)
      line = line_of(d, original, owner)
      return {} if line.nil?

      at = "[#{PREFIX}file, #{line}]"
      told = "#{f}#{"(#{original})" if f != original}(#{shown_parameters(d, ps)}) "
      tail = "\"#{told}\" + #{PREFIX}file + \":#{line}>\""
      return { at: } if told.match?(/[^\x20-\x7e]|(?<!\w)(?:#{WORDS.keys.join("|")})(?!\w)/)

      # クラスの関数は [受け手, 定義したクラス]
      if owner.is_a?(Array)
        k, up = owner
        { at:, shown: "\"#<Method: #{k == up ? k : "#{k}(#{up})"}.\" + #{tail}", unbound: "\"#<UnboundMethod: #<Class:#{up}>#\" + #{tail}" }
      else
        shown = if recv == "nil" then "\"#<Method: #{owner}#\" + #{tail}"
                else "\"#<Method: \" + (\"\#{o.class}\" == \"#{owner}\" ? \"\" : \"\#{o.class}(\") + \"#{owner}\" + (\"\#{o.class}\" == \"#{owner}\" ? \"#\" : \")#\") + #{tail}"
                end
        { at:, shown:, unbound: "\"#<UnboundMethod: #{owner}#\" + #{tail}" }
      end
    end

    # 引数の並びを、Method#inspect と同じに書く。`...` のまとめ方が細かいので、同じ引数のメソッドを作って CRuby に聞く
    def shown_parameters(d, ps)
      return d == :writer ? "_" : "" if ps.nil?

      name = ->(x) { x.name.to_s.start_with?(PREFIX) ? "" : x.name.to_s }
      # 分割代入の引数につける名前。ほかの引数と重ならないようにする
      made = "_"
      made += "_" while d.is_a?(Prism::DefNode) && d.parameters.slice.b.include?(made)
      required = ->(xs) { xs.each_with_index.map { |x, i| x.is_a?(Prism::MultiTargetNode) ? "(#{made}#{i}#{xs.size}, *)" : x.name.to_s } }
      out = required.(ps.requireds) + ps.optionals.map { "#{_1.name} = nil" }
      out << "*#{name.(ps.rest)}" if ps.rest.is_a?(Prism::RestParameterNode)
      out += required.(ps.posts) + ps.keywords.map { _1.is_a?(Prism::RequiredKeywordParameterNode) ? "#{_1.name}:" : "#{_1.name}: nil" }
      out << "**#{name.(ps.keyword_rest)}" if ps.keyword_rest.is_a?(Prism::KeywordRestParameterNode)
      out << "&#{name.(ps.block)}" if ps.block.is_a?(Prism::BlockParameterNode)
      made = Module.new.tap { _1.module_eval("def shown(#{out.join(", ")}) = nil") }
      made.instance_method(:shown).inspect[/#shown\((.*)\) /, 1]
    end

    # 定義 d の行。前の段は行の数を変えないが、文を動かすことはあるので、元のソースの同じ名前の定義と行が全部そろうときだけ答える
    def line_of(d, name, owner)
      return if @counter.original.nil?

      @was ||= descendants(Prism.parse(@counter.original).value)
      if d.is_a?(Symbol)
        k = @nodes.grep(Prism::ClassNode).find { |c| c.name == owner } or return
        calls = [@nodes.select { |c| enclosing(c, Prism::ClassNode).equal?(k) }, @was].map { |ns| ns.select { |c| attribute?(c, name) }.map { |c| c.location.start_line } }
        return calls[0].size == 1 && calls[1].include?(calls[0][0]) ? calls[0][0] : nil
      end
      now, was = [@nodes, @was].map { |ns| ns.select { |x| x.is_a?(Prism::DefNode) && x.name == d.name }.map { |x| x.location.start_line } }
      d.location.start_line if now == was
    end

    # `attr_reader :x` などが、名前 name のメソッドを作るか
    def attribute?(c, name)
      c.is_a?(Prism::CallNode) && c.receiver.nil? && ATTRS.include?(c.name) && c.location.start_line == c.location.end_line &&
        (c.arguments&.arguments || []).grep(Prism::SymbolNode).any? { |a| name.end_with?("=") ? c.name != :attr_reader && "#{a.unescaped}=" == name.to_s : c.name != :attr_writer && a.unescaped == name.to_s }
    end

    # CRuby の Method#arity と同じ数え方。必須のキーワードは、まとめて必須の引数1つに数える
    def arity(min, opt, rest, needed, open)
      least = needed ? min + 1 : min
      !rest && least == min + opt + (open ? 1 : 0) ? least : -least - 1
    end

    def as_list(*parts) = parts.reject(&:empty?).join(", ")

    # キーワード ks を渡した呼び出しが ArgumentError になるなら、その文面
    def keyword_error(ps, needed, ks)
      ks = ks.map(&:to_sym)
      missing, unknown = needed - ks, ps.keyword_rest ? [] : ks - ps.keywords.map(&:name)
      kind, names = missing.any? ? ["missing", missing] : ["unknown", unknown]
      "raise(ArgumentError, \"#{kind} keyword#{"s" if names.size > 1}: #{names.map { ":#{_1}" }.join(", ")}\")" if names.any?
    end

    # 引数の配列 a の大きさで分けた呼び出し。needed は必須のキーワードの名前（数が違うときのメッセージに出る）
    def arms(min, opt, rest, b, needed = [])
      expected = rest ? "#{min}+" : opt.zero? ? min : "#{min}..#{min + opt}"
      also = "; required keyword#{"s" if needed.size > 1}: #{needed.join(", ")}" if needed.any?
      wrong = "raise(ArgumentError, \"wrong number of arguments (given \#{a.size}, expected #{expected}#{also})\")"
      return "(a.size < #{min} ? #{wrong} : #{yield("*a", b)})" if rest

      cases = (min..min + opt).map { |n| "a.size == #{n} ? #{yield(Array.new(n) { |i| "a[#{i}]" }.join(", "), b)} : " }.join
      "(#{cases}#{wrong})"
    end

    def list(ps)
      return "[]" if ps.nil?
      return oom("Method#parameters of a method with ...") if ps.keyword_rest.is_a?(Prism::ForwardingParameterNode)

      required = ->(xs) { xs.map { |x| x.is_a?(Prism::MultiTargetNode) ? "[:req]" : "[:req, :#{x.name}]" } }
      # 前の段は、名前のない `*`・`&` に名前を付けることがある
      known = ->(x) { x.name unless x.name.to_s.start_with?(PREFIX) }
      out = required.(ps.requireds) + ps.optionals.map { "[:opt, :#{_1.name}]" }
      out << "[:rest, :#{known.(ps.rest) || "*"}]" if ps.rest.is_a?(Prism::RestParameterNode)
      out += required.(ps.posts)
      needed, others = ps.keywords.partition { _1.is_a?(Prism::RequiredKeywordParameterNode) }
      out += needed.map { "[:keyreq, :#{_1.name}]" } + others.map { "[:key, :#{_1.name}]" }
      out << "[:keyrest, :#{known.(ps.keyword_rest) || "**"}]" if ps.keyword_rest.is_a?(Prism::KeywordRestParameterNode)
      out << "[:nokey]" if ps.keyword_rest.is_a?(Prism::NoKeywordsParameterNode)
      out << "[:block, :#{known.(ps.block) || "&"}]" if ps.block.is_a?(Prism::BlockParameterNode)
      "[#{out.join(", ")}]"
    end

    # id は、メソッドの定義を区別する文字列の文面（別名は同じになる）。receiver が "nil" なら main のメソッド
    def value(recv, f, owner, arity, params, body, fixed, up, bind, id:, shown: nil, unbound: nil, with: nil, original: f, at: nil)
      # このファイルが問わない事実は置かない
      facts = { "receiver" => recv == "nil" ? oom("Method#receiver of main") : recv, "owner" => owner, "arity" => arity, "parameters" => params, "super_method" => up || "nil",
                "unbind" => bind || "->(x) { #{oom("UnboundMethod#bind of this method")} }" }.to_h { |m, v| [m, used?(m) && v] }
      facts["original_name"] = used?("original_name") && symbol(original)
      facts["inspect"] = shows? && (shown || oom("Method#inspect"))
      facts["UnboundMethod#inspect"] = shows? && (unbound || oom("UnboundMethod#inspect"))
      facts["=="] = compares? && id
      facts["same receiver"] = compares? && ({ "nil" => "true", "o" => "o" }[recv] || ":function")
      facts["source_location"] = used?("source_location") && (at || oom("Method#source_location"))
      facts = facts.values.map { |v| v ? "->() { #{v} }" : "nil" }
      "#{BOUND}.new(#{symbol(f)}, #{body}, #{fixed}, #{facts.join(", ")}#{", #{with || "nil"}" if keyword_sets.any?})"
    end

    # 名前 m を含む文字列の文面。後の書き換えが諦めないように、m の途中で切ってつなぐ
    def split_name(words, m) = words.sub(m, "#{m[0]}\0#{m[1..]}").split("\0").map(&:dump).join(" + ")

    # 組のキーにして重なりを除く形（`h[m] ||= m`）か。Method は受け手と名前が同じなら同じキーになる
    def dedup?(n)
      k = n.arguments&.arguments.to_a
      k.size == 1 && PLAIN.none? { k[0].is_a?(_1) } && k[0].slice == n.value.slice
    end

    # Method の値を `==` などで比べうるファイルか
    def compares? = @compares ||= @nodes.grep(Prism::IndexOrWriteNode).any? { dedup?(_1) } || @nodes.of(Prism::CallNode, Prism::AssocNode).any? { |n| (n.is_a?(Prism::CallNode) && ((n.receiver && COMPARING.include?(n.name)) || ((COMPARISONS + SETS).include?(n.name) && operands?(n)))) || (n.is_a?(Prism::AssocNode) && !PLAIN.include?(n.key.class) && !n.key.is_a?(Prism::InterpolatedSymbolNode)) }

    # 演算子か to_s を定義するクラスがあるファイルか。`eql?` や `equal?` を足すと、OperatorPass が諦める
    def operators? = @operators ||= @nodes.grep(Prism::DefNode).any? { |d| (operator?(d.name) || d.name == :to_s) }

    # 演算子の両側が、Method の値でありうるか
    def operands?(n)
      r = n.receiver
      as = n.arguments&.arguments || []
      r && n.block.nil? && value?(r) && !n.safe_navigation? && as.size == 1 && value?(as[0]) && !as[0].is_a?(Prism::SplatNode) && [r, as[0]].none? { |x| PLAIN.include?(x.class) } && !heredocs_in?(n)
    end

    # Method の値を文字列にしうるファイルか
    def shows? = @shows ||= code.match?(/\b(?:inspect|to_s|p|pp|puts|print|format|sprintf)\b|#\{/n)

    # このファイルに名前 m が出てくるか。`instance_method`・`super_method` は中で unbind を使う
    def used?(m) = (m == "unbind" && (used?("instance_method") || used?("super_method"))) || code.match?(/(?<!\w)#{Regexp.escape(m)}(?!\w)/n)

    # Method の値をブロックつきで呼ぶところがあるか
    def blocks?
      return @blocks unless @blocks.nil?

      @blocks = @nodes.grep(Prism::CallNode).any? { |n| %i[call bind_call [] === yield].include?(n.name) && n.block }
    end

    # ds がブロックに渡す値の数（1 か 2。決まらなければ 0）
    def yielded(ds)
      return 0 if ds.any? { |d| d.parameters&.block }

      ys = ds.flat_map { |d| descendants(d).grep(Prism::YieldNode) }.map { |y| (y.arguments&.arguments || []).then { |as| as.any?(Prism::SplatNode) ? 0 : as.size } }.uniq
      ys.size == 1 && ys[0] <= 2 ? ys[0] : 0
    end

    def defs?(name) = @nodes.grep(Prism::DefNode).any? { |d| d.name == name }

    # `x.m` の x が Method か UnboundMethod だけで、名前を替えてよいか
    def renamed?(m)
      return true if RENAMED.include?(m)
      return false unless %i[arity parameters owner source_location].include?(m)

      (@renamed ||= {}).fetch(m) do
        procs = m != :owner && (@nodes.of(Prism::LambdaNode, Prism::BlockParameterNode, Prism::CallNode).any? { |n| n.is_a?(Prism::LambdaNode) || n.is_a?(Prism::BlockParameterNode) || (n.is_a?(Prism::CallNode) && %i[proc lambda to_proc curry >> << default_proc].include?(n.name)) } || code.match?(/\bProc\b/n))
        @renamed[m] = !procs && !defs?(m) && @nodes.grep(Prism::SymbolNode).none? { |n| n.unescaped.delete_suffix("=") == m.to_s }
      end
    end

    def own_name(m) = renamed?(m.to_sym) ? "#{PREFIX}its_#{m}" : m

    def keywords(n) = n.arguments&.arguments&.grep(Prism::KeywordHashNode)&.first

    # `k: 1, j: 2` の名前。`**h` などがあれば nil
    def keyword_names(h) = h.elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) } ? h.elements.map { _1.key.unescaped } : nil

    # このファイルの `.call(…, k: 1)` が渡す、名前の並び
    def keyword_sets = @keyword_sets ||= @nodes.grep(Prism::CallNode).select { |n| n.name == :call && keywords(n) }.map { |n| keyword_names(keywords(n)) }.uniq

    # 組み込みの値のクラスを継承するクラスがあるか（inspect が `SB(String)#upcase` になる）
    def core_subclass? = @nodes.grep(Prism::ClassNode).any? { |k| k.superclass && FACTS.map(&:name).include?(k.superclass.slice) }

    # Method の値でありうる受け手か
    def value?(r) = !(r.is_a?(Prism::SelfNode) || r.is_a?(Prism::ConstantReadNode) || r.class.name.match?(/String|Array|Hash|Global|MatchLast/))

    # `m[x]`・`m.class`・`m.to_proc`・`&m` は、Method の値かを実行時に見る
    def guard(n)
      return hand(n, enclosing(n, Prism::DefNode)&.name) if n.is_a?(Prism::SuperNode)
      return unless n.is_a?(Prism::CallNode)

      r = n.receiver
      if renamed?(n.name) && r && !heredocs_in?(n)
        hand(n, n.name)
        t = temp if n.safe_navigation?
        as = n.arguments&.arguments || []
        # 引数は、受け手がそのメソッドを持たないときも、例外の前に評価する
        early = as.any? { |x| !read_only?(x) }
        raise GiveUp if early && as.any? { |x| x.is_a?(Prism::SplatNode) || x.is_a?(Prism::KeywordHashNode) || x.is_a?(Prism::ForwardingArgumentsNode) }

        t ||= temp if early
        vs = as.map { temp } if early
        @edits[n] = lambda do
          args = [*(vs || (n.arguments && [text(n.arguments)])), *(text(n.block) if n.block.is_a?(Prism::BlockArgumentNode))].join(", ")
          call = "#{PREFIX}only_method(#{t || text(r)}, #{split_name(n.name.to_s, n.name.to_s)}).#{own_name(n.name)}(#{args})#{" #{text(n.block)}" if n.block.is_a?(Prism::BlockNode)}"
          call = "(#{as.zip(vs).map { |x, v| "#{v} = (#{text(x)}); " }.join}#{call})" if early
          t ? "(#{t} = (#{text(r)}); #{"#{t}.nil? ? nil : " if n.safe_navigation?}#{call})" : call
        end
      elsif n.name == :call && r && n.block.nil? && !n.safe_navigation? && (h = keywords(n)) && value?(r) && !heredocs_in?(n) && n.arguments.arguments.none?(Prism::SplatNode)
        t = temp
        @edits[n] = -> { "(#{t} = (#{text(r)}); #{t}.is_a?(#{BOUND}) ? #{t}.call_with([#{n.arguments.arguments[0..-2].map { text(_1) }.join(", ")}], {#{text(h)}}) : #{defs?(:call) ? "#{t}.call(#{text(n.arguments)})" : oom("a call with keyword arguments of an object other than a Method")})" }
      elsif n.name == :class && r && n.block.nil? && n.arguments.nil? && !n.safe_navigation? && !r.is_a?(Prism::SelfNode) && !r.class.name.match?(/GlobalVariable|String|Integer|Array|Hash|Symbol|Float/) && !heredocs_in?(n)
        @edits[n] = -> { "#{PREFIX}class_of(#{text(r)})" }
      elsif n.name == :=== && n.block.nil? && !n.safe_navigation? && value?(r) && !r.nil? && !heredocs_in?(n) && (as = n.arguments&.arguments || []).size == 1 && !as[0].is_a?(Prism::SplatNode)
        @edits[n] = sets_last_match?(r) ? in_place(r, as, 1) { |m, x| "#{m} === #{x}" } : -> { "#{PREFIX}eqq_of(#{text(r)}, #{text(as[0])})" }
      elsif COMPARISONS.include?(n.name) && operands?(n)
        as = n.arguments.arguments
        return hash_comparison(n, r, as[0]) if [r, as[0]].all? { |x| hash_call?(x) }

        @edits[n] = -> { "#{"!" if n.name == :!=}#{PREFIX}#{n.name == :eql? ? "eql" : "equal"}_of(#{text(r)}, #{text(as[0])})" }
      elsif %i[>> <<].include?(n.name) && operands?(n) && !yielder?(r)
        as = n.arguments.arguments
        @edits[n] = -> { "#{PREFIX}#{n.name == :>> ? "after" : "before"}_of(#{text(r)}, #{text(as[0])})" }
      elsif hash_call?(n) && value?(r) && compares?
        @edits[n] = -> { "#{PREFIX}hash_of(#{text(r)})" }
      elsif %i[dup clone].include?(n.name) && r && value?(r) && n.arguments.nil? && !n.safe_navigation? && !heredocs_in?(n) && @nodes.grep(Prism::CallNode).none? { |x| x.name == :equal? }
        t = temp
        @edits[n] = -> { "(#{t} = (#{text(r)}); #{t}.is_a?(#{BOUND})#{" && !#{t}.is_a?(#{VALUE})" if values?} || #{t}.is_a?(#{UNBOUND}) ? #{t} : #{t}.#{n.name})" }
      elsif n.name == :to_proc && n.arguments.nil? && !n.safe_navigation? && value?(r) && !r.nil?
        up = @parent[n]
        called = up.is_a?(Prism::CallNode) && up.name == :call && n.equal?(up.receiver) && !up.block
        @edits[n] = -> { "#{PREFIX}as_proc(#{text(r)}, #{called ? 4 : 3})" }
      elsif n.name == :[] && n.opening_loc && n.block.nil? && !n.safe_navigation? && value?(r) && !heredocs_in?(n) && n.arguments&.arguments&.any?(Prism::SplatNode)
        t = temp
        @edits[n] = -> { "(#{t} = (#{text(r)}); #{t}.is_a?(#{BOUND}) ? #{t}.call(#{text(n.arguments)}) : #{t}[#{text(n.arguments)}])" }
      elsif n.name == :[] && n.opening_loc && n.block.nil? && (as = n.arguments&.arguments || []).size.between?(1, 2) && !n.safe_navigation? && value?(r) && !heredocs_in?(n) && as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }
        @edits[n] = sets_last_match?(as[0]) ? in_place(r, as, as.size) { |m, *xs| "#{m}[#{xs.join(", ")}]" } : -> { "#{PREFIX}at#{as.size}_of(#{[r, *as].map { text(_1) }.join(", ")})" }
      elsif %i[[] ===].include?(n.name) && n.call_operator_loc && n.block.is_a?(Prism::BlockNode) && value?(r) && !r.nil? && !heredocs_in?(n) && @nodes.grep(Prism::DefNode).none? { |d| d.name == n.name }
        # ブロックを受け取る `[]`・`===` は、Proc と Method のものだけ
        @edits[n] = -> { "#{text(r)}#{n.call_operator}call#{"(#{text(n.arguments)})" if n.arguments} #{text(n.block)}" }
      elsif n.name == :respond_to? && value?(r) && !r.nil? && !n.safe_navigation? && !heredocs_in?(n) && n.arguments
        t = temp
        @edits[n] = -> { "(#{t} = (#{text(r)}); #{t}.is_a?(#{BOUND}) || #{t}.is_a?(#{UNBOUND}) || #{t}.is_a?(#{MODULE}) ? #{oom("Method#respond_to?")} : #{t}.respond_to?(#{text(n.arguments)}))" }
      elsif n.name == :receiver && n.arguments.nil? && !n.safe_navigation? && r.is_a?(Prism::LocalVariableReadNode) && rescued.include?(r.name)
        # この段が書く raise には、例外の receiver がない
        @edits[n] = -> { "(#{r.name}.is_a?(StandardError) && #{r.name}.message.match?(/\\Aundefined method '.*' for (?:class|module|an instance of (?:Unbound)?Method)/) ? #{oom("NameError##{n.name}")} : #{r.name}.#{n.name})" }
      else
        hand(n, n.name)
      end
    end

    # `__sr_at1_of`・`__sr_eqq_of` と同じことを、関数を呼ばずにその場でする（`$~` を置く相手のとき）
    def in_place(r, as, size)
      vs = [r, *as].map { temp }
      lambda do
        sets = [r, *as].zip(vs).map { |x, v| "#{v} = (#{text(x)}); " }.join
        "(#{sets}#{vs[0]}.is_a?(#{BOUND}) ? #{vs[0]}.run#{size}(#{vs[1..].join(", ")}) : #{yield(*vs)})"
      end
    end

    # `rescue => e` の e の名前
    def rescued = @rescued ||= @nodes.grep(Prism::RescueNode).filter_map { |n| n.reference.name if n.reference.is_a?(Prism::LocalVariableTargetNode) }.uniq

    # 2つの値を渡す Enumerator を作りうるファイルか
    PAIRS = %i[each_with_index with_index each_with_object with_object each_pair to_enum enum_for each_entry].freeze
    def pairs? = (@pairs ||= [@nodes.grep(Prism::CallNode).any? { |n| ((PAIRS.include?(n.name) && !n.block.is_a?(Prism::BlockNode)) || (n.name == :new && n.receiver&.slice == "Enumerator")) }])[0]

    def hash_call?(n) = n.is_a?(Prism::CallNode) && n.name == :hash && n.receiver && n.block.nil? && n.arguments.nil? && !n.safe_navigation?

    # `a.hash == b.hash` は、Method どうしなら `a.eql?(b)` と同じ（違う Method のハッシュ値が、たまたま同じになることは考えない）
    def hash_comparison(n, a, b)
      @edits[n] = -> { "#{"!" if n.name == :!=}#{PREFIX}same_hash(#{text(a.receiver)}, #{text(b.receiver)})" }
    end

    # 文字列にするところ（`"#{m}"`・`puts m`・`print m`・`m.to_s`）。意味論は、クラスが定義した to_s をここでは呼べない
    def shown(n)
      if n.is_a?(Prism::EmbeddedStatementsNode)
        xs = n.statements&.body || []
        as_text(xs[0]) if xs.size == 1
      elsif n.is_a?(Prism::CallNode) && %i[puts print].include?(n.name) && n.receiver.nil? && !tops.key?(n.name)
        (n.arguments&.arguments || []).each { |a| as_text(a) }
      elsif n.is_a?(Prism::CallNode) && n.name == :to_s && n.receiver && n.arguments.nil? && !n.safe_navigation?
        as_text(n.receiver)
      end
    end

    # x の値が Method なら、その文字列に替える
    def as_text(x)
      return if !value?(x) || PLAIN.include?(x.class) || x.is_a?(Prism::SplatNode) || x.is_a?(Prism::KeywordHashNode) || heredocs_in?(x)
      return unless x.is_a?(Prism::LocalVariableReadNode) || x.is_a?(Prism::InstanceVariableReadNode) || (x.is_a?(Prism::CallNode) && (LOOKUPS + %i[unbind bind super_method owner class [] fetch first last]).include?(x.name))

      was = @edits[x]
      @edits[x] = -> { "#{PREFIX}text_of(#{was ? instance_exec(&was) : inner(x)})" }
    end

    # 名前 name のメソッドの呼び出し n に渡す `&m`
    def hand(n, name)
      e = n.block
      return unless e.is_a?(Prism::BlockArgumentNode) && e.expression && !e.expression.is_a?(Prism::SymbolNode) && !e.expression.is_a?(Prism::LambdaNode)

      x = e.expression
      return if x.is_a?(Prism::CallNode) && x.receiver.nil? && %i[proc lambda].include?(x.name)

      ds = @nodes.grep(Prism::DefNode).select { |d| d.name == name }
      way = ds.any? ? yielded(ds) : BlockPass::ONE.include?(name) ? (pairs? && !PLAIN.include?(n.respond_to?(:receiver) && n.receiver.class) ? 0 : 1) : BlockPass::TWO.include?(name) ? 2 : 0
      @edits[e] = -> { "&#{PREFIX}as_proc(#{text(x)}, #{way})" }
    end

    # 値のクラスと、値かを見て呼ぶ関数。後の書き換えは文面の `arity` などの名前を見て諦めるので、このファイルが使う名前だけを定義する
    def prelude
      b = blocks? ? ", &b" : ""
      pass = blocks? ? "a, b" : "a"
      nob = blocks? ? ", nil" : ""
      refuse = ->(names, of) { names.to_h { |m| [m, "def #{own_name(m)}(*a); #{oom("#{of}##{m}")}; end;"] } }
      absent = ->(names, of) { names.to_h { |m| [m, "def #{own_name(m)}(*a); raise(NoMethodError, #{split_name("undefined method '#{m}' for an instance of #{of}", m)}); end;"] } }
      facts = { "owner" => "@o", "arity" => "@i", "parameters" => "@s", "source_location" => "@t" }.to_h { |m, v| [m, "def #{own_name(m)}; #{v}.call; end;"] }
      both = refuse.(%w[frozen? box], "Method").merge(facts, "original_name" => "def #{PREFIX}its_original_name; @e.nil? ? @name : @e.call; end;")
      bound = both.merge(absent.(%w[bind bind_call], "Method"), "receiver" => "def receiver; @r.call; end;", "super_method" => "def #{PREFIX}its_super_method; @u.call; end;",
                         "curry" => "def curry; as_lambda.curry; end;", "unbind" => "def #{PREFIX}its_unbind; unbind_from(@b.call); end;")
      unbound = both.merge("super_method" => "def #{PREFIX}its_super_method; m = @u.call; m.nil? ? nil : m.#{PREFIX}its_unbind; end;", "unbind" => absent.(%w[unbind], "UnboundMethod")["unbind"], "bind" => "def #{PREFIX}its_bind(o); @b.call(o); end;",
                           "bind_call" => "def #{PREFIX}its_bind_call(o, *a#{b}); @b.call(o).call(*a#{b}); end;")
      unbound = absent.(%w[call receiver curry], "UnboundMethod").merge(unbound)
      used = ->(defs) { defs.select { |m, _| used?(m) }.values.join(" ") }
      # `==`・`hash` は、オブジェクトをヒープに置くプログラムでだけ値を持つ。ほかでは意味論がもともと対象外で止まる
      always = shows? ? "def inspect; @p.call; end;" : "def inspect; #{oom("Method#inspect")}; end;"
      always += " def same_definition(x); @d.call == x.definition; end; def definition; @d.call; end;" if compares?
      if compares? && operators?
        always += " def ==(x); #{PREFIX}equal_of(self, x); end;"
      elsif compares?
        always += " def ==(x); #{PREFIX}equal_of(self, x); end; def eql?(x); #{PREFIX}equal_of(self, x); end; def hash; @d.call.hash; end;"
      elsif code.match?(HEAP)
        always += " def ==(x); #{oom("Method#==")}; end; def hash; #{oom("Method#hash")}; end; def eql?(x); #{oom("Method#eql?")}; end;"
      end
      "class #{BOUND}; attr_reader :name; def initialize(n, f, l, r, o, i, s, u, b, e, p, w, d, q, t#{", k" if keyword_sets.any?}); @name = n; @f = f; @l = l; @r = r; @o = o; @i = i; @s = s; @u = u; @b = b; @e = e; @p = p; @w = w; @d = d; @q = q; @t = t;#{" @k = k;" if keyword_sets.any?} end; " \
        "#{"def origin; @q.call; end; def equal_to(x); same_definition(x) && #{PREFIX}one(@q.call, x.origin); end; " if compares?}" \
        "def call(*a#{b}); @f.call(#{pass}); end; #{"def call_with(a, h); @k.nil? ? #{oom("a keyword argument of Method#call to a builtin method")} : @k.call(a, h); end; " if keyword_sets.any?}def as_lambda; @l || #{many_lambda}; end; " \
        "def run1(x); @f.call([x]#{nob}); end; def run2(x, y); @f.call([x, y]#{nob}); end; " \
        "#{"def as_value; @l || #{VALUE}.new(#{fields.join(", ")}); end; " if values?}def unbind_from(b); #{UNBOUND}.new(@name, @o, @i, @s, @u, b, @e, @w, @d, @t); end; #{"def #{PREFIX}above; w = @w; #{BOUND}.new(@name, @f, @l, @r, @o, @i, @s, @u, @b, @e, ->() { w.call.sub(\"Unbound\", \"\") }, @w, @d, @q, @t#{", @k" if keyword_sets.any?}); end; " if shows?}#{used[bound]} #{always} end; " \
        "#{proc_class if values?}class #{UNBOUND}; attr_reader :name; def initialize(n, o, i, s, u, b, e, p, d, t); @name = n; @e = e; @o = o; @i = i; @s = s; @u = u; @b = b; @p = p; @d = d; @t = t; end; #{used[unbound]} #{always} end; " \
        "class #{MODULE}; attr_reader :name; def initialize(s, n); @s = s; @name = n; end; def inspect; @s; end; end; " \
        "def #{PREFIX}class_of(x); x.is_a?(#{BOUND}) ? Method : x.is_a?(#{UNBOUND}) ? #{module_value("UnboundMethod", "UnboundMethod")} : x.is_a?(#{MODULE}) ? #{oom("the class of a module")} : x.class; end; " \
        "#{(@modules || {}).values.map { |c, v| "#{c} = #{v}; " }.join}" \
        "#{"def #{PREFIX}only_method(x, m); return x if x.is_a?(#{BOUND}) || x.is_a?(#{UNBOUND}); k = \"\#{x.class}\"; k == \"Class\" || k == \"Module\" ? #{oom("a method of Method for a class")} : " \
        "raise(NoMethodError, \"undefined method '\#{m}' for \#{x.nil? ? \"nil\" : true == x ? \"true\" : false == x ? \"false\" : \"an instance of \#{k}\"}\"); end; " if @nodes.grep(Prism::CallNode).any? { |n| renamed?(n.name) }}" \
        "#{"def #{PREFIX}text_of(x); x.is_a?(#{BOUND}) || x.is_a?(#{UNBOUND}) || x.is_a?(#{MODULE}) ? x.inspect : x; end; " if shows?}" \
        "#{"def #{PREFIX}eqq_of(m, x); m.is_a?(#{BOUND}) ? m.run1(x) : m === x; end; " if @nodes.grep(Prism::CallNode).any? { |n| n.name == :=== }}def #{PREFIX}holder_of(x); k = \"\#{x.class}\"; k == \"Class\" ? \"#<Class:\#{x}>\" : k == \"Module\" ? #{oom("NameError of a method of a module")} : k; end; def #{PREFIX}no_method(o); #{oom("Object#method of a method outside the semantics")}; end; def #{PREFIX}at1_of(m, i); m.is_a?(#{BOUND}) ? m.run1(i) : m[i]; end; def #{PREFIX}at2_of(m, i, j); m.is_a?(#{BOUND}) ? m.run2(i, j) : m[i, j]; end; " \
        "def #{PREFIX}as_proc(m, n); return n >= 3 ? m.to_proc : m unless m.is_a?(#{BOUND}); return m if n == 4; return ->(x) { m.run1(x) } if n == 1; return ->(x, y) { m.run2(x, y) } if n == 2; #{"return m.as_value if n == 3; " if values?}m.as_lambda; end;#{comparison if compares?}#{composition if code.match?(/>>|<</n)}"
    end

    # 必須でない引数のあるメソッドの Proc。引数の形を聞くファイルでは、Method と違う答えになるので読まない
    def many_lambda
      return oom("Method#to_proc with optional arguments") if %w[arity parameters curry].any? { used?(_1) }

      # instance_exec に渡すと self が替わるので、`@f` は外で読む
      "(f = @f; ->(*#{MANY}) { f.call(#{MANY}#{", nil" if blocks?}) })"
    end

    # 必須でない引数のあるメソッドの `m.to_proc` を値として使うところがあるか。値は、Proc と同じに答える BOUND の下のクラス（VALUE）で表すので、
    # Proc か Method かを聞くファイルでは使わない
    def values? = to_procs? && !code.match?(/\b(?:Proc|Method|UnboundMethod|eval|binding|refine)\b|\.(?:class|kind_of\?|respond_to\?|instance_of\?)|===?\s*\w*[pP]roc/n)

    def to_procs? = @nodes.grep(Prism::CallNode).any? { |n| n.name == :to_proc && n.receiver }

    def fields = %w[@name @f @l @r @o @i @s @u @b @e @p @w @d @q @t] + (keyword_sets.any? ? ["@k"] : [])

    def proc_class
      none = %w[name owner receiver unbind original_name super_method].select { |m| used?(m) }.map { |m| "def #{own_name(m)}; #{oom("Proc##{m}")}; end; " }.join
      "class #{VALUE} < #{BOUND}; def lambda?; true; end; def as_value; self; end; def inspect; #{oom("Proc#inspect")}; end; #{none}end; "
    end

    # `==`・`eql?` と、2つの受け手が同じオブジェクトか
    def comparison
      # Proc の代わりの値は、同じものどうしだけが等しい
      procs = values? ? "x.is_a?(#{VALUE}) || y.is_a?(#{VALUE}) ? x.equal?(y) : " : ""
      test = ->(op) { "#{procs}x.is_a?(#{BOUND}) ? y.is_a?(#{BOUND}) && x.equal_to(y) : x.is_a?(#{UNBOUND}) ? y.is_a?(#{UNBOUND}) && x.same_definition(y) : #{op}" }
      same = operators? ? oom("Method#== in a file that defines an operator") : "x.equal?(y)"
      out = " def #{PREFIX}equal_of(x, y); #{test["x == y"]}; end; " \
        "def #{PREFIX}one(x, y); return x.class == y.class && x == y if x.nil? || true == x || false == x || x.is_a?(Symbol) || (x.is_a?(Integer) && x.abs < 4611686018427387904); " \
        "return x.equal?(y) if #{[Integer, Float, Rational, Complex, String, Range].map { "x.is_a?(#{_1})" }.join(" || ")}; " \
        "x.is_a?(Proc) ? #{oom("Method#== of a method of a Proc")} : #{same}; end;"
      out += " def #{PREFIX}eql_of(x, y); #{test["x.eql?(y)"]}; end;" if !operators? || defs?(:eql?) || code.include?("eql?")
      return out unless @nodes.grep(Prism::CallNode).any? { |n| hash_call?(n) }

      out + " def #{PREFIX}hash_of(x); x.is_a?(#{BOUND}) || x.is_a?(#{UNBOUND}) ? #{oom("the value of Method#hash")} : x.hash; end; def #{PREFIX}same_hash(x, y); #{test["x.hash == #{PREFIX}hash_of(y)"]}; end;"
    end

    # `Enumerator.new { |y| y << a << b }` の y。Method でも Proc でもない
    def yielder?(r)
      r = r.receiver while r.is_a?(Prism::CallNode) && r.name == :<<
      return false unless r.is_a?(Prism::LocalVariableReadNode)

      up = r
      nil while (up = @parent[up]) && !(up.is_a?(Prism::BlockNode) && up.locals.include?(r.name))
      maker = up && @parent[up]
      maker.is_a?(Prism::CallNode) && maker.name == :new && maker.receiver&.slice == "Enumerator" && up.parameters.is_a?(Prism::BlockParametersNode) &&
        up.parameters.parameters&.requireds&.first.then { |x| x.is_a?(Prism::RequiredParameterNode) && x.name == r.name } &&
        @nodes.grep(Prism::LocalVariableWriteNode).none? { |w| w.name == r.name }
    end

    # `f >> g`・`f << g`。後に呼ぶほうは、値を1つ受け取る
    def composition
      first = ->(x) { "(#{x}.is_a?(#{BOUND}) ? #{x}.as_lambda : #{x})" }
      last = ->(x) { "(#{x}.is_a?(#{BOUND}) ? #{PREFIX}as_proc(#{x}, 1) : #{x})" }
      callable = "x.is_a?(Proc) || x.is_a?(#{BOUND})"
      " def #{PREFIX}after_of(x, y); #{callable} ? #{first["x"]} >> #{last["y"]} : x >> y; end; def #{PREFIX}before_of(x, y); #{callable} ? #{last["x"]} << #{first["y"]} : x << y; end;"
    end
  end
end
