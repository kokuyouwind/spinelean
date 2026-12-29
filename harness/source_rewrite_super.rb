# frozen_string_literal: true

module SourceRewrite
  # 意味論の `super` に形がないもの（ブロックを渡す・受け継ぐ super、モジュールのメソッドの中の super、ブロックの中の super、引数を書かない super で
  # rest やキーワードを渡すもの）を、次のメソッドの中身に別の名前をつけて直接呼ぶ形に書き換える（docs/decisions/2026-12-24-super-inheritance.md）。
  #
  #   class B; def f(a) = yield(a); end                def __sr_super_B_f(a) = yield(a); def f(a, &__sr_1); __sr_super_B_f(a, &__sr_1); end
  #   class C < B; def f(a) = super { |x| x + a }      def f(a) = __sr_super_B_f(a) { |x| x + a }
  #
  # 次のメソッドは、ファイルに書いたクラスとモジュールから ancestors の並びを作って決める。モジュールのメソッドの次は、include したクラスごとに違う。
  # 違うときは、それぞれの次のメソッドの側に、同じ名前 `__sr_after_M_f` の呼び出しを置く。
  class SuperPass < Pass
    # メソッドの持ち主。kind は、オブジェクトのメソッドなら :i、クラスの関数なら :s
    Owner = Struct.new(:name, :kind)

    # ancestors をファイルの文面のほかで変えるもの、メソッドの名前や置き場所を見せるもの。BasicObject の子では raise や定数が見えない
    REFLECTION = /\b(?:BasicObject|prepend|refine|using|undef|undef_method|remove_method|super_method|instance_methods|public_instance_methods|private_instance_methods|methods|public_methods|private_methods|singleton_methods|instance_method|public_instance_method|bind_call|unbind|owner|source_location|caller|caller_locations|backtrace|set_trace_func|TracePoint|class_eval|module_eval|class_exec|module_exec|eval|binding|remove_const|const_set|method_added|singleton_method_added)(?!\w)/n
    # ブロックの中の self を変えるもの
    REBINDS = %i[instance_eval instance_exec define_method define_singleton_method new].freeze

    # どのオブジェクトにもあるメソッドを呼ぶ super の、値の文面。引数の文面を受け取る。
    # 引数が合わなければ GiveUp
    ROOT = {
      # 引数を渡すと、数が合わない例外になる
      initialize: ->(as) { as.empty? ? "nil" : "#{"[#{as.join(", ")}].empty? ? nil : " if as.all? { _1.start_with?("*") }}raise(ArgumentError, \"wrong number of arguments (given \#{[#{as.join(", ")}].size}, expected 0)\")" },
      :== => ->(as) { "equal?(#{as[0]})" if as.size == 1 },
      eql?: ->(as) { "equal?(#{as[0]})" if as.size == 1 },
      # オブジェクトの番地が入る
      inspect: ->(as) { "#{PREFIX}out_of_model(\"Object#inspect\")" if as.empty? },
      to_s: ->(as) { "#{PREFIX}out_of_model(\"Object#to_s\")" if as.empty? },
      inherited: ->(as) { "nil" if as.size == 1 },
      included: ->(as) { "nil" if as.size == 1 },
      extended: ->(as) { "nil" if as.size == 1 },
    }.freeze
    ROOTS = [BasicObject, Object, Kernel, Module, Class].freeze

    private

    def plan
      supers = @nodes.of(Prism::SuperNode, Prism::ForwardingSuperNode).select { super?(_1) }
      return if supers.empty? || code.match?(REFLECTION)
      return if @nodes.grep(Prism::CallNode).any? { |n| %i[include extend].include?(n.name) && n.receiver && !n.receiver.is_a?(Prism::SelfNode) }
      return unless read_classes

      top_level(supers)
      supers.group_by { |s| (d = enclosing(s, Prism::DefNode)) && owner(d) && [shared_name(d.name), (owner(d).kind unless extended?(d.name))] }.each do |key, group|
        next if key.nil?

        @renamed = {}.compare_by_identity
        @rewritten = {}.compare_by_identity
        @extra = Hash.new { |h, k| h[k] = [] }.compare_by_identity
        @blocks = {}.compare_by_identity
        @none = {}.compare_by_identity
        begin
          needy = group.select { needs?(_1) }
          next if needy.empty?

          needy.map { enclosing(_1, Prism::DefNode) }.uniq(&:__id__).each { rewrite(_1) }
          pass_blocks
          commit
        rescue GiveUp
          next
        end
      end
    end

    # name を持つモジュールを extend したクラスがあるか。モジュールの super がクラスの関数を呼ぶので、オブジェクトのメソッドの super と
    # クラスの関数の super を、まとめて書き換える（別々にすると、同じ def への書き換えを後のものが消す）
    def extended?(name)
      (@extended ||= {}).fetch(name) do
        @extended[name] = @types.any? { |c, n| n.is_a?(Prism::ClassNode) && chain(c, :s).any? { |o| o.is_a?(Owner) && o.kind == :i && @defs.key?([o, name]) } }
      end
    rescue GiveUp
      false
    end

    # トップレベルの def の super は、上に同じ名前のメソッドがなければ NoMethodError。呼ぶのがトップレベルだけなら、self は main
    def top_level(supers)
      supers.group_by { enclosing(_1, Prism::DefNode) }.each do |d, group|
        next unless d && d.receiver.nil? && @parent[@parent[d]].is_a?(Prism::ProgramNode) && d.name.match?(/\A[a-z_]\w*[?!]?\z/)
        next if Object.method_defined?(d.name) || Object.private_method_defined?(d.name) || code.match?(/\b(?:method_missing|require|instance_exec|instance_eval)\b/n) || group.any? { _1.block || heredocs_in?(_1) }
        next if @nodes.of(Prism::CallNode, Prism::SymbolNode, Prism::StringNode, Prism::AliasMethodNode).any? { |n| calls_from_object?(n, d.name) }

        group.each { |s| @edits[s] = -> { super_text(s, d, :none, nil, :main) } }
      end
    end

    # 名前が name のメソッドを、main でない self で呼びうるか
    def calls_from_object?(n, name, through = [name])
      case n
      when Prism::CallNode
        return false unless n.name == name
        return true if n.receiver || enclosing(n, Prism::ClassNode, Prism::ModuleNode)

        # ほかのトップレベルの def の中なら、self はそれを呼んだものの self
        d = enclosing(n, Prism::DefNode)
        !d.nil? && !through.include?(d.name) && @nodes.of(Prism::CallNode, Prism::SymbolNode, Prism::StringNode, Prism::AliasMethodNode).any? { |x| calls_from_object?(x, d.name, [*through, d.name]) }
      when Prism::SymbolNode, Prism::StringNode then n.unescaped.b == name.to_s.b
      when Prism::AliasMethodNode then n.old_name.slice.delete_prefix(":") == name.to_s
      end
    end

    # initialize の super の値を使うか。`harness/ast.rb` は、文として書いた super だけを読む
    def value_used?(s)
      # `*r` を渡すものは、後の段が引数の数ごとに分けた式にする
      return true if s.is_a?(Prism::SuperNode) ? (s.arguments&.arguments || []).any?(Prism::SplatNode) : enclosing(s, Prism::DefNode).parameters&.rest

      n = s
      loop do
        up = @parent[n]
        case up
        when Prism::StatementsNode
          return false unless up.body.last.equal?(n)

          n = up
          return !@parent[n].equal_loc.nil? if @parent[n].is_a?(Prism::DefNode)
        when Prism::IfNode, Prism::UnlessNode then return true if up.predicate.equal?(n)
          n = up
        when Prism::ElseNode then n = up
        when Prism::WhileNode, Prism::UntilNode then return up.predicate.equal?(n)
        else return true
        end
      end
    end

    def super?(n) = n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode)

    # --- クラスとモジュール ---

    # トップレベルのクラス・モジュール（開いた組み込みのクラスを除く）と、その ancestors の材料。形が分からなければ nil
    def read_classes
      @types = {}
      @nodes.of(Prism::ClassNode, Prism::ModuleNode).each do |n|
        next unless n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)
        next if CORE_NAMES.include?(n.name) && n.constant_path.is_a?(Prism::ConstantReadNode)
        return nil unless n.constant_path.is_a?(Prism::ConstantReadNode) && !@types.key?(n.name) && (n.body.nil? || n.body.is_a?(Prism::StatementsNode)) && @parent[@parent[n]].is_a?(Prism::ProgramNode)

        # Struct.new などで作ったクラスの開き直しでは、上のクラスがここに書かれていない
        return nil if n.is_a?(Prism::ClassNode) && n.superclass.nil? && @nodes.grep(Prism::ConstantWriteNode).any? { |w| w.name == n.name }

        @types[n.name] = n
      end
      # Struct.new のブロックや、開いた組み込みのクラスの中の include は、並びに入れられない
      return nil unless @nodes.all? { |c| !c.is_a?(Prism::CallNode) || !%i[include extend].include?(c.name) || c.receiver || @types.value?(@parent[@parent[c]]) }

      @defs = {}
      @nodes.grep(Prism::DefNode).each { |d| (@defs[[owner(d), d.name]] ||= []) << d if owner(d) }
      copies
      true
    end

    # 本体に直接書いた `alias g f` の g は、同じ本体で前に書いた f の定義。f の中身が、呼ばれた名前によらないものだけ
    def copies
      @copied = {}.compare_by_identity
      @nodes.of(Prism::AliasMethodNode, Prism::CallNode).each do |n|
        to, from = n.is_a?(Prism::AliasMethodNode) ? [n.new_name, n.old_name] : n.name == :alias_method && n.receiver.nil? ? n.arguments&.arguments : nil
        next unless to.is_a?(Prism::SymbolNode) && from.is_a?(Prism::SymbolNode) && (list = @parent[n]).is_a?(Prism::StatementsNode)

        d = list.body.find { |x| x.is_a?(Prism::DefNode) && x.name == from.unescaped.to_sym && x.receiver.nil? }
        o = d && owner(d)
        next unless o && @types[o.name].equal?(@parent[list]) && d.location.start_offset < n.location.start_offset && @defs[[o, d.name]].size == 1 && !@defs.key?([o, to.unescaped.to_sym])
        next if descendants(d).any? { |x| super?(x) || (x.is_a?(Prism::CallNode) && x.name == :__method__) }

        @defs[[o, to.unescaped.to_sym]] = [d]
        @copied[n] = true
        (@shared ||= []) << [to.unescaped.to_sym, d.name]
      end
    end

    # alias でつながる名前の super は、同じ def を書き換えるので、まとめて扱う
    def shared_name(name)
      names = [name]
      loop do
        more = (@shared || []).select { |pair| pair.intersect?(names) }.flatten.uniq - names
        return names.min if more.empty?

        names += more
      end
    end

    # d の持ち主。クラス・モジュールの本体に直接書いたものだけ（`class << self` の中も）
    def owner(d)
      (@owners ||= {}.compare_by_identity).fetch(d) { @owners[d] = find_owner(d) }
    end

    def find_owner(d)
      up = @parent[@parent[d]]
      kind = d.receiver.is_a?(Prism::SelfNode) ? :s : :i
      if up.is_a?(Prism::SingletonClassNode) && up.expression.is_a?(Prism::SelfNode) && kind == :i
        kind = :s
        up = @parent[@parent[up]]
      end
      return nil if (d.receiver && kind == :i) || !(up.is_a?(Prism::ClassNode) || up.is_a?(Prism::ModuleNode)) || !@types.nil? && !@types[up.name].equal?(up)

      Owner.new(up.name, kind)
    end

    # クラス name の値（kind が :s なら name 自身）の ancestors。最後は、組み込みのクラスの Class
    def chain(name, kind)
      (@chains ||= {})[[name, kind]] ||= begin
        n = @types[name]
        s = n.superclass
        rest = if s.nil? then [Object]
               elsif s.is_a?(Prism::ConstantReadNode) && @types[s.name].is_a?(Prism::ClassNode) then chain(s.name, kind)
               elsif s.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(s.name) && core(s.name).is_a?(Class) then [core(s.name)]
               else [nil]
               end
        rest = [rest[0]&.singleton_class] if kind == :s && rest.size == 1 && !rest[0].is_a?(Owner)
        [Owner.new(name, kind), *mixins(n, kind == :i ? :include : :extend, rest), *rest]
      end
    end

    def core(name) = Object.const_defined?(name) ? Object.const_get(name) : nil

    # n の本体の include（extend）で入るモジュールの並び。すでに rest にあるものは入らない
    def mixins(n, verb, rest)
      out = []
      calls(n, verb).each do |c|
        raise GiveUp unless c.arguments

        c.arguments.arguments.reverse_each do |a|
          raise GiveUp unless a.is_a?(Prism::ConstantReadNode) && c.block.nil?

          if (m = @types[a.name])
            raise GiveUp unless m.is_a?(Prism::ModuleNode)

            add = [Owner.new(a.name, :i), *mixins(m, :include, [])]
          else
            raise GiveUp unless CORE_NAMES.include?(a.name) && core(a.name)

            add = [core(a.name)]
          end
          add -= rest
          raise GiveUp unless (add & out).empty?

          out = add + out
        end
      end
      out
    end

    def calls(n, verb)
      found = @nodes.grep(Prism::CallNode).select { |c| c.name == verb && enclosing(c, Prism::ClassNode, Prism::ModuleNode).equal?(n) }
      raise GiveUp unless found.all? { |c| @parent[@parent[c]].equal?(n) }

      found
    end

    # 持ち主 o の後で、name を持つものの並び（o を含む ancestors ごと）。ファイルのメソッドなら Owner、どこにもなければ :none
    def nexts(o, name)
      raise GiveUp if @nodes.any? { |n| defines_otherwise?(n, name) }
      # 条件やメソッドの中の def は、動いたときに本体に書いた def を置き換える
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| d.name == name && owner(d).nil? && @types.value?(enclosing(d, Prism::ClassNode, Prism::ModuleNode)) }

      lists = @types.select { |_, n| n.is_a?(Prism::ClassNode) }.keys.flat_map { |c| [chain(c, :i), chain(c, :s)] }.select { _1.include?(o) }
      lists.map { |l| [l, following(l, o, name)] }
    end

    def following(list, o, name)
      list.drop(list.index(o) + 1).each do |x|
        if x.is_a?(Owner)
          next unless (ds = @defs[[x, name]])
          raise GiveUp if ds.size != 1

          return x
        end
        raise GiveUp if x.nil? || reopened?(name)
        next unless x.method_defined?(name) || x.private_method_defined?(name)
        raise GiveUp unless ROOT.key?(name) && ROOTS.include?(x.instance_method(name).owner)

        return :root
      end
      # ライブラリが足すメソッドと、method_missing に届くかもしれない
      raise GiveUp if name == :to_json || code.match?(/\brequire|\bmethod_missing\b|#{PREFIX}library/n)

      :none
    end

    # 開いた組み込みのクラスか、トップレベル（Object のメソッドになる）か、Struct.new のブロックなどに、name の def があるか
    def reopened?(name)
      (@loose ||= @nodes.grep(Prism::DefNode).select { owner(_1).nil? }.to_h { [_1.name, true] })[name]
    end

    # name を def のほかで定義する文か
    def defines_otherwise?(n, name)
      return false if @copied.key?(n)
      return n.new_name.slice.delete_prefix(":") == name.to_s if n.is_a?(Prism::AliasMethodNode)
      return false unless n.is_a?(Prism::CallNode) && %i[attr_reader attr_writer attr_accessor alias_method define_method define_singleton_method].include?(n.name)

      as = n.arguments&.arguments || []
      as = as.first(1) unless n.name.start_with?("attr")
      as.any? { |a| !a.respond_to?(:unescaped) || a.unescaped.delete_suffix("=") == name.to_s.delete_suffix("=") }
    end

    # --- 書き換えるもの ---

    # `harness/ast.rb` が読む形でないか
    def needs?(s)
      d = enclosing(s, Prism::DefNode)
      o = owner(d)
      return true if @types[o.name].is_a?(Prism::ModuleNode) || s.block || enclosing(s, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode) != d
      return true if s.is_a?(Prism::ForwardingSuperNode) && d.parameters && (d.parameters.rest || d.parameters.keyword_rest)

      return true if d.name == :initialize && value_used?(s) || aliased?(d)

      ys = nexts(o, d.name).map(&:last).uniq
      ys.empty? || ys.any?(Symbol) || ys.any? { |y| @types[y.name].is_a?(Prism::ModuleNode) || takes_block?(definition(y, d.name)) || copy?(y, d.name) }
    end

    # 持ち主 o の name が、alias で付けた名前か
    def copy?(o, name) = definition(o, name).name != name

    # 同じ本体の `alias g f` は、読む側が f の本体を写して作る。写しの中の super は、g でなく f の次のメソッドを呼ぶ
    def aliased?(d)
      @parent[d].is_a?(Prism::StatementsNode) && @parent[d].body.any? { |n| n.location.start_offset > d.location.start_offset && (n.is_a?(Prism::AliasMethodNode) ? n.old_name.slice : n.is_a?(Prism::CallNode) && n.name == :alias_method && n.arguments&.arguments&.[](1)&.slice).to_s.delete_prefix(":") == d.name.to_s }
    end

    def definition(o, name) = @defs[[o, name]][0]

    # d がブロックを使うか、super で次のメソッドに引き継ぐか
    def takes_block?(d)
      return true if d.parameters&.block
      return true if descendants(d).any? { |x| x.is_a?(Prism::YieldNode) || (x.is_a?(Prism::CallNode) && x.receiver.nil? && %i[block_given? iterator? proc lambda].include?(x.name) && x.block.nil?) }

      descendants(d).any? { |s| super?(s) && s.block.nil? && nexts(owner(d), d.name).any? { |_, y| y.is_a?(Owner) && takes_block?(definition(y, d.name)) } }
    end

    # d の super を全部、次のメソッドの直接の呼び出しにする
    def rewrite(d, direct: false)
      return if @rewritten.key?(d) && !(direct && @rewritten[d] == "super")

      ok!(d)
      o = owner(d)
      found = nexts(o, d.name)
      ys = found.map(&:last).uniq
      return @rewritten[d] = "super" if !direct && !aliased?(d) && plain?(d, o, ys)

      @rewritten[d] = target(d, o, found, ys)
      ys.grep(Owner).each do |y|
        rename(definition(y, d.name))
        # もとの名前の中身を、alias の名前のところからも呼べるようにする
        @extra[definition(y, d.name)] |= [inner_name(y, d.name)] if copy?(y, d.name)
      end
    end

    # 引数とブロックを直すだけで `harness/ast.rb` が読む super か。次のメソッドは親のクラスのもので、ブロックを使わない
    def plain?(d, o, ys)
      ys.size == 1 && ys[0].is_a?(Owner) && ys[0].kind == o.kind && !copy?(ys[0], d.name) && [o, ys[0]].all? { @types[_1.name].is_a?(Prism::ClassNode) } && !takes_block?(definition(ys[0], d.name)) &&
        descendants(d).select { super?(_1) }.all? { |s| enclosing(s, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode).equal?(d) && !kept_block(s, d, false) && !(d.name == :initialize && value_used?(s)) }
    end

    # 次のメソッドに渡すブロックの文面。次のメソッドがブロックを使わなければ（used が false）、作っても何も起きないブロックは渡さない
    def kept_block(s, d, used)
      b = s.block or return nil
      return " #{text(b)}" if b.is_a?(Prism::BlockNode) && used
      return nil if b.is_a?(Prism::BlockNode) || b.expression.is_a?(Prism::NilNode)
      return nil if !used && b.expression.is_a?(Prism::LocalVariableReadNode) && b.expression.name == d.parameters&.block&.name

      "&#{text(b.expression)}"
    end

    # 呼ぶ関数の名前。ファイルに次のメソッドがなければ :root か :none
    def target(d, o, found, ys)
      raise GiveUp if ys.empty?
      if ys == [:none]
        kinds = found.map { |l, _| l[0].kind }.uniq
        raise GiveUp if kinds.size > 1

        @none[d] = kinds[0]
      end
      return ys[0] if (ys.size == 1 && ys[0].is_a?(Symbol))
      raise GiveUp if ys.any?(Symbol)
      return inner_name(ys[0], d.name) if ys.size == 1

      fn = "#{PREFIX}after_#{o.name}_#{SourceRewrite.plain_name(d.name)}"
      # どの ancestors でも、最初に見つかる fn が、その並びの次のメソッドのところのもの
      raise GiveUp unless found.all? { |l, y| l.find { ys.include?(_1) }.eql?(y) }

      ys.each { |y| @extra[definition(y, d.name)] << fn }
      fn
    end

    def inner_name(o, name) = "#{PREFIX}super_#{"c_" if o.kind == :s}#{o.name}_#{SourceRewrite.plain_name(name)}#{"_set" if name.end_with?("=") && name.match?(/\A\w/)}"

    # d の中身を inner_name のメソッドにする。中の super は、もとの名前のメソッドの super のまま残せない
    def rename(d)
      return if @renamed.key?(d)

      ok!(d)
      raise GiveUp if d.parameters && (heredocs_in?(d.parameters) || forwarded(d).nil? || @src.byteslice(d.parameters.location.start_offset, d.parameters.location.length).match?(/#/n))
      @renamed[d] = true
      rewrite(d, direct: true) if descendants(d).any? { super?(_1) }
    end

    def ok!(d)
      raise GiveUp unless unconditional?(d) && @parent[d].is_a?(Prism::StatementsNode)

      inside = descendants(d).drop(1)
      raise GiveUp if inside.any? { |x| x.is_a?(Prism::DefNode) || x.is_a?(Prism::SingletonClassNode) || (x.is_a?(Prism::CallNode) && x.name == :__method__) }

      supers = inside.select { super?(_1) }
      supers.each do |s|
        b = s
        while (b = enclosing(b, Prism::BlockNode, Prism::DefNode)).is_a?(Prism::BlockNode)
          raise GiveUp if @parent[b].is_a?(Prism::CallNode) && REBINDS.include?(@parent[b].name)
        end
        raise GiveUp if s.block && nexts(owner(d), d.name).any? { |_, y| y == :root }
        raise GiveUp if heredocs_in?(s) || (s.is_a?(Prism::ForwardingSuperNode) && (passed_on(d).nil? || shadowed?(s, d)))
      end
    end

    # 引数を書かない super は、メソッドの引数の変数の今の値を渡す。ブロックの引数が同じ名前を隠していないこと
    def shadowed?(s, d)
      names = passed_names(d)
      b = s
      while (b = enclosing(b, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode)) && !b.is_a?(Prism::DefNode)
        return true if (b.locals & names).any?
      end
      false
    end

    def passed_names(d)
      p = d.parameters or return []
      [*p.requireds, *p.optionals, *p.rest, *p.posts, *p.keywords, *p.keyword_rest].filter_map { _1.name if _1.respond_to?(:name) }
    end

    # 包んだメソッドが中身に渡す引数
    def forwarded(d) = passed_on(d)

    # --- ブロック ---

    # ブロックを書かない super は、メソッドが受け取ったブロックを渡す。次のメソッドがブロックを使うなら、受け取る変数を持たせる
    def pass_blocks
      @rewritten.each_key do |d|
        next unless nexts(owner(d), d.name).any? { |_, y| y.is_a?(Owner) && takes_block?(definition(y, d.name)) }
        next unless descendants(d).any? { super?(_1) && _1.block.nil? }

        b = d.parameters&.block
        raise GiveUp if b && descendants(d).any? { |x| x.class.name.match?(/LocalVariable\w*(?:Write|Target)/) && x.name == b.name }
        @blocks[d] = b&.name&.to_s || temp
      end
    end

    # --- 文面 ---

    def commit
      @rewritten.each do |d, fn|
        next unless fn == :root

        descendants(d).select { super?(_1) }.each do |s|
          as = s.is_a?(Prism::SuperNode) ? (s.arguments&.arguments || []).map(&:slice) : passed_on(d)
          raise GiveUp if as.any? { _1.start_with?(*(d.name == :initialize ? ["**", "&"] : ["*", "&"])) || _1.match?(/\A\w+: /) } || ROOT.fetch(d.name).call(as).nil?
        end
      end
      raise GiveUp if @none.value?(:s) && busy_class_name?
      @rewritten.each do |d, fn|
        name = @blocks[d]
        kind = @none[d]
        descendants(d).select { super?(_1) }.each { |s| @edits[s] = -> { super_text(s, d, fn, name, kind) } }
      end
      [*@rewritten.keys, *@renamed.keys].uniq(&:__id__).each do |d|
        renamed = @renamed.key?(d)
        block = @blocks[d]
        uses = takes_block?(d)
        extra = @extra[d]
        next if !renamed && (block.nil? || d.parameters&.block)

        outer = temp if renamed && uses && !d.parameters&.block
        @edits[d] = -> { def_text(d, renamed ? inner_name(owner(d), d.name) : nil, block, outer, extra) }
      end
    end

    # 呼び先のない `super(…)` の引数。キーワードは Hash にして、書いた順に読むだけにする
    def unsent(s) = s.arguments.arguments.map { |a| a.is_a?(Prism::KeywordHashNode) ? hash_text(a.elements) : text(a) }.join(", ")

    def super_text(s, d, fn, blk, kind)
      args = if s.is_a?(Prism::ForwardingSuperNode) then passed_on(d).join(", ")
             elsif s.arguments then render(s.arguments.location.start_offset, s.arguments.location.end_offset, [s.arguments])
             else ""
             end
      return root_text(s, d, args) if fn == :root
      return "(#{"[#{unsent(s)}]; " if s.is_a?(Prism::SuperNode) && s.arguments}raise(NoMethodError, \"super: no superclass method '#{d.name}' for #{{ i: 'an instance of #{self.class}', s: 'class #{self.name}', main: "main" }[kind]}\"))" if fn == :none

      used = nexts(owner(d), d.name).any? { |_, y| takes_block?(definition(y, d.name)) }
      given = s.block.nil? && blk ? "&#{blk}" : kept_block(s, d, used)
      amp, body = given&.start_with?("&") ? [given, nil] : [nil, given]
      "#{fn}(#{[*(args unless args.empty?), *amp].join(", ")})#{body}"
    end

    # 組み込みのメソッドを呼ぶ super
    def root_text(s, d, args)
      as = s.is_a?(Prism::SuperNode) ? (s.arguments&.arguments || []).map { text(_1) } : passed_on(d)
      reads = s.is_a?(Prism::ForwardingSuperNode) || (s.arguments&.arguments || []).all? { read_only?(_1) || (_1.is_a?(Prism::SplatNode) && read_only?(_1.expression)) }
      # 引数は1度だけ求める
      return "((#{t = temp} = [#{args}]).empty? ? nil : raise(ArgumentError, \"wrong number of arguments (given \#{#{t}.size}, expected 0)\"))" if d.name == :initialize && !reads

      out = ROOT.fetch(d.name).call(as)
      return "(#{out})" if reads || out.include?("equal?")

      "([#{args}]; #{out})"
    end

    # fn が nil でなければ、中身を fn にして、もとの名前と extra の名前からそれを呼ぶ
    def def_text(d, fn, block, outer, extra)
      ps = d.parameters
      at = d.name_loc.end_offset
      list = ps ? render(ps.location.start_offset, ps.location.end_offset, [ps]) : "".b
      rest = d.rparen_loc ? d.rparen_loc.end_offset : (ps ? ps.location.end_offset : at)
      add = ->(l, b) { b && ps&.block.nil? ? [*(l unless l.empty?), "&#{b}"].join(", ") : l }
      me = d.receiver ? "self." : ""
      out = "def #{me}#{fn || d.name}(#{add.(list, block)})".b + render(rest, d.location.end_offset, [d.body].compact)
      return out if fn.nil?

      b = ps&.block ? ps.block.name : outer
      call = "#{fn}(#{[*forwarded(d), *("&#{b}" if b)].join(", ")})"
      flat = list.gsub(/\s*\n\s*/n, " ")
      [d.name, *extra].each { |n| out << "; def #{me}#{n}(#{add.(flat, outer)}); #{call}; end".b }
      out
    end
  end
end
