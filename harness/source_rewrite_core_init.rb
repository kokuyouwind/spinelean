# frozen_string_literal: true

module SourceRewrite
  # 組み込みのクラスの initialize を、`prepend M` や開き直しで置き換える形（docs/decisions/2026-12-25-core-initialize.md）。
  #
  #   module Sized; def initialize(d = 3, capacity: 1) = super; end
  #   Hash.prepend(Sized)
  #   Hash.new(5)
  #
  # `new` は、空の値を作って、いちばん外の initialize に渡す。super は、その内側の initialize か、組み込みの initialize の代わりの文面になる。
  #
  #   def __sr_init_Hash_1(__sr_o, d = 3, capacity: 1) = (capacity; __sr_o.default = d)
  #   ((t = {}); __sr_init_Hash_1(t, 5); t)
  #
  # 重なりは実行中に増えるので、いま何枚あるかを `$__sr_init_Hash` に持ち、`new` はそれを見て選ぶ。
  class CoreInitPass < Pass
    include Prelude

    KINDS = { Array: "[]", Hash: "{}", String: "String.new", Range: "[nil]" }.freeze
    SELF = "#{PREFIX}o".freeze

    # initialize の1枚。node は def、at はそれが効きはじめる文
    Layer = Struct.new(:klass, :node, :at, :index, :own)

    private

    def plan
      return unless code.match?(/\binitialize\b/n) && code.match?(/\b(?:Array|Hash|String|Range)\b/n)

      @drops = Hash.new { |h, k| h[k] = [] }.compare_by_identity
      found = KINDS.keys.to_h { |k| [k, layers_of(k)] }.reject { |_, ls| ls.empty? }
      return if found.empty?

      check_file(found.keys)
      @layers = found
      found.each_value { |ls| ls.each { |l| layer(l) } }
      starts
      strip_modules
      @nodes.grep(Prism::CallNode).each { |n| new_call(n) if n.name == :new && found.key?(class_of(n.receiver)) }
      @edits.each_value { |e| instance_exec(&e) }
      prepend_definitions { definitions }
    rescue GiveUp
      @edits.clear
    end

    def class_of(n)
      return n.name if n.is_a?(Prism::ConstantReadNode)

      n.name if n.is_a?(Prism::ConstantPathNode) && n.parent.nil?
    end

    def top?(n) = @parent[n].is_a?(Prism::StatementsNode) && @parent[@parent[n]].is_a?(Prism::ProgramNode)

    def body_of(c) = c.body.is_a?(Prism::StatementsNode) ? c.body.body : c.body.nil? ? [] : raise(GiveUp)

    def initializer?(d) = d.is_a?(Prism::DefNode) && d.name == :initialize && d.receiver.nil?

    # K の initialize を変える文を、動く順に並べる
    def layers_of(k)
      changes = []
      tops.each do |s|
        if s.is_a?(Prism::CallNode) && s.name == :prepend && class_of(s.receiver) == k then changes.concat(prepended(s, k, s))
        elsif s.is_a?(Prism::ClassNode) && s.name == k && s.constant_path.is_a?(Prism::ConstantReadNode)
          raise GiveUp if s.body && !s.body.is_a?(Prism::StatementsNode)

          body_of(s).each do |x|
            if initializer?(x) then changes << Layer.new(k, x, s, nil, true)
            elsif x.is_a?(Prism::CallNode) && x.name == :prepend && x.receiver.nil? then changes.concat(prepended(x, k, s))
            end
          end
        end
      end
      changes
    end

    def tops = @root.statements.body

    # `prepend M` が足す initialize。ほかの def もある M は、`prepend M` を残す
    def prepended(s, k, at)
      as = s.arguments&.arguments || []
      as.reverse.flat_map do |a|
        c = module_of(a) or next []
        ds = body_of(c)
        next [] if ds.none? { |d| initializer?(d) }
        raise GiveUp unless s.block.nil? && ds.all? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? } && ds.count { |d| initializer?(d) } == 1 && as.size == 1

        @drops[s] << a if ds.all? { |d| initializer?(d) }
        (@modules ||= []) << c
        [Layer.new(k, ds.find { |d| initializer?(d) }, at, nil, false)]
      end
    end

    # 1度だけ書いた、前にあるモジュールか、その場の `Module.new { … }`
    def module_of(a)
      if a.is_a?(Prism::CallNode) && a.name == :new && class_of(a.receiver) == :Module && a.block.is_a?(Prism::BlockNode) && a.block.parameters.nil?
        return a.block
      end
      return unless a.is_a?(Prism::ConstantReadNode)

      cs = @nodes.of(Prism::ModuleNode, Prism::ClassNode).select { |n| (n.is_a?(Prism::ModuleNode) || n.is_a?(Prism::ClassNode)) && n.name == a.name }
      return if cs.none? { |c| body_of(c).any? { |d| initializer?(d) } }
      raise GiveUp unless cs.size == 1 && top?(cs[0]) && cs[0].is_a?(Prism::ModuleNode) && cs[0].location.start_offset < a.location.start_offset
      # M を、値としても、ほかのクラスにも使わないこと
      raise GiveUp if @nodes.grep(Prism::ConstantReadNode).count { |n| n.name == a.name } != 2

      cs[0]
    end

    UNSEEN = /\b(?:refine|protected|using|allocate|ancestors|instance_method|method_defined\?|private_method_defined\?|included_modules|include\?\s*\(?[A-Z]|instance_methods|method_added|prepended|initialize_copy|super_method|class_eval|class_exec|instance_eval|instance_exec|module_eval|const_get|Marshal|ObjectSpace|TracePoint|alias_method|define_method|undef_method|remove_method|binding|eval)\b/n

    def check_file(ks)
      # `__sr_1` は、前の段が値を置いた変数
      raise GiveUp if code.match?(UNSEEN) || code.gsub(/#{PREFIX}\d+\b/n, "").include?(PREFIX)

      @nodes.of(Prism::ClassNode, Prism::DefNode, Prism::CallNode, Prism::SymbolNode, Prism::ConstantReadNode).each do |n|
        case n
        when Prism::ClassNode
          raise GiveUp if n.superclass && (ks & [class_of(n.superclass)]).any?
          raise GiveUp if ks.include?(n.name) && !(top?(n) && n.constant_path.is_a?(Prism::ConstantReadNode))
        when Prism::DefNode
          raise GiveUp if n.name == :new && (ks.include?(class_of(n.receiver)) || ks.include?(enclosing(n, Prism::ClassNode)&.name))
          raise GiveUp if initializer?(n) && enclosing(n, Prism::ClassNode, Prism::ModuleNode).then { |c| c.nil? ? !@parent[@parent[n]].is_a?(Prism::BlockNode) : %i[Object Kernel BasicObject].include?(c.name) }
          # 足す文面が呼ぶメソッド
          raise GiveUp if %i[replace default= default_proc= clear nil? equal? == raise keys - size map join inspect empty? [] key? force_encoding call class >=].include?(n.name) && CORE_NAMES.include?(enclosing(n, Prism::ClassNode, Prism::ModuleNode)&.name || :Object)
        when Prism::CallNode
          # クラスを値にして new を呼ぶ形
          raise GiveUp if n.name == :new && !n.receiver.nil? && !n.receiver.is_a?(Prism::ConstantReadNode) && class_of(n.receiver).nil? && !n.receiver.is_a?(Prism::ConstantPathNode)
          raise GiveUp if n.name == :new && n.receiver.nil? && ks.include?(enclosing(n, Prism::ClassNode)&.name)
        when Prism::SymbolNode then raise GiveUp if %w[new initialize].include?(n.unescaped)
        when Prism::ConstantReadNode
          next unless ks.include?(n.name)

          up = @parent[n]
          up = @parent[up] if up.is_a?(Prism::ArgumentsNode)
          raise GiveUp if up.is_a?(Prism::ConstantWriteNode) || up.is_a?(Prism::LocalVariableWriteNode) || (up.is_a?(Prism::CallNode) && up.arguments&.arguments&.include?(n) && !%i[is_a? kind_of? instance_of? === ==].include?(up.name))
        end
      end
    end

    # --- 1枚の関数 ---

    def name_of(l) = "#{PREFIX}init_#{l.klass}_#{number(l)}"

    def number(l) = @layers[l.klass].index { _1.equal?(l) } + 1

    # l の super が届く先。prepend した層なら1つ前の prepend、なければ開き直した def。その def も、どれかが動いていれば
    def layer(l)
      d = l.node
      inside = descendants(d) - [d]
      raise GiveUp if heredocs_in?(d) || inside.any? do |x|
        case x
        when Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::RetryNode then true
        when Prism::SelfNode then l.klass == :Range || !@parent[x].is_a?(Prism::CallNode) && !@parent[x].is_a?(Prism::ArgumentsNode)
        when Prism::CallNode then x.receiver.nil? && !plain_function?(x, d)
        else x.class.name.match?(/InstanceVariable|ClassVariable/)
        end
      end
      inside.each do |x|
        case x
        when Prism::SelfNode then @edits[x] = -> { SELF }
        when Prism::SuperNode, Prism::ForwardingSuperNode then super_call(l, x)
        end
      end
    end

    def plain_function?(x, d)
      return true if x.name == :block_given?
      return false if x.variable_call? && KINDS.each_key.any? { |k| Object.const_get(k).method_defined?(x.name) }

      Object.private_method_defined?(x.name) && !%i[binding eval method].include?(x.name) && !KINDS.each_key.any? { |k| Object.const_get(k).public_method_defined?(x.name) } || @nodes.grep(Prism::DefNode).any? { |t| t.name == x.name && t.receiver.nil? && top?(t) }
    end

    # super が渡す引数。[文面, 値の数（決まらなければ nil）, キーワードの並び（名前か :any）, ブロックの文面]
    Given = Struct.new(:values, :keywords, :block, :any, :rest)

    def super_call(l, x)
      g = x.is_a?(Prism::SuperNode) ? written(x) : passed(l.node.parameters)
      if x.block.is_a?(Prism::BlockNode) then block = x.block
      elsif g.block.nil? && l.node.parameters&.block&.name then g.block = "&#{l.node.parameters.block.name}"
      elsif g.block.nil? && takes_block?(l) then g.block = "&#{PREFIX}b"
      end
      raise GiveUp if block && l.klass != :Array
      @edits[x] = lambda do
        inner = g.values.map { |v| v.is_a?(String) ? v : text(v) }
        keys = g.keywords.map { |v| v.is_a?(String) ? v : text(v) }
        next_layers(l, inner, keys, block ? "{#{render(block.opening_loc.end_offset, block.closing_loc.start_offset, [block.parameters, block.body].compact)}}" : g.block)
      end
    end

    # 名前のないブロックを受け取る層。new にブロックを渡すファイルだけ
    def takes_block?(l) = l.node.parameters&.block.nil? && blocks_passed?(l.klass)

    def blocks_passed?(k) = @nodes.grep(Prism::CallNode).any? { |n| n.name == :new && class_of(n.receiver) == k && n.block }

    def written(x)
      as = x.arguments&.arguments.to_a.dup
      raise GiveUp if as.any?(Prism::ForwardingArgumentsNode)

      ks = as.last.is_a?(Prism::KeywordHashNode) ? as.pop.elements : []
      b = "&#{x.block.expression ? text(x.block.expression) : raise(GiveUp)}" if x.block.is_a?(Prism::BlockArgumentNode)
      Given.new(as, ks, b)
    end

    def passed(ps)
      return Given.new([], [], nil) if ps.nil?
      raise GiveUp if ps.posts.any? || ps.requireds.any? { !_1.is_a?(Prism::RequiredParameterNode) } || (ps.rest && (!ps.rest.is_a?(Prism::RestParameterNode) || ps.rest.name.nil?)) || (ps.keyword_rest && (!ps.keyword_rest.is_a?(Prism::KeywordRestParameterNode) || ps.keyword_rest.name.nil?)) || (ps.block && ps.block.name.nil?)

      Given.new((ps.requireds + ps.optionals).map { _1.name.to_s } + (ps.rest ? ["*#{ps.rest.name}"] : []),
                ps.keywords.map { "#{_1.name}: #{_1.name}" } + (ps.keyword_rest ? ["**#{ps.keyword_rest.name}"] : []), ps.block && "&#{ps.block.name}")
    end

    # l の内側。開き直した def は、後から書いたものほど優先し、prepend より内側にある
    def next_layers(l, values, keys, block)
      ls = @layers[l.klass]
      unless l.own
        up = ls.first(number(l) - 1).reverse.find { !_1.own }
        return invoke(up, values, keys, block) if up
      end
      return object_initialize(values, keys) if l.own

      own = ls.select(&:own)
      out = native(l.klass, values, keys, block)
      own.each { |o| out = "(#{state(l.klass)} >= #{number(o)} ? #{invoke(o, values, keys, block)} : #{out})" }
      out
    end

    # 開き直した def の super は、組み込みの initialize ではなく Object の initialize に届く。引数は受け取らない
    def object_initialize(values, keys)
      raise GiveUp if keys.any? { splat?(_1) }

      r = temp
      "(#{r} = [#{[*values, *("{#{keys.join(", ")}}" if keys.any?)].join(", ")}]; raise(ArgumentError, \"wrong number of arguments (given \#{#{r}.size}, expected 0)\") unless #{r}.empty?)"
    end

    def invoke(l, values, keys, block, target = SELF)
      ps = l.node.parameters
      n = values.size if values.none? { splat?(_1) }
      low = ps ? ps.requireds.size + ps.posts.size : 0
      high = ps&.rest ? nil : low + (ps ? ps.optionals.size : 0)
      if keys.any? && (ps.nil? || ps.keywords.empty? && ps.keyword_rest.nil?)
        return as_value(values, keys) { |vs| invoke(l, vs, [], block, target) }
      end
      # 受け手を引数にしたぶん、数の合わないときの文面がずれるので、呼ぶ前に数を見る
      if n.nil? && (high || low.positive?)
        raise GiveUp if high.nil?

        r = temp
        return "(#{r} = [#{values.join(", ")}]; #{by_count("*#{r}", high, low) { |vs| invoke(l, vs, keys, block, target) }})"
      end
      if n && (n < low || (high && n > high))
        want = high.nil? ? "#{low}+" : low == high ? low.to_s : "#{low}..#{high}"
        return "(#{[*values, *("{#{keys.join(", ")}}" if keys.any?)].map { "(#{_1})" }.push("raise(ArgumentError, \"wrong number of arguments (given #{n}, expected #{want})\")").join("; ")})"
      end
      block = nil unless blocks_passed?(l.klass)
      "#{name_of(l)}(#{[target, *values, *keys, *block].join(", ")})"
    end

    def splat?(t) = t.start_with?("*")

    # キーワードを受け取らないメソッドには、キーワードが1つの Hash として渡る。中身のない `**h` は渡らない
    def as_value(values, keys)
      return yield([*values, "{#{keys.join(", ")}}"]) unless keys.any? { splat?(_1) }

      ts = values.map { temp }
      h = temp
      kept = values.each_with_index.map { |v, i| splat?(v) ? "*#{ts[i]}" : ts[i] }
      head = values.each_with_index.map { |v, i| "#{ts[i]} = #{splat?(v) ? "[#{v}]" : "(#{v})"}; " }.join
      "(#{head}#{h} = {#{keys.join(", ")}}; #{h}.empty? ? #{yield(kept)} : #{yield([*kept, h])})"
    end

    # 組み込みの initialize。引数の数が合わなければ例外
    def native(k, values, keys, block, target = SELF)
      case k
      when :Range
        raise GiveUp if keys.any? || values.any? { splat?(_1) } || !values.size.between?(2, 3) || (values.size == 3 && !%w[true false nil].include?(values[2]))
        return "(#{target}[0] = ((#{values[0]})#{values[2] == "true" ? "..." : ".."}(#{values[1]})))"
      when :String
        raise GiveUp if values.size > 1
        if keys.any?
          v, h = temp, temp
          text = values.empty? ? "#{v} = nil" : "#{v} = #{splat?(values[0]) ? "[#{values[0]}]" : "(#{values[0]})"}"
          fill = splat?(values[0].to_s) ? by_count("*#{v}", 1) { |vs| vs.empty? ? "nil" : "#{target}.replace(#{vs[0]})" } : values.empty? ? "nil" : "#{target}.replace(#{v})"
          return "(#{text}; #{h} = {#{keys.join(", ")}}; #{help(:keys)}(#{h}, [:encoding, :capacity]); #{fill}; #{target}.force_encoding(#{h}[:encoding]) unless #{h}[:encoding].nil?)"
        end
        return "#{target}.replace(String.new(#{values.join(", ")}))" if values.none? { splat?(_1) }

        return by_count(values[0], 1) { |vs| vs.empty? ? "nil" : "#{target}.replace(#{vs[0]})" }
      when :Array
        # Array はキーワードを受け取らないので、Hash が値として渡る。空の **h は渡らない
        return as_value(values, keys) { |vs| native(k, vs, [], block, target) } if keys.any?

        given = block&.start_with?("{") ? block : nil
        fill = lambda do |vs|
          next "#{target}.clear" if vs.empty?
          next "#{target}.replace(Array.new(#{vs.join(", ")})#{" #{given}" if given})" if block.nil? || (given && vs.size == 1)

          # ブロックがあれば、2つ目の値は使わない。1つ目が数でないときの例外は、値が2つのときの文面になる
          sized = vs.map { temp }
          head = sized.zip(vs).map { |t, v| "#{t} = (#{v}); " }.join
          both = "Array.new(#{sized.join(", ")})"
          next "(#{head}#{both}; #{target}.replace(Array.new(#{sized[0]}) #{given}))" if given

          b = block.delete_prefix("&")
          raise GiveUp unless b.match?(/\A\w+\z/)
          "(#{head}#{target}.replace(#{b}.nil? ? #{both} : #{"(#{both}; " if vs.size > 1}Array.new(#{sized[0]}) { |i| #{b}.call(i) }#{")" if vs.size > 1}))"
        end
        return by_count(values[0], 2, &fill) if values.size == 1 && splat?(values[0])
        if values.size == 2 && splat?(values[0]) && !splat?(values[1])
          r = temp
          return "(#{r} = [#{values.join(", ")}]; #{by_count("*#{r}", 2, &fill)})"
        end
        raise GiveUp if values.any? { splat?(_1) }
        return "(#{values.map { "(#{_1}); " }.join}raise(ArgumentError, \"wrong number of arguments (given #{values.size}, expected 0..2)\"))" if values.size > 2

        return fill.call(values)
      when :Hash
        head, checks = hash_keys(keys)
        raise GiveUp if block&.start_with?("{")
        b = block&.delete_prefix("&")
        raise GiveUp unless b.nil? || b.match?(/\A\w+\z/)
        fill = lambda do |vs|
          next "(#{target}.default = #{vs[0] || "nil"})" if b.nil?
          vs.empty? ? "(#{b}.nil? ? (#{target}.default = nil) : (#{target}.default_proc = #{b}))" : "(#{b}.nil? ? (#{target}.default = #{vs[0]}) : raise(ArgumentError, \"wrong number of arguments (given 1, expected 0)\"))"
        end
        if values.size == 1 && splat?(values[0]) then "(#{head}#{checks}#{by_count(values[0], 1, &fill)})"
        else
          raise GiveUp if values.size > 1 || values.any? { splat?(_1) }

          v = temp
          "(#{"#{v} = (#{values[0]}); " if values.any?}#{head}#{checks}#{fill.call(values.empty? ? [] : [v])})"
        end
      end
    end

    # `*r` の数で分ける
    def by_count(splat, max, min = 0)
      r = splat.delete_prefix("*")
      raise GiveUp unless r.match?(/\A\w+\z/)

      "(#{(min..max).map { |n| "#{r}.size == #{n} ? #{yield((0...n).map { |i| "#{r}[#{i}]" })} : " }.join}raise(ArgumentError, \"wrong number of arguments (given \#{#{r}.size}, expected #{min == max ? min : "#{min}..#{max}"})\"))"
    end

    # Hash.new のキーワードは capacity だけ。[式を計算する文, 名前を調べる文]
    def hash_keys(keys)
      if keys.any? { splat?(_1) }
        h = temp
        return ["#{h} = {#{keys.join(", ")}}; ", "#{help(:keys)}(#{h}, [:capacity]); #{help(:capacity)}(#{h}); "]
      end
      names = keys.map { |k| k[/\A(\w+[?!]?):/, 1] || k[/\A"([^"\\#]*)":/, 1] || raise(GiveUp) }
      unknown = names.reject { _1 == "capacity" }.map { |x| x.to_sym.inspect }
      return ["", ""] if keys.empty?
      return ["{#{keys.join(", ")}}; ", ""] if keys.all? { _1.match?(/\Acapacity: *\d{1,6}\z/) }
      if unknown.empty?
        h = temp
        return ["#{h} = {#{keys.join(", ")}}; ", "#{help(:capacity)}(#{h}); "]
      end

      ["{#{keys.join(", ")}}; ", "raise(ArgumentError, #{"unknown keyword#{"s" if unknown.size > 1}: #{unknown.join(", ")}".dump}); "]
    end

    def help(name)
      (@used ||= []) << name
      "#{PREFIX}init_#{name}"
    end

    def state(k) = "$#{PREFIX}init_#{k}"

    # --- 呼び出しと、効きはじめる文 ---

    def new_call(n)
      k = class_of(n.receiver)
      raise GiveUp if n.safe_navigation? || heredocs_in?(n) || enclosing(n, Prism::DefNode).then { |d| d && @layers.values.flatten.any? { |l| l.node.equal?(d) } }

      as = n.arguments&.arguments&.dup || []
      raise GiveUp if as.any?(Prism::ForwardingArgumentsNode) || (n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression.nil?)
      ks = as.last.is_a?(Prism::KeywordHashNode) ? as.pop.elements : []
      o = temp
      @edits[n] = lambda do
        values = as.map { |a| text(a) }
        keys = ks.map { |e| text(e) }
        blk = n.block.is_a?(Prism::BlockNode) ? "&proc #{text(n.block)}" : (text(n.block) if n.block)
        ls = @layers[k]
        seen = known_state(n, ls)
        arms = (seen ? [seen] : (0..ls.size).to_a.reverse).to_h { |i| [i, start(k, ls.first(i), values, keys, blk, o) || started_plain(n, k, o)] }
        body = arms.map { |i, t| i.zero? || seen ? t : "#{state(k)} == #{i} ? #{t} : " }.join
        "(#{o} = #{KINDS[k]}; #{body}; #{o}#{"[0]" if k == :Range})"
      end
    end

    # 層 ls がある時の、いちばん外の initialize の呼び出し
    def start(k, ls, values, keys, block, target)
      return text_start(ls, values, keys, block, target) if k == :String

      chain_start(k, ls, values, keys, block, target)
    end

    # String.new は、キーワードがあれば initialize を呼ばずに String を作る。引数の数も、initialize より先に見る
    def text_start(ls, values, keys, block, target)
      return text_splat(ls, values, block, target) if values.any? { splat?(_1) } && keys.empty?
      raise GiveUp if values.any? { splat?(_1) }
      return "(#{[*values, *("{#{keys.join(", ")}}" if keys.any?)].map { "(#{_1}); " }.join}raise(ArgumentError, \"wrong number of arguments (given #{values.size}, expected 0..1)\"))" if values.size > 1
      return chain_start(:String, ls, values, [], block, target) if keys.empty?

      v, h = temp, temp
      strict = "#{help(:capacity)}(#{h}); raise(TypeError, \"no implicit conversion of nil into String\") if #{h}.key?(:encoding) && #{h}[:encoding].nil?; "
      plain = "(#{strict}#{native(:String, values.map { v }, ["**#{h}"], nil, target)})"
      chain = chain_start(:String, ls, values.map { v }, [], block, target)
      "(#{"#{v} = (#{values[0]}); " if values.any?}#{h} = {#{keys.join(", ")}}; #{h}.empty? ? #{chain} : #{plain})"
    end

    # `String.new(*a)`。引数の数は、a を配列にしてから見る
    def text_splat(ls, values, block, target)
      a = temp
      "(#{a} = [#{values.join(", ")}]; #{a}.size > 1 ? raise(ArgumentError, \"wrong number of arguments (given \#{#{a}.size}, expected 0..1)\") : #{chain_start(:String, ls, ["*#{a}"], [], block, target)})"
    end

    def chain_start(k, ls, values, keys, block, target)
      top = ls.reverse.find { !_1.own } || ls.last
      return invoke(top, values, keys, block, target) if top

      native(k, values, keys, block, target)
    rescue GiveUp
      raise if top
    end

    def started_plain(n, k, target) = "(#{target}#{"[0]" if k == :Range} = #{inner(n)})"

    # 呼び出し n が動くときの層の数。最後の変更より後に書いたか、トップレベルの文に直接書いたものなら、文面から決まる
    def known_state(n, ls)
      at = n.location.start_offset
      return ls.size if at > ls.last.at.location.end_offset
      return if enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::ClassNode, Prism::ModuleNode, Prism::BeginNode)

      ls.count { |l| l.at.location.end_offset < at }
    end

    # 層が増える文の後で、番号を進める。同じ文に2つ以上あれば、最後の番号にする
    def starts
      @layers.each do |k, ls|
        ls.group_by(&:at).each do |at, group|
          (@bumps ||= Hash.new { |h, x| h[x] = [] }.compare_by_identity)[at] << "#{state(k)} = #{number(group.last)}"
          group.select(&:own).each { |l| @edits[l.node] = -> { "\n" * l.node.slice.b.count("\n") } }
        end
      end
      @drops.each_key { |s| @edits[s] = -> { (top?(s) ? "nil" : "") + "\n" * s.slice.b.count("\n") } }
      @bumps.each do |at, sets|
        # 関数は、使うグローバル変数の代入より後に読めるように、効きはじめる文に置く
        fs = @layers.values.flatten.select { _1.at.equal?(at) }
        was = @edits[at]
        @edits[at] = -> { "#{fs.map { |l| function(l) }.join("; ")}; #{was ? instance_exec(&was) : inner(at)}; #{sets.join("; ")}".b }
      end
    end

    # 層にした initialize を、モジュールから外す
    def strip_modules
      (@modules || []).each do |c|
        next unless c.is_a?(Prism::ModuleNode)

        d = body_of(c).find { initializer?(_1) }
        @edits[d] = -> { "\n" * d.slice.b.count("\n") }
      end
    end

    # `capacity: c` の c を Integer にできないときの例外。変換が要る値と、大きい値は、意味論の対象外で止める
    CAPACITY = "def #{PREFIX}init_capacity(h); c = h.fetch(:capacity, 0); return if c.is_a?(Integer) && c < 1048576 && c > -1048576; " \
               "raise(TypeError, \"no implicit conversion from nil to integer\") if c.nil?; " \
               "raise(TypeError, \"no implicit conversion of \#{true == c ? \"true\" : false == c ? \"false\" : c.class} into Integer\") if true == c || false == c || [String, Symbol, Array, Hash].any? { |k| k == c.class }; " \
               "#{PREFIX}out_of_model(\"new with this capacity\"); end".freeze

    def definitions
      out = @layers.keys.map { |k| "#{state(k)} = 0" }
      out << "def #{PREFIX}init_keys(h, known); ks = h.keys - known; raise(ArgumentError, \"unknown keyword\#{\"s\" if ks.size > 1}: \#{ks.map { |k| k.inspect }.join(\", \")}\") unless ks.empty?; end" if @used&.include?(:keys)
      out << CAPACITY if @used&.include?(:capacity)
      "#{out.join("; ")}; "
    end

    def function(l)
      d = l.node
      ps = d.parameters ? text(d.parameters) : ""
      ps = [SELF, *(ps unless ps.empty?), *("&#{PREFIX}b" if takes_block?(l))].join(", ")
      body = d.body ? text(d.body) : "nil"
      one_line("def #{name_of(l)}(#{ps}); #{body}\nend".b)
    end
  end
end
