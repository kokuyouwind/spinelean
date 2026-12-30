# frozen_string_literal: true

module SourceRewrite
  # ふつうのクラスに書いた `to_int`・`to_str`・`to_hash`（docs/decisions/2026-12-25-argument-conversions.md）。
  #
  # `[1, 2].first(i)` は、i が Integer でなければ中で i.to_int を呼ぶ。意味論の組み込みはファイルのメソッドを呼ばないので、
  # メソッドの名前を __sr_to_int に変え、引数を渡す前に変換する。どのクラスの、どのメソッドの、どの引数を、どう変換するかは ConvertTable にある。
  #
  #   xs.first(i)  →  (t = xs; u = i; t.first(__sr_cv_first_1_0(t, u)))     # xs が配列で、i が to_int を持てば i.__sr_to_int
  #
  # 表にない組み込みのメソッドに変換を持つ値を渡すと、対象外で止まる。変換するところに漏れがあっても、違う値にはならない。
  module ConvertTable
    # 引数ごとの1文字: i は to_int、s は to_str、h は to_hash（変換できなければ TypeError）、S は to_str を持たなければそのまま、
    # e は正規表現か文字列（持たないときの文面が違う）、p は split の区切り、n と o は index と rindex の探す文字列、w は文字列の `s[i] = v` の v、
    # r は to_hash があればそれ、なければ to_str、m は to_str があればそれ、なければ to_int、- は変換しない、x は表にない。
    # c は文字列と大小を比べる相手、b は between? の2つ目。後ろの * は、最後の字を残りの引数にくり返す。先頭の ! は、凍結を変換より前に調べる。
    # 先頭の > は引数を左から、< は右から順に変換する（どちらもなければ、変換する引数が2つ以上のとき対象外）
    def self.table(text) = text.split.to_h { |e| e.split(":", 2).then { |m, ks| [m.to_sym, ks.split(",")] } }

    ARRAY = table("first:i last:i take:i drop:i at:i min:i max:i min_by:i max_by:i rotate:i cycle:i each_slice:i each_cons:i flatten:i
                   values_at:>i* delete_at:i fetch:i,i- []:i,>ii slice:i,>ii []=:!i-,!>ii- insert:!i-* fill:-,-i,>-ii pop:!i shift:!i rotate!:i slice!:!i,!>ii dig:i *:m").freeze
    STRING = table("+:s *:i []:i,<ii slice:i,<ii start_with?:s end_with?:s include?:s index:s,<ni rindex:s,<oi byteindex:s <=>:S <:c <=:c >:c >=:c between?:>cb partition:e rpartition:e
                    split:e,<pi ljust:i,>is rjust:i,>is center:i,>is prepend:!s insert:>is replace:!s casecmp:S casecmp?:S count:>s* delete:>s* squeeze:>s* tr:>ss tr_s:>ss delete_prefix:s
                    delete_suffix:s delete_prefix!:!s delete_suffix!:!s byteslice:i,>ii getbyte:i sub:e,<er gsub:e,<er sub!:e,<er gsub!:!e,!<er
                    strip:>s* lstrip:>s* rstrip:>s* strip!:!>s* lstrip!:!>s* rstrip!:!>s* sum:i unpack:s unpack1:s chomp:s chomp!:!s
                    lines:s each_line:s to_i:i match:e,>ei match?:e,>ei scan:e <<:s concat:!s []=:iw,<iiw").freeze
    INTEGER = table("chr:E []:i <<:i >>:i to_s:i digits:i round:i floor:i ceil:i truncate:i").freeze
    FLOAT = table("round:i floor:i ceil:i truncate:i").freeze
    RATIONAL = table("round:d floor:d ceil:d truncate:d").freeze
    HASH = table("merge:>h* merge!:!>h* update:!>h* replace:!h transform_keys:h transform_keys!:h <:h <=:h >:h >=:h").freeze
    RANGE = table("last:i each_slice:i each_cons:i take:i drop:i cycle:i").freeze
    SYMBOL = table("[]:i,<ii slice:i,<ii start_with?:s end_with?:s match:e,>ei match?:e,>ei").freeze
    PROC = table("curry:i").freeze
    REGEXP = table("match:s,<si match?:s,<si =~:s !~:s ===:S").freeze
    TABLE = { Array: ARRAY, String: STRING, Integer: INTEGER, Float: FLOAT, Rational: RATIONAL, Hash: HASH, Range: RANGE, Symbol: SYMBOL, Proc: PROC, Regexp: REGEXP }.freeze

    # 変換しないとわかっているもの（このファイルが `==`・`<=>`・`coerce`・`to_ary` を定義していても、ほかの段が読む）
    OBJECT = %i[== != === equal? eql? =~ !~ is_a? kind_of? instance_of? <=> tap then].freeze
    NUMBER = %i[+ - * / % ** & | ^ < > <= >= div modulo divmod fdiv remainder].freeze
    PASS = {
      Array: OBJECT + %i[<< push append unshift prepend include? member? index find_index rindex delete count + - & | concat replace product zip union difference intersection intersect? assoc rassoc
                         none? any? all? one? each_with_object each_entry inject reduce],
      String: OBJECT, Integer: OBJECT + NUMBER, Float: OBJECT + NUMBER, Rational: OBJECT + NUMBER, Complex: OBJECT + NUMBER,
      Hash: OBJECT + %i[[] []= store fetch key? has_key? include? member? value? has_value? key delete default default= assoc rassoc values_at fetch_values slice except any? all? none? one? count
                        find_index each_with_object each_entry],
      Range: OBJECT, Symbol: OBJECT, NilClass: OBJECT + %i[& | ^], TrueClass: OBJECT + %i[& | ^], FalseClass: OBJECT + %i[& | ^],
      Proc: OBJECT + %i[call yield []], Enumerator: OBJECT + %i[each_with_object with_object], Set: OBJECT + %i[<< add add? include? member? delete delete? contain?], Struct: OBJECT, Regexp: OBJECT, MatchData: OBJECT, Exception: OBJECT, Data: OBJECT
    }.freeze
    # `is_a?` で調べられないので、クラスの名前で調べるクラス。ファイルに出てきそうなときだけ考える
    BY_NAME = { MatchData: /\bmatch\b|=~|\$~|\blast_match\b/n, Regexp: %r{\bRegexp\b|/|%r}n }.freeze
    # 文字列・正規表現・Range・Integer も受け取るもの。組み込みの値が違うときの TypeError は、意味論が調べる
    LOOSE = %i[[] []= slice slice! byteslice fill << concat values_at].freeze
    # 変換を持たない組み込みのクラス
    WRONG = { to_int: %w[String Symbol Array Hash Range Proc], to_str: %w[Integer Float Symbol Array Hash Range Proc], to_hash: %w[Integer Float String Symbol Array Range Proc] }.freeze

    # 変換の前に文字列の長さか中身を読むもの。変換が文字列を書き換えたら読まない
    BEFORE = %i[delete squeeze tr tr_s sub sub! gsub! strip lstrip rstrip strip! lstrip! rstrip! lines each_line rindex rpartition].freeze

    # 文字の集まり（`a-z`）を並べて渡すもの
    SETS = %i[count delete delete! squeeze squeeze! strip lstrip rstrip strip! lstrip! rstrip!].freeze

    # 正規表現を渡すと、要素と比べるときに要素を変換するもの
    PATTERNS = %i[grep grep_v any? all? none? one? slice_before slice_after].freeze

    # 表にないクラス（Method・Fiber・Queue など）でも、値をそのまま渡すもの
    NEUTRAL = %i[call yield === resume transfer push enq add <<].freeze

    # ブロックがないと、変換を後で行う Enumerator を返すもの
    BLOCKS = %i[cycle each_slice each_cons each_line min_by max_by].freeze

    def self.kinds(owner, name, argc)
      forms = TABLE[owner]&.[](name) or return nil
      forms.each do |f|
        ks = f.delete("!><")
        return ks.chop + ks[-2] * (argc - ks.size + 1) if ks.end_with?("*") && argc >= ks.size - 1
        return ks if ks.size == argc
      end
      nil
    end

    def self.form(owner, name, argc) = TABLE[owner]&.[](name)&.find { |f| (k = f.delete("!><")).size == argc || k.end_with?("*") && argc >= k.size - 1 }.to_s
  end

  class ConvertPass < Pass
    include Prelude

    NAMES = %i[to_int to_str to_hash].freeze
    CV = "#{PREFIX}cv"
    KINDS = { "to_int" => "Integer", "to_str" => "String", "to_hash" => "Hash" }.freeze
    REFLECTION = /\b(?:method_missing|respond_to_missing\?|instance_methods?|public_methods?|method_defined\?|methods|define_method|undef|undef_method|remove_method|refine|
                       instance_eval|instance_exec|class_eval|module_eval|class_exec|eval|binding|ObjectSpace|Ractor)(?!\w)/xn
    # 定数でも変数でもない受け手のないメソッドのうち、引数を変換しないもの
    PLAIN_FUNCTIONS = %i[puts p print pp require lambda proc loop attr_reader attr_writer attr_accessor private public protected private_class_method public_class_method module_function private_constant
                         include extend prepend block_given? catch throw Array Float binding freeze warn].freeze
    # 名前か文面を受け取るもの。変換を持つ値を渡す形は読まない
    NAMING = %i[send __send__ public_send instance_variable_get instance_variable_set instance_variable_defined? method public_method const_get define_singleton_method].freeze
    # 要素か、配列の引数の要素を変換するもの
    ELEMENTS = %i[pack sum format sprintf % inject reduce].freeze
    # 変換を持つ値にならない呼び出し
    PLAIN = %i[inspect to_s to_sym to_i to_f size length count join class name nil? empty? include? equal? is_a? kind_of? instance_of? ! == != < > <= >= frozen? object_id hash
               to_a keys values lines chars bytes split format sprintf ord].freeze

    private

    def plan
      @defs = @nodes.of(Prism::DefNode, Prism::AliasMethodNode, Prism::CallNode).select { |n| converter(n) }
      return if @defs.empty?
      # 例外を表示するときの変換は、例外の外側で起きる
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |n| %i[message detailed_message full_message].include?(n.name) }
      raise GiveUp if code.match?(REFLECTION) || helpers_redefined? || first_statement.nil? || core_opened? || !@defs.all? { |d| plain_owner?(d) }

      @names = @defs.map { converter(_1) }.uniq
      @used = {}
      @wraps = {}.compare_by_identity
      @nodes.each { |n| visit(n) }
      @wraps.each { |n, f| (was = @edits[n]) ? @edits[n] = -> { f.call(instance_exec(&was)) } : @edits[n] = -> { f.call(inner(n)) } }
      prepend_definitions { helpers }
    rescue GiveUp
      @edits.clear
    end

    # 変換のメソッドを作る def か alias なら、その名前
    def converter(n)
      case n
      when Prism::DefNode then n.name if NAMES.include?(n.name)
      when Prism::AliasMethodNode then n.new_name.then { |s| s.unescaped.to_sym if s.is_a?(Prism::SymbolNode) && NAMES.include?(s.unescaped.to_sym) }
      when Prism::CallNode
        s = n.arguments&.arguments&.first
        s.unescaped.to_sym if n.name == :alias_method && n.receiver.nil? && s.is_a?(Prism::SymbolNode) && NAMES.include?(s.unescaped.to_sym)
      end
    end

    # 組み込みのクラスを開いたか、組み込みのクラスを継承して、変換する引数を受け取るメソッドを自分で定義するか、`super` で渡すか
    def core_opened?
      @nodes.any? do |n|
        next CORE_NAMES.include?(n.name) if n.is_a?(Prism::ModuleNode)
        next false unless n.is_a?(Prism::ClassNode)
        next CORE_NAMES.include?(n.name) && !added_only?(n) if n.superclass.nil?

        up = n.superclass
        up.is_a?(Prism::ConstantReadNode) && ConvertTable::TABLE.key?(up.name) &&
          descendants(n).any? { |d| d.is_a?(Prism::SuperNode) || d.is_a?(Prism::ForwardingSuperNode) || (d.is_a?(Prism::DefNode) && up_method?(up.name, d.name)) || (d.is_a?(Prism::CallNode) && d.receiver.nil? && d.arguments && up_method?(up.name, d.name)) }
      end
    end

    # 組み込みのクラスを開いて、そのクラスにない名前の def だけを足し、中で引数を渡す受け手のない呼び出しと super がないか
    def added_only?(c)
      return false unless c.constant_path.is_a?(Prism::ConstantReadNode) && (k = Object.const_get(c.name)).is_a?(Class) && !CORE_ERRORS.include?(c.name)
      return false unless [Array, String, Integer, Float, Symbol, Hash].include?(k) && c.body.is_a?(Prism::StatementsNode) && c.body.body.all? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? && !k.method_defined?(d.name) && !k.private_method_defined?(d.name) && !NAMES.include?(d.name) }

      descendants(c).none? { |d| d.is_a?(Prism::SuperNode) || d.is_a?(Prism::ForwardingSuperNode) || d.is_a?(Prism::CallNode) && d.receiver.nil? && !d.arguments.nil? }
    end

    def up_method?(owner, name) = Object.const_get(owner).method_defined?(name) && !Object.method_defined?(name)

    def plain_owner?(d)
      c = home(d)
      c && !later?(d, c) && !(d.is_a?(Prism::DefNode) && (d.receiver && !d.receiver.is_a?(Prism::SelfNode) || needs_arguments?(d.parameters))) && @parent[@parent[d]].equal?(c) && !CORE_NAMES.include?(c.name) && !c.slice.match?(/\b(?:private|protected)\b/) &&
        (c.is_a?(Prism::ModuleNode) || c.superclass.nil? || (c.superclass.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.superclass.name))) &&
        (converter(d) == :to_int || !equality?(c) && !(comparable?(c) && compares?))
    end

    # Comparable の `==` は、このクラスの `<=>` を呼ぶ
    def comparable?(c) = code.match?(/\bComparable\b/n) && @nodes.grep(Prism::DefNode).any? { |d| d.name == :<=> } && (c.is_a?(Prism::ModuleNode) || !@nodes.grep(Prism::CallNode).select { |n| n.arguments&.arguments&.any? { |a| a.slice == "Comparable" } }.all? { |n| (k = home(n)).is_a?(Prism::ClassNode) && !line(c).include?(k.name) })

    # 文字列と、変換を持つ値を `==` で比べうるか
    COMPARING = %i[== != === include? member? index find_index rindex delete count - & | uniq assoc rassoc key value? has_value? key? any? all? none? one? grep grep_v difference union intersection intersect? eql? casecmp? start_with? end_with? delete_if].freeze
    def compares?
      @nodes.any? do |n|
        case n
        when Prism::CallNode then COMPARING.include?(n.name) && !(plain?(n.receiver) && n.arguments&.arguments&.all? { plain?(_1) })
        when Prism::SymbolNode then COMPARING.include?(n.unescaped.to_sym)
        when Prism::CaseNode then !(n.predicate.nil? || plain?(n.predicate)) && n.conditions.any? { |w| w.conditions.any? { |c| !c.is_a?(Prism::ConstantReadNode) } }
        when Prism::InNode, Prism::MatchPredicateNode, Prism::MatchRequiredNode then descendants(n.pattern).any? { |x| [Prism::StringNode, Prism::PinnedVariableNode, Prism::PinnedExpressionNode, Prism::InterpolatedStringNode].any? { |k| x.is_a?(k) } }
        end
      end
    end

    # クラスを開き直して足した変換か。足す前の呼び出しは、変換を見つけない
    def later?(d, c)
      first = @nodes.find { |k| k.instance_of?(c.class) && k.name == c.name }
      return false if first.equal?(c) || @defs.any? { |o| converter(o) == converter(d) && home(o).equal?(first) }

      # 最初に名前が使われてから、この本体まで
      used = @nodes.grep(Prism::ConstantReadNode).find { |x| x.name == c.name && !(@parent[x].is_a?(c.class) && @parent[x].constant_path.equal?(x)) } or return false
      @root.statements.body.any? { |s| s.location.end_offset > used.location.start_offset && s.location.start_offset < c.location.start_offset && !still?(s) }
    end

    # 変換を呼ばないとわかる文
    def still?(s) = quiet?(s) || s.is_a?(Prism::LocalVariableWriteNode) && s.value.is_a?(Prism::CallNode) && s.value.name == :new && s.value.arguments.nil? && s.value.block.nil?

    # 組み込みは、引数なしで呼ぶ
    def needs_arguments?(ps) = ps && (ps.requireds.any? || ps.posts.any? || ps.keywords.any?(Prism::RequiredKeywordParameterNode))

    # `"a" == x` は、x が to_str を持つと x == "a" を呼ぶ。x のクラスの `==` は、ほかの段が読む形と違うことをする（`===` は呼ばれない）
    def equality?(c)
      owners = @nodes.grep(Prism::DefNode).select { |n| n.name == :== }.map { home(_1) }
      owners.any? { |o| !o.is_a?(Prism::ClassNode) || !c.is_a?(Prism::ClassNode) || line(o).include?(c.name) || line(c).include?(o.name) }
    end

    # クラス k と、その上のクラスの名前
    def line(k) = k.is_a?(Prism::ClassNode) && k.superclass ? [k.name, *@nodes.grep(Prism::ClassNode).select { |x| x.name == k.superclass.slice.to_sym && !x.equal?(k) }.first(1).flat_map { line(_1) }] : [k&.name]

    # to_str などを書いた、いちばん外側のクラスかモジュール
    def home(d) = owner_class(d) || enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode, Prism::DefNode).then { |m| m if m.is_a?(Prism::ModuleNode) }

    def visit(n)
      case n
      when Prism::DefNode then NAMES.include?(n.name) && @edits[n] = -> { rename(n) }
      when Prism::SymbolNode then symbol(n)
      when Prism::StringNode then raise GiveUp if NAMES.include?(n.unescaped.b.to_sym) && naming?(n)
      when Prism::DefinedNode then raise GiveUp if descendants(n).any? { |x| x.is_a?(Prism::CallNode) && (NAMES.include?(x.name) || x.arguments) }
      when Prism::CallNode then call(n)
      # 端の変換は、Range を使うところで起きる
      when Prism::RangeNode then [n.left, n.right].compact.each { |e| plain?(e) || wrap_none(e) }
      when Prism::CaseNode
        wrap_none(n.predicate) if n.predicate && !plain?(n.predicate) && @names.include?(:to_str) && n.conditions.any? { |w| w.conditions.any? { |c| regexp?(c) } }
      when Prism::InNode then raise GiveUp if @names.include?(:to_str) && descendants(n.pattern).any? { |c| regexp_node?(c) || c.is_a?(Prism::PinnedVariableNode) || c.is_a?(Prism::PinnedExpressionNode) }
      when Prism::AssocSplatNode then n.value && !plain?(n.value) && (@used[:rest] = need(:to_hash)) && wrap(n.value) { |t| given?(n) ? "#{CV}_none_in(#{CV}_rest(#{t}))" : "#{CV}_rest(#{t})" }
        # Struct のメンバーの番号
        n.value.elements.each { |e| wrap_none(e.key) if e.is_a?(Prism::AssocNode) && !plain?(e.key) } if n.value.is_a?(Prism::HashNode)
      when Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::GlobalVariableOperatorWriteNode, Prism::ClassVariableOperatorWriteNode
        return if plain?(n.value) || !converts?(n.binary_operator, 1)

        t = temp
        f = argument(n.binary_operator, 1, 0)
        spell(n) { "#{n.name} = #{n.name} #{n.binary_operator} (#{t} = #{text(n.value)}; #{f}(#{n.name}, #{t}))" }
      when Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode then index_write(n)
      when Prism::CallOperatorWriteNode, Prism::ConstantOperatorWriteNode then raise GiveUp if converts?(n.binary_operator, 1) && !plain?(n.value)
      when Prism::IndexTargetNode then raise GiveUp if n.arguments&.arguments&.any? { !plain?(_1) }
      end
    end

    def regexp_node?(n) = n.is_a?(Prism::RegularExpressionNode) || n.is_a?(Prism::InterpolatedRegularExpressionNode)

    # 正規表現かもしれない式
    def regexp?(n) = regexp_node?(n) || !(plain?(n) || n.is_a?(Prism::ConstantReadNode) && (CORE_NAMES.include?(n.name) || @nodes.grep(Prism::ClassNode).any? { |c| c.name == n.name }))

    def wrap_none(n)
      @used[:none_in] = true
      wrap(n) { |t| "#{CV}_none_in(#{t})" }
    end

    # `a[i] += v` は、読むときと書くときの2回、i を変換する
    def index_write(n)
      as = n.arguments&.arguments || []
      op = n.binary_operator if n.is_a?(Prism::IndexOperatorWriteNode)
      return if as.all? { plain?(_1) } && (plain?(n.value) || !op || !converts?(op, 1))
      raise GiveUp if as.size != 1 || !simple?(as) || n.safe_navigation? || n.block || n.receiver.nil?

      r, i, x, v = Array.new(4) { temp }
      get = argument(:[], 1, 0)
      set = argument(:[]=, 2, 0)
      put = argument(:[]=, 2, 1)
      turn = argument(op, 1, 0) if op && converts?(op, 1) && !plain?(n.value)
      spell(n) do
        store = "#{i} = #{set}(#{r}, #{i}); #{r}[#{i}] = #{put}(#{r}, #{v}, #{i}); #{v}"
        value = text(n.value)
        body = if op then "#{v} = #{value}; #{"#{v} = #{turn}(#{x}, #{v}); " if turn}#{v} = #{x} #{op} #{v}; #{store}"
               else "if #{"!" if n.is_a?(Prism::IndexOrWriteNode)}#{x}; #{v} = (#{value}); #{store}; else; #{x}; end"
               end
        "(#{r} = #{text(n.receiver)}; #{i} = #{text(as[0])}; #{x} = #{r}[#{get}(#{r}, #{i})]; #{body})"
      end
    end

    def symbol(n)
      s = n.unescaped.to_sym
      up = @parent[n]
      if NAMES.include?(s)
        return @edits[n] = -> { n.slice.sub(s.to_s, "#{PREFIX}#{s}") } if converter(up) == s && (up.is_a?(Prism::AliasMethodNode) ? up.new_name.equal?(n) : false)
        return @edits[n] = -> { n.slice.sub(s.to_s, "#{PREFIX}#{s}") } if converter(@parent[up]) == s && up.arguments[0].equal?(n)
        return if asked?(n)

        raise GiveUp if naming?(n)
      elsif ConvertTable::TABLE.any? { |_, t| t.key?(s) }
        raise GiveUp if passed?(n)
      end
    end

    # `x.respond_to?(:to_str)`
    def asked?(n) = @parent[n].is_a?(Prism::ArgumentsNode) && @parent[@parent[n]].then { |c| c.is_a?(Prism::CallNode) && c.name == :respond_to? && c.receiver && c.arguments.arguments.size == 1 }

    # 名前で呼ばれて、組み込みのメソッドに引数が渡りうるか
    EACH_ONE = %i[map collect flat_map each any? all? none? sum sort_by group_by min_by max_by find detect filter_map uniq].freeze
    def passed?(n)
      up = @parent[n]
      if up.is_a?(Prism::BlockArgumentNode)
        c = @parent[up]
        return !(c.is_a?(Prism::CallNode) && EACH_ONE.include?(c.name)) || code.match?(/with_index|with_object|yield[ (][^;\n]*,/)
      end
      return !up.old_name.equal?(n) || !own_method?(up, n.unescaped) if up.is_a?(Prism::AliasMethodNode)
      return false unless up.is_a?(Prism::ArgumentsNode)

      c = @parent[up]
      return !own_method?(c, n.unescaped) if c.is_a?(Prism::CallNode) && c.name == :alias_method
      return false if c.is_a?(Prism::CallNode) && %i[method public_method].include?(c.name) && c.receiver.nil? && method_names.include?(n.unescaped.to_sym)

      c.is_a?(Prism::CallNode) && (NAMING.include?(c.name) || %i[inject reduce instance_method define].include?(c.name))
    end

    # n を囲むクラスに、この名前の def があるか
    def own_method?(n, name) = (c = home(n)) && descendants(c).any? { |d| d.is_a?(Prism::DefNode) && d.name == name.to_sym }

    # メソッドの名前として使うか
    def naming?(n)
      up = @parent[n]
      return true if up.is_a?(Prism::BlockArgumentNode) || up.is_a?(Prism::AliasMethodNode)
      return false unless up.is_a?(Prism::ArgumentsNode)

      c = @parent[up]
      c.is_a?(Prism::CallNode) && (NAMING.include?(c.name) || %i[respond_to? alias_method inject reduce instance_method attr_reader attr_accessor new define].include?(c.name))
    end

    def rename(n)
      at = n.name_loc
      "#{render(n.location.start_offset, at.start_offset, [])}#{PREFIX}#{n.name}#{render(at.end_offset, n.location.end_offset, n.compact_child_nodes)}".b
    end

    def spell(n, &body)
      raise GiveUp if @edits[n] || heredocs_in?(n)

      @edits[n] = body
    end

    # n の文面を、block で包む。n の中や n 自身の書き換えの後に行う
    def wrap(n, &block)
      raise GiveUp if n.nil? || @wraps[n] || heredocs_in?(n) || n.is_a?(Prism::BlockArgumentNode)

      @wraps[n] = block
    end

    # 変換を持つ値にならないとわかる式
    def plain?(n)
      case n
      when Prism::ParenthesesNode then n.body.is_a?(Prism::StatementsNode) && plain?(n.body.body.last)
      when Prism::CallNode then n.receiver && PLAIN.include?(n.name) && @nodes.grep(Prism::DefNode).none? { |d| d.name == n.name }
      when Prism::IntegerNode, Prism::FloatNode, Prism::RationalNode, Prism::ImaginaryNode, Prism::StringNode, Prism::InterpolatedStringNode, Prism::SymbolNode, Prism::InterpolatedSymbolNode,
           Prism::ArrayNode, Prism::HashNode, Prism::RangeNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::RegularExpressionNode, Prism::LambdaNode, Prism::KeywordHashNode then true
      else false
      end
    end

    def call(n)
      as = n.arguments&.arguments || []
      return explicit(n, as) if NAMES.include?(n.name)
      return if converter(n)
      return ask(n, as) if n.name == :respond_to?
      return ivar_name(n, as) if IVAR_NAMES.include?(n.name) && as[0] && !as[0].is_a?(Prism::SplatNode)
      return elements(n, as) if ELEMENTS.include?(n.name) || n.name == :join || (n.name == :* && !plain?(n.receiver))
      return guard(n, as) if NAMING.include?(n.name)
      wrap_none(n.receiver) if ConvertTable::PATTERNS.include?(n.name) && n.receiver && as.size == 1 && @names.include?(:to_str) && regexp?(as[0]) && !literal?(n.receiver)
      return function(n, as) if n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)
      return constant(n, as) if constant_receiver?(n.receiver)

      arguments_of(n, as)
    end

    # `o.instance_variable_get(x)` の x。String でも Symbol でもなければ、to_str を呼ぶ
    IVAR_NAMES = %i[instance_variable_get instance_variable_set instance_variable_defined?].freeze
    def ivar_name(n, as)
      guard(n, as.drop(1))
      return if literal?(as[0]) || !@names.include?(:to_str)

      @used[:ivar_name] = true
      wrap(as[0]) { |t| "#{CV}_ivar_name(#{t})" }
    end

    def constant_receiver?(r) = (r.is_a?(Prism::ConstantReadNode) && @nodes.grep(Prism::ConstantWriteNode).none? { |c| c.name == r.name }) || r.is_a?(Prism::ConstantPathNode)

    # `h.merge(nil)` のような、組み込みの値の誤り
    def mistakes?(n, as) = ConvertTable::HASH.key?(n.name) && as.any? { |a| plain?(a) && !a.is_a?(Prism::HashNode) && !a.is_a?(Prism::KeywordHashNode) }

    def convertible(as) = as.reject { plain?(_1) }

    # 変換を持つ値を渡すと対象外で止まる
    def guard(n, as)
      convertible(keywords(as)).each { |v| wrap_none(v) unless v.is_a?(Prism::AssocSplatNode) }
      as.reject { literal?(_1) || _1.is_a?(Prism::BlockArgumentNode) || _1.is_a?(Prism::KeywordHashNode) }.each { |a| wrap_none(a.is_a?(Prism::SplatNode) ? a.expression : a) }
    end

    def function(n, as)
      return if n.receiver.nil? && as.empty? || PLAIN_FUNCTIONS.include?(n.name) || method_names.include?(n.name) || !Object.private_method_defined?(n.name) && !Object.method_defined?(n.name)

      if n.name == :Integer && as.size == 2 && as[1].slice == "exception: false" && !as[0].is_a?(Prism::SplatNode)
        f = whole(:Integer)
        return spell(n) { "#{f}(#{text(as[0])}, nil, true)" }
      end
      return guard(n, as) unless FUNCTIONS.include?(n.name) && simple?(as) && n.block.nil? && (as.size == 1 || n.name == :Integer && as.size == 2)
      return if convertible(as).empty?

      f = whole(n.name)
      spell(n) { "#{f}(#{as.map { text(_1) }.join(", ")})" }
    end

    def whole(name)
      @used[[:function, name]] = true
      "#{CV}_#{name}"
    end

    # `Integer(x)`
    FUNCTIONS = %i[Integer String Hash].freeze
    def conversion_function(name)
      str = lambda do |found|
        next "" unless @names.include?(:to_str)

        "if #{own([:to_str])}; v = x.#{PREFIX}to_str; return #{found} if v.is_a?(String); raise TypeError, \"can't convert \#{x.class} to String (\#{x.class}#to_str gives \#{v.class})\" unless v.nil?; end; "
      end
      case name
      # to_int の例外は捨てて、次の変換に進む
      when :Integer
        int = @names.include?(:to_int) ? "if b.nil? && (#{own([:to_int])}); v = begin; x.#{PREFIX}to_int; rescue Exception; nil; end; return v if v.is_a?(Integer); end; " : ""
        to_i = @nodes.grep(Prism::DefNode).select { |d| d.name == :to_i }
        raise GiveUp if to_i.any? { |d| home(d).nil? || CORE_NAMES.include?(home(d).name) || enclosing(d, Prism::SingletonClassNode, Prism::ClassNode, Prism::ModuleNode).is_a?(Prism::SingletonClassNode) } || code.match?(/(?:\balias|\balias_method|\bdefine_method)\b[ (]*:?to_i\b/n)

        own_i = owned(to_i, "x").join(" || ")
        "def #{CV}_Integer(x, b = nil, quiet = false); return quiet ? Integer(x, exception: false) : b.nil? ? Integer(x) : Integer(x, b) unless #{CV}_user(x); #{int}#{str.call("quiet ? Integer(v, exception: false) : b.nil? ? Integer(v) : Integer(v, b)")}" \
          "raise ArgumentError, \"base specified for non string value\" unless b.nil?; " \
          "#{"if #{own_i}; v = quiet ? (begin; x.to_i; rescue Exception; nil; end) : x.to_i; return v if v.is_a?(Integer); return nil if quiet; raise TypeError, \"can't convert \#{x.class} to Integer (\#{x.class}#to_i gives \#{v.class})\"; end; " unless own_i.empty?}" \
          "return nil if quiet; raise TypeError, \"can't convert \#{x.class} into Integer\"; end"
      when :String then "def #{CV}_String(x); #{str.call("v")}String(x); end"
      when :Hash
        own_hash = @names.include?(:to_hash) ? "if #{own([:to_hash])}; v = x.#{PREFIX}to_hash; return v if v.is_a?(Hash); raise TypeError, \"can't convert \#{x.class} to Hash (\#{x.class}#to_hash gives \#{v.class})\" unless v.nil?; end; " : ""
        "def #{CV}_Hash(x); return x if x.is_a?(Hash); return {} if x.nil? || x.is_a?(Array) && x.empty?; #{own_hash}raise TypeError, \"can't convert \#{x.class} into Hash\"; end"
      end
    end

    def constant(n, as)
      r = n.receiver
      name = r.is_a?(Prism::ConstantReadNode) ? r.name : nil
      return if name && @nodes.of(Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode).any? { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode) || c.is_a?(Prism::ConstantWriteNode)) && c.name == name } || CORE_ERRORS.include?(name) || %i[== equal? === != is_a? !].include?(n.name) || as.all? { literal?(_1) }

      return if keyword_new(n, as, name)

      kinds = as.any?(Prism::KeywordHashNode) ? nil : { [:Array, :new, 1] => "i", [:Array, :new, 2] => "i-", [:String, :new, 1] => "s", [:Integer, :sqrt, 1] => "i", [:Hash, :new, 1] => "-" }[[name, n.name, as.size]]
      # Array.new は、to_int より先に to_ary を尋ねる
      return guard(n, as) if kinds.nil? || !simple?(as) || name == :Array && @nodes.grep(Prism::DefNode).any? { |d| d.name == :to_ary }

      ts = as.map { temp }
      spell(n) { "(#{ts.zip(as).map { |t, a| "#{t} = #{text(a)}" }.join("; ")}; #{name}.#{n.name}(#{ts.zip(kinds.chars).map { |t, k| k == "-" ? t : "#{CV}_user(#{t}) ? #{need(k == "i" ? :to_int : :to_str)}(#{t}) : #{t}" }.join(", ")})#{" #{text(n.block)}" if n.block})" }
      kinds.each_char { |k| k == "-" || need(k == "i" ? :to_int : :to_str) }
    end

    # `String.new(s, encoding: e, capacity: c)`・`Hash.new(capacity: c)`。書いた順に値を求めてから、s、e、c の順に変換する
    NEW_KEYWORDS = { String: { encoding: :encoding, capacity: :to_int }, Hash: { capacity: :to_int } }.freeze
    def keyword_new(n, as, name)
      turns = NEW_KEYWORDS[name]
      return false unless turns && n.name == :new && n.block.nil? && as.size.between?(1, 2) && as.last.is_a?(Prism::KeywordHashNode) && simple?(as[0..-2])

      ks = as.last.elements
      return false unless ks.all? { |k| k.is_a?(Prism::AssocNode) && k.key.is_a?(Prism::SymbolNode) && turns.key?(k.key.unescaped.to_sym) && !k.value.is_a?(Prism::ImplicitNode) } && ks.map { |k| k.key.unescaped }.uniq.size == ks.size

      first = temp if as.size == 2
      ts = ks.to_h { |k| [k.key.unescaped.to_sym, temp] }
      change = ->(t, how) { how == :encoding ? "#{t} = #{encoding}(#{t})" : "#{t} = #{CV}_user(#{t}) ? #{need(how)}(#{t}) : #{t}" }
      after = [(change[first, :to_str] if first && name == :String), *turns.filter_map { |k, how| change[ts[k], how] if ts[k] }].compact
      spell(n) do
        before = [("#{first} = #{text(as[0])}" if first), *ks.map { |k| "#{ts[k.key.unescaped.to_sym]} = #{text(k.value)}" }].compact
        "(#{[*before, *after].join("; ")}; #{name}.new(#{[first, *ts.map { |k, t| "#{k}: #{t}" }].compact.join(", ")}))"
      end
      true
    end

    # エンコーディングの名前にする関数。知らない名前の例外は、変換する前の値を見せる
    def encoding
      @used[:encoding] = true
      need(:to_str)
      "#{CV}_encoding"
    end

    def simple?(as) = as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

    # `x.to_int`
    def explicit(n, as)
      raise GiveUp if n.safe_navigation? || n.block || !as.empty?
      # self がクラスかオブジェクトかで、呼べるかが変わる
      raise GiveUp if (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) && @defs.any? { of_class?(_1) }
      return spell(n) { "#{"self." if n.receiver}#{PREFIX}#{n.name}" } if n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)

      @used[[:call, n.name]] = true
      spell(n) { "#{CV}_call_#{n.name}(#{text(n.receiver)})" }
    end

    def ask(n, as)
      return guard(n, as) unless as.size == 1 && as[0].is_a?(Prism::SymbolNode)
      return unless NAMES.include?(as[0].unescaped.to_sym)
      raise GiveUp if n.receiver.nil? || n.safe_navigation?

      @used[[:ask, as[0].unescaped.to_sym]] = true
      spell(n) { "#{CV}_ask_#{as[0].unescaped}(#{text(n.receiver)})" }
    end

    # 配列の要素を変換しうるもの
    def elements(n, as)
      return arguments_of(n, as) if n.name == :* && (as.size != 1 || !(@names.include?(:to_str) && !plain?(as[0]) || as[0].is_a?(Prism::StringNode)))
      return if method_names.include?(n.name) && n.receiver.nil?

      case n.name
      when :join, :*
        return arguments_of(n, as) if !@names.include?(:to_str)
        raise GiveUp if n.receiver.nil? || n.block || n.safe_navigation? || !simple?(as) || as.size > 1

        @used[:join] = true
        spell(n) { "#{CV}_#{n.name == :* ? "times" : "join"}(#{[n.receiver, *as].map { text(_1) }.join(", ")})" }
      when :inject, :reduce
        # 記号で渡した演算子は、要素を引数にする
        raise GiveUp if as.any? { |a| !plain?(a) && as.size != 1 } || n.block.is_a?(Prism::BlockArgumentNode)
      when :sum
        n.receiver && spell_receiver(n)
        # String#sum の桁数
        guard(n, as)
      when :pack
        return packed(n, as) if packed?(n, as)

        n.receiver && spell_receiver(n)
        guard(n, as)
      else
        return if n.name == :% && (n.receiver.is_a?(Prism::IntegerNode) || n.receiver.is_a?(Prism::FloatNode))

        return if formatted(n, as)

        @used[:none_in] = true
        as.each { |a| literal?(a) || a.is_a?(Prism::BlockArgumentNode) || wrap(a.is_a?(Prism::SplatNode) ? a.expression : a) { |t| "#{CV}_none_in(#{t})" } }
      end
    end

    # 書式が文字列のリテラルなら、`%d` などに渡す値だけを Integer() と同じように変換する
    # `xs.pack(f)`。f に書いた順に、使う要素を変換しておく。書式は2度読むので、読んでも何も起きないものだけ
    def packed?(n, as)
      n.receiver && !n.safe_navigation? && as.size.between?(1, 2) && (literal?(as[0]) || as[0].is_a?(Prism::LocalVariableReadNode)) && (as.size == 1 || as[1].is_a?(Prism::KeywordHashNode)) && !literal?(n.receiver)
    end

    def packed(n, as)
      guard(n, as)
      need(:to_int)
      need(:to_str)
      @used[:pack] = true
      wrap(n.receiver) { |t| "#{CV}_pack(#{t}, #{text(as[0])}, #{as.size > 1})" }
    end

    def formatted(n, as)
      fmt = n.name == :% ? n.receiver : as[0]
      return false unless fmt.is_a?(Prism::StringNode) && !n.safe_navigation? && !fmt.unescaped.b.gsub(/%[-+ 0#]*\d*(?:\.\d+)?[diuxXobBspfeEgGc%]/n, "").include?("%")

      turns = fmt.unescaped.b.scan(/%[-+ 0#]*\d*(?:\.\d+)?([a-zA-Z%])/n).flatten - ["%"]
      return false if turns.include?("c")

      xs = n.name != :% ? as.drop(1) : as[0].is_a?(Prism::ArrayNode) ? as[0].elements : turns.size == 1 ? as : nil
      return false if xs.nil? || xs.size < turns.size || xs.any? { |x| x.is_a?(Prism::SplatNode) || x.is_a?(Prism::KeywordHashNode) }

      # `"%d" % x` の x は、配列かもしれない
      loose = n.name == :% && xs.equal?(as)
      # 配列かを先に `to_ary` で尋ねる
      raise GiveUp if loose && !xs.all? { plain?(_1) } && @nodes.grep(Prism::DefNode).any? { %i[to_ary method_missing respond_to? respond_to_missing?].include?(_1.name) }
      xs.zip(turns) do |x, t|
        next if plain?(x) || !%w[d i u x X o b B].include?(t)

        f = whole(:Integer)
        @used[:number] = true
        wrap(x) { |s| loose ? "#{CV}_number(#{s})" : "#{f}(#{s})" }
      end
      true
    end

    # 中に変換のメソッドを持つ値がないと、文面からわかるか。式を埋めた文字列は、できる値が String なので数えない
    def literal?(n) = n.is_a?(Prism::InterpolatedStringNode) || n.is_a?(Prism::InterpolatedSymbolNode) || plain?(n) && descendants(n).all? { |x| x.equal?(n) || plain?(x) || x.is_a?(Prism::AssocNode) }

    def spell_receiver(n)
      return if literal?(n.receiver)

      @used[:none_in] = true
      wrap(n.receiver) { |t| "#{CV}_none_in(#{t})" }
    end

    # この名前の組み込みのメソッドが、引数を変換しうるか
    def converts?(name, argc)
      owners = core_owners(name)
      return (core_name?(name) || code.match?(/\brequire\b/n) && !method_names.include?(name)) && !ConvertTable::OBJECT.include?(name) && !ConvertTable::NEUTRAL.include?(name) if owners.empty?

      owners.any? { |k| ConvertTable.kinds(k, name, argc)&.match?(/[^-]/) || !passes?(k, name, argc) }
    end

    # CRuby の組み込みのどれかが持つ名前か
    def core_name?(name)
      @core_names ||= (RespondNames::CLASS + RespondNames::MODULE + RespondNames::VALUES.values + RespondNames::SELVES.values + RespondNames::MIXED.values + RespondNames::INNER).flatten.to_h { [_1.to_sym, true] }
      @core_names.key?(name)
    end

    # name を持つ組み込みのクラス
    def core_owners(name) = ConvertTable::PASS.keys.select { |k| (!ConvertTable::BY_NAME.key?(k) || code.match?(ConvertTable::BY_NAME[k])) && Object.const_get(k).then { |c| c.method_defined?(name) && !(k == :Struct && c.instance_method(name).owner == Kernel) } }

    def passes?(k, name, argc) = ConvertTable::PASS[k].include?(name) && ConvertTable.kinds(k, name, argc).nil? || ConvertTable.kinds(k, name, argc)&.match?(/\A-+\z/)

    # 組み込みのメソッドかもしれない呼び出しに、`**h` で渡すか
    def given?(n) = @parent[n].is_a?(Prism::KeywordHashNode) && @parent[@parent[@parent[n]]].then { |c| c.is_a?(Prism::CallNode) && !method_names.include?(c.name) && (c.name != :new || !c.receiver || CORE_NAMES.include?(c.receiver.slice.to_sym)) }

    # キーワードの値
    def keywords(as) = as.grep(Prism::KeywordHashNode).flat_map(&:elements).map { |e| e.is_a?(Prism::AssocNode) ? e.value : e }

    # 表にないクラスのメソッドは、配列の要素も変換しうる（`io.winsize = [rows, cols]`）
    # Rational の桁の nil は、意味論では省略と同じになる
    def unknown?(name, a) = a.is_a?(Prism::NilNode) && ConvertTable::RATIONAL.key?(name) || a.is_a?(Prism::ArrayNode) && !literal?(a) && core_owners(name).empty?

    def arguments_of(n, as)
      as = as.reject { |a| a.is_a?(Prism::BlockArgumentNode) }
      raise GiveUp if n.name == :new && !convertible(keywords(as)).empty?
      return if as.all? { |a| plain?(a) && !unknown?(n.name, a) }
      raise GiveUp if as.any? { |a| a.is_a?(Prism::ForwardingArgumentsNode) }

      splat = as.any?(Prism::SplatNode)
      count = as.reject { _1.is_a?(Prism::KeywordHashNode) }.size
      return unless splat ? core_owners(n.name).any? { |k| ConvertTable::TABLE[k]&.key?(n.name) || !ConvertTable::PASS[k].include?(n.name) } || (core_owners(n.name).empty? && converts?(n.name, count)) : converts?(n.name, count)
      return starred(n, as) if splat

      return digs(n, as) if n.name == :dig && as.size > 1
      return merges(n, as) if %i[merge! update].include?(n.name) && as.size > 1

      # Hash#merge は、変換より先に写しを作る
      copies = n.name == :merge
      @used[:copy] = true if copies
      r = temp
      # 値の決まらない引数は、評価の順を変えないように全部変数に入れる
      ts = as.map { |a| literal?(a) && !unknown?(n.name, a) || a.is_a?(Prism::KeywordHashNode) ? nil : temp }
      slots = as.each_with_index.map { |a, i| ts[i] && !(plain?(a) && !unknown?(n.name, a)) && (kinds_at(n.name, count, i).any? { _1 != "-" } || core_owners(n.name).empty?) ? argument(n.name, count, i) : nil }
      return if slots.compact.empty?
      # ブロックのない `sub!(x)` は ArgumentError、`gsub(x)` は変換しないままの Enumerator になる
      return guard(n, as) if n.block.nil? && (ConvertTable::BLOCKS.include?(n.name) || %i[sub gsub sub! gsub!].include?(n.name) && as.size == 1)

      raise GiveUp unless keywords(as).all? { |v| literal?(v) || v.is_a?(Prism::LocalVariableReadNode) || v.is_a?(Prism::ConstantReadNode) }

      raise GiveUp if misfit?(n.name, as, slots)

      own = ts.each_index.filter_map { |i| ts[i] unless plain?(as[i]) }
      pair = pair_guard(n.name, count, own) if own.size > 1
      # 右から変換するクラス
      right = core_owners(n.name).select { |k| ConvertTable.form(k, n.name, count).include?("<") } if slots.compact.size > 1
      last = temp if n.name == :[]= && slots.last
      wides = as.each_index.select { |i| ts[i] && slots.each_index.any? { _1 != i && slots[_1] } && kinds_at(n.name, count, i).include?("i") }
      @used[:wide] = true if wides.any?
      spell(n) do
        head = as.each_with_index.filter_map { |a, i| "#{ts[i]} = #{text(a)}" if ts[i] }
        head << "#{pair}(#{r}, #{own.join(", ")})" if pair
        to = copies ? "#{CV}_copy(#{r})" : r
        head << "#{last} = #{ts.last}" if last
        args = as.each_with_index.map { |a, i| ts[i] || text(a) }
        turns = as.each_index.filter_map do |i|
          turn = "#{ts[i]} = #{slots[i]}(#{r}, #{ts[i]}#{", #{args[beside(n.name, count, i)]}" if beside(n.name, count, i)})" if slots[i]
          # 範囲を越えた整数は、次の引数を変換する前に RangeError になる
          wide = "#{CV}_wide(#{r}, #{ts[i]})" if wides.include?(i)
          # 文字の集まりを並べるメソッドは、1つずつ、変換してすぐに範囲（`c-a`）を調べる
          set = "#{r}.is_a?(String) #{"&& !#{r}.empty? " if n.name.start_with?("delete")}&& \"x\".count(#{args[i]})" if ConvertTable::SETS.include?(n.name) && i < as.size - 1
          [turn, wide, set].compact.join("; ").then { _1 unless _1.empty? }
        end
        back = turns.size > 1 && right&.any?
        # Hash の写しは、変換より先に作る
        head << "#{r} = #{to}" if copies
        head.concat(back ? ["if #{right.map { instance(r, _1) }.join(" || ")}; #{(last ? turns[0..-2].reverse + turns.last(1) : turns.reverse).join("; ")}; else; #{turns.join("; ")}; end"] : turns)
        body = write(n, r, args)
        body += "; #{last}" if last
        n.safe_navigation? ? "((#{r} = #{text(n.receiver)}).nil? ? nil : (#{[*head, body].join("; ")}))" : "(#{["#{r} = #{text(n.receiver)}", *head, body].join("; ")})"
      end
    end

    # 変換する引数より先に調べる引数（右から変換するメソッドでは、後の引数）が、整数か文字列にならない値か
    def misfit?(name, as, slots)
      return true if as.grep(Prism::IntegerNode).any? { !_1.value.bit_length.between?(0, 63) }

      core_owners(name).any? do |k|
        kinds = ConvertTable.kinds(k, name, as.size) or next
        turns = as.each_index.to_a
        turns.reverse! if ConvertTable.form(k, name, as.size).include?("<")
        turns.first(turns.rindex { slots[_1] }).any? { |i| FITS[kinds[i]]&.then { |fits| plain?(as[i]) && fits.none? { |c| c === bare(as[i]) } } }
      end
    end
    FITS = { "i" => [Prism::IntegerNode, Prism::FloatNode, Prism::RationalNode, Prism::CallNode],
             "s" => [Prism::StringNode, Prism::InterpolatedStringNode, Prism::CallNode], "r" => [Prism::StringNode, Prism::InterpolatedStringNode, Prism::CallNode, Prism::HashNode] }.freeze

    def bare(n) = n.is_a?(Prism::ParenthesesNode) && n.body.is_a?(Prism::StatementsNode) ? bare(n.body.body.last) : n

    # `a.dig(i, j)` は、a[i] を読んでから j を変換する
    def digs(n, as)
      raise GiveUp if n.block || n.safe_navigation? || !simple?(as)

      argument(:dig, 1, 0)
      @used[:digs] = true
      spell(n) { "#{CV}_digs(#{text(n.receiver)}, [#{as.map { text(_1) }.join(", ")}])" }
    end

    # `h.merge!(a, b)` は、a を足してから b を変換する
    def merges(n, as)
      raise GiveUp if n.block || n.safe_navigation? || !simple?(as)

      r = temp
      ts = as.map { temp }
      fs = as.map { |a| plain?(a) ? "" : argument(n.name, 1, 0) }
      spell(n) do
        turns = ts.zip(fs).map { |t, f| "#{r}.#{n.name}(#{f.empty? ? t : "#{f}(#{r}, #{t})"})" }
        "(#{["#{r} = #{text(n.receiver)}", *ts.zip(as).map { |t, a| "#{t} = #{text(a)}" }].join("; ")}; if #{r}.is_a?(Hash); #{turns.join("; ")}; else; #{r}.#{n.name}(#{ts.join(", ")}); end)"
      end
    end

    def write(n, r, as)
      block = n.block.is_a?(Prism::BlockNode) ? " #{text(n.block)}" : ""
      as += [text(n.block)] if n.block.is_a?(Prism::BlockArgumentNode)
      return "#{r}[#{as[0..-2].join(", ")}] = #{as.last}" if n.name == :[]= && n.message_loc&.slice&.start_with?("[")
      return "#{r}[#{as.join(", ")}]" if n.name == :[] && n.call_operator_loc.nil?
      return "#{r} #{n.name} #{as[0]}" if n.call_operator_loc.nil? && as.size == 1 && n.name.match?(/\A\W+\z/)

      "#{r}.#{n.name}(#{as.join(", ")})#{block}"
    end

    # `xs.values_at(*is)`・`h.merge!(a, *hs)`
    def starred(n, as)
      kinds = core_owners(n.name).map { |k| ConvertTable.form(k, n.name, 1).then { |f| f.end_with?("*") ? :star : passes?(k, n.name, 1) || !ConvertTable::TABLE[k]&.key?(n.name) } }
      if as.none?(Prism::KeywordHashNode) && kinds.all? && kinds.include?(:star) && !n.safe_navigation?
        r = temp
        xs = temp
        f = argument(n.name, 1, 0)
        if %i[merge! update].include?(n.name) && n.block.nil?
          return spell(n) { "(#{r} = #{text(n.receiver)}; #{xs} = [#{as.map { text(_1) }.join(", ")}]; if #{r}.is_a?(Hash); #{xs}.each { |x| #{r}.#{n.name}(#{f}(#{r}, x)) }; #{r}; else; #{r}.#{n.name}(*#{xs}); end)" }
        end
        @used[:copies] = true if n.name == :merge
        return spell(n) { "(#{r} = #{text(n.receiver)}; #{xs} = [#{as.map { text(_1) }.join(", ")}]; #{"#{r} = #{CV}_copies(#{r}, #{xs}); " if n.name == :merge}#{xs} = #{xs}.map { |x| #{f}(#{r}, x) }; #{write(n, r, ["*#{xs}"])})" }
      end

      @used[:none] = @used[:none_in] = true
      guard(n, as)
    end

    def kinds_at(name, argc, i) = core_owners(name).map { |k| (ConvertTable.kinds(k, name, argc) || (passes?(k, name, argc) ? "-" * argc : "x" * argc))[i] }

    # 変換するかが、ほかの引数で決まるとき、その引数の位置
    def beside(name, argc, i)
      return argc - 2 if name == :[]= && i == argc - 1
      return 0 if name == :between? && i == 1

      1 if %i[split index rindex].include?(name) && argc == 2 && i == 0
    end

    # --- 文面 ---

    def need(name)
      @used[[:need, name]] = true
      "#{CV}_need_#{name}"
    end

    def argument(name, argc, i)
      @used[[:argument, name, argc, i]] = true
      "#{CV}_#{number(name)}_#{argc}_#{i}"
    end

    def number(name) = name.match?(/\A\w+\z/) ? name : "op#{(@numbers ||= {})[name] ||= @numbers.size + 1}"

    # 変換する引数が2つ以上のとき、左から順に変換するとわかっていなければ止める
    def pair_guard(name, argc, ts)
      bad = core_owners(name).select { |k| !ConvertTable.form(k, name, argc).match?(/[<>]/) && !passes?(k, name, argc) }
      return nil if bad.empty?

      @used[[:pair, name, argc, ts.size]] = bad
      "#{CV}_pair_#{number(name)}_#{argc}_#{ts.size}"
    end

    # このファイルの、組み込みのクラスを継承しないクラスと、変換のメソッドを書いたモジュール。最初の定義
    def user_classes
      @user_classes ||= begin
        plain = lambda do |c|
          up = c.superclass
          up.nil? || (up.is_a?(Prism::ConstantReadNode) && (above = @nodes.grep(Prism::ClassNode).find { |k| k.name == up.name }) && !above.equal?(c) && plain.call(above))
        end
        @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |c| (c.is_a?(Prism::ClassNode) && !CORE_NAMES.include?(c.name) && plain.call(c)) || (c.is_a?(Prism::ModuleNode) && @defs.any? { |d| home(d).equal?(c) }) }.uniq(&:name)
      end
    end

    # x が、このファイルの変換のメソッドを持つか
    def own(names = @names, x = "x")
      tests = owned(@defs.select { |d| names.include?(converter(d)) }, x)
      tests.empty? ? "false" : tests.join(" || ")
    end

    # x が、defs のどれかを自分のメソッドとして持つかを調べる式の並び
    def owned(defs, x)
      of_class, of_object = defs.partition { of_class?(_1) }
      (of_object.map { "#{x}.is_a?(#{home(_1).name})" } + of_class.flat_map { heirs(home(_1).name) }.map { same_class(x, _1) }).uniq
    end

    # `def self.to_hash` か
    def of_class?(d) = d.is_a?(Prism::DefNode) && !d.receiver.nil?

    # name のクラスと、それを継承したクラス。クラスの関数は、継承したクラスにもある
    def heirs(name) = [name, *@nodes.grep(Prism::ClassNode).select { |c| c.superclass.is_a?(Prism::ConstantReadNode) && c.superclass.name == name && c.name != name }.flat_map { heirs(_1.name) }].uniq

    def early?
      last = user_classes.map { |c| c.location.start_offset }.max || raise(GiveUp)
      first = first_statement
      @root.statements.body.take_while { _1.location.start_offset <= last }.all? { |s| quiet?(s) || s.equal?(first) && s.is_a?(Prism::ClassNode) } && user_classes.all? { |c| @parent[@parent[c]].is_a?(Prism::ProgramNode) }
    end

    # 関数がクラスの名前を読むので、定義より前に動きうるときは、中身のないクラスを先に作る
    def front
      raise GiveUp if hooks?

      found = {}
      add = lambda do |c|
        next if found.key?(c.name)

        up = c.is_a?(Prism::ClassNode) ? c.superclass : nil
        above = up && @nodes.grep(Prism::ClassNode).find { |k| k.name == up.name }
        add.call(above) if above
        raise GiveUp unless @parent[@parent[c]].is_a?(Prism::ProgramNode) && c.constant_path.is_a?(Prism::ConstantReadNode) && !named_before?(c)

        found[c.name] = "#{c.is_a?(Prism::ModuleNode) ? "module" : "class"} #{c.name}#{" < #{up.name}" if up}; end"
      end
      user_classes.each { |c| add.call(c) }
      found.values
    end

    def helpers
      out = [*(early? ? nil : front), "def #{CV}_own(x) = #{own}", "def #{CV}_user(x) = #{[*user_classes.map { |c| "x.is_a?(#{c.name})" }, *("#{CV}_own(x)" if @defs.any? { |d| d.is_a?(Prism::DefNode) && d.receiver })].join(" || ")}"]
      out << "def #{CV}_none(x) = #{CV}_own(x) ? #{out_of("a value with a conversion method")} : x"
      out << "def #{CV}_none_in(x); #{CV}_none(x); if x.is_a?(Array); x.each { |e| #{CV}_none_in(e) }; elsif x.is_a?(Hash); x.each { |k, e| #{CV}_none(k); #{CV}_none_in(e) }; end; x; end"
      if @used[:join]
        need(:to_str)
        # `to_str` が nil を返した要素は、変換できないものと同じに `to_s` でつなぐ
        found = @names.include?(:to_str) ? "x.#{PREFIX}to_str" : "nil"
        out << "def #{CV}_item(x); v = #{found}; return v if v.is_a?(String); return #{method_names.any? { %i[to_ary __sr_to_ary].include?(_1) } ? out_of("an array element with to_str and to_ary") : '"#{x}"'} if v.nil?; " \
               "raise TypeError, \"can't convert \#{x.class} to String (\#{x.class}#to_str gives \#{v.class})\"; end"
        # 長さを数えるときに、String でない最初の要素に1度尋ね、つなぐときにもう一度尋ねる（`rb_ary_join`）
        first = "f = r.find { |e| !e.is_a?(String) }; #{CV}_item(f) if #{own([:to_str], "f")}; " if @names.include?(:to_str)
        out << "def #{CV}_items(r) = r.map { |e| e.is_a?(Array) ? #{CV}_items(e) : (#{own([:to_str], "e")}) ? #{CV}_item(e) : #{CV}_user(e) ? \"\#{e}\" : e }"
        out << "def #{CV}_join(r, s = nil); return r.join(s) unless r.is_a?(Array); return r.join if r.empty?; s = #{CV}_need_to_str(s); #{first}#{CV}_items(r).join(s); end"
        out << "def #{CV}_times(r, x); if r.is_a?(Array); return #{CV}_join(r, x) if x.is_a?(String) || (#{own([:to_str])}); return r * #{need(:to_int)}(x); end; " \
               "return r * #{CV}_need_to_int(x) if r.is_a?(String); #{CV}_none(x) unless r.is_a?(Integer) || r.is_a?(Float) || r.is_a?(Rational) || r.is_a?(Complex); r * x; end"
      end
      done = {}
      until (rest = @used.keys - done.keys).empty?
        rest.each { |k| done[k] = true; out << helper(k) }
      end
      out.compact.map { "#{_1}; " }.join
    end

    def out_of(what) = "#{PREFIX}out_of_model(\"#{what}\")"

    def helper(k)
      case k
      in [:need, name] then converting(name)
      in [:function, name] then conversion_function(name)
      in [:call, name] then "def #{CV}_call_#{name}(x) = (#{own([name])}) ? x.#{PREFIX}#{name} : x.#{name}"
      in [:ask, name] then "def #{CV}_ask_#{name}(x) = (#{own([name])}) || x.respond_to?(:#{name})"
      in [:pair, name, argc, size]
        xs = Array.new(size) { "x#{_1}" }
        bad = @used[k].map { instance("r", _1) }.join(" || ")
        pairs = xs.combination(2).map { |a, b| "#{CV}_own(#{a}) && #{CV}_own(#{b})" }.join(" || ")
        "def #{CV}_pair_#{number(name)}_#{argc}_#{size}(r, #{xs.join(", ")}) = (#{bad}) && (#{pairs}) ? #{out_of("two values with a conversion method")} : nil"
      in [:argument, name, argc, i] then slot(name, argc, i)
      in :number then "def #{CV}_number(x) = #{CV}_user(x) ? #{CV}_Integer(x) : #{CV}_none_in(x)"
      in :rest then "def #{CV}_rest(x) = x.nil? ? x : #{CV}_need_to_hash(x)"
      in :digs
        "def #{CV}_digs(r, xs); xs.each_with_index { |x, i| return nil if r.nil?; return r.dig(*xs.drop(i)) unless r.is_a?(Array) || r.is_a?(Hash) || #{CV}_own(x); #{CV}_none(x) unless r.is_a?(Array) || r.is_a?(Hash); r = r.dig(#{CV}_dig_1_0(r, x)) }; r; end"
      in :ends
        int = need(:to_int)
        "def #{CV}_ends(r, x); n = r.size; a = x.begin; a = #{int}(a) unless a.nil?; b = x.end; b = #{int}(b) unless b.nil?; " \
          "#{out_of("a conversion that changes the size")} unless r.size == n; x.exclude_end? ? (a...b) : (a..b); end"
      in :encoding
        "def #{CV}_encoding(x); raise(TypeError, \"no implicit conversion of nil into String\") if x.nil?; v = #{CV}_user(x) ? #{need(:to_str)}(x) : x; begin; String.new(\"\", encoding: v); rescue ArgumentError; raise(ArgumentError, \"unknown encoding name - \#{x}\"); end; v; end"
      in :ivar_name
        "def #{CV}_ivar_name(x); return x unless #{own([:to_str])}; v = x.#{PREFIX}to_str; return v if v.is_a?(String); return x if v.nil?; " \
          "raise TypeError, \"can't convert \#{x.class} to String (\#{x.class}#to_str gives \#{v.class})\"; end"
      in :pack
        # buffer: があって変換が例外で終わると、途中までが buffer に残る
        "def #{CV}_pack_item(x, s, b); return x if s ? x.is_a?(String) : x.is_a?(Integer) || x.is_a?(Float); #{out_of("pack of this value beside a conversion")} unless #{CV}_user(x); " \
          "begin; s ? #{CV}_need_to_str(x) : #{CV}_need_to_int(x); rescue Exception; #{out_of("a conversion that fails with buffer:")} if b; raise; end; end; " \
          "def #{CV}_pack(xs, f, b); return #{CV}_none_in(xs) unless xs.is_a?(Array) && f.is_a?(String) && !f.include?(\"#\"); return xs if xs.none? { |x| #{CV}_user(x) }; i = 0; ys = []; " \
          "f.scan(/([A-Za-z@])[_!<>]*([*]|[0-9]+)?/) { |d, c| next if \"xX@\".include?(d); if d == \"M\"; ys << (#{CV}_user(xs[i]) ? \"\#{xs[i]}\" : xs[i]) if i < xs.size; i += 1; next; end; s = \"aAZBbHhmu\".include?(d); #{out_of("pack with this directive beside a conversion")} unless s || \"cCsSlLqQjJnNvVUwiI\".include?(d); " \
          "(s || c.nil? ? 1 : c == \"*\" ? xs.size : c.to_i).times { if i < xs.size; ys << #{CV}_pack_item(xs[i], s, b); i += 1; end } }; ys + xs.drop(i); end"
      in :wide then "def #{CV}_wide(r, x) = (r.is_a?(Array) || r.is_a?(String) || r.is_a?(Symbol)) && x.is_a?(Integer) && (x < -9_223_372_036_854_775_808 || 9_223_372_036_854_775_807 < x) ? #{out_of("an index out of range beside a conversion")} : nil"
      in :copy then "def #{CV}_copy(r) = r.is_a?(Hash) ? r.merge({}) : r"
      in :copies then "def #{CV}_copies(r, xs) = r.is_a?(Hash) ? r.merge({}) : r"
      else nil
      end
    end

    # 変換できなければ TypeError。ほかの組み込みの値（nil や Rational など）は、組み込みのメソッドが調べる
    def converting(name)
      kind = KINDS.fetch(name.to_s)
      own_part = @names.include?(name) ? "if #{own([name])}; v = x.#{PREFIX}#{name}; return v if v.is_a?(#{kind}); raise TypeError, \"can't convert \#{x.class} to #{kind} (\#{x.class}##{name} gives \#{v.class})\"; end; " : ""
      "def #{CV}_need_#{name}(x); return x if x.is_a?(#{kind}); #{own_part}" \
        "raise TypeError, \"no implicit conversion of \#{x.class} into #{kind}\" if #{CV}_user(x) || #{wrong(name)}; " \
        "raise TypeError, \"no implicit conversion of \#{x} into #{kind}\" if true == x || false == x; " \
        "#{"raise TypeError, \"no implicit conversion of nil into Hash\" if x.nil?; " if name == :to_hash}" \
        "#{"return x.to_i if x.is_a?(Float) && x.abs < 1e18; " if name == :to_int}x; end"
    end

    def ends
      @used[:ends] = true
      "#{CV}_ends(r, x)"
    end

    def own_range? = code.include?("class #{RangeValuePass::NAME}")

    def wrong(name) = ConvertTable::WRONG.fetch(name).map { "x.is_a?(#{_1})" }.join(" || ")

    # 変換が nil を返したら、変換できないのと同じにする。できなければ block の文面
    def trying(name)
      kind = KINDS.fetch(name.to_s)
      return yield unless @names.include?(name)

      t = "t"
      "(#{own([name])}) && !(#{t} = x.#{PREFIX}#{name}).nil? ? (#{t}.is_a?(#{kind}) ? #{t} : raise(TypeError, \"can't convert \#{x.class} to #{kind} (\#{x.class}##{name} gives \#{#{t}.class})\")) : #{yield}"
    end

    def slot(name, argc, i)
      head = "def #{argument(name, argc, i)}(r, x#{", i" if beside(name, argc, i)}); "
      cases = core_owners(name).map do |k|
        form = ConvertTable.form(k, name, argc)
        c = (ConvertTable.kinds(k, name, argc) || (passes?(k, name, argc) ? "-" * argc : "x" * argc))[i]
        body = kind_text(c, argc)
        body = "(was = \"\#{r}\"; v = (#{body}); r == was ? v : #{out_of("a conversion that changes the String")})" if k == :String && c != "-" && ConvertTable::BEFORE.include?(name)
        # 組み込みの値で、このクラスの引数の種類によらないもの
        # 引数が2つ以上なら、整数にならない組み込みの値も、次の引数を変換する前に例外にする
        user = c == "i" && ConvertTable::LOOSE.include?(name) && name != :values_at && argc > (%i[[]= fill].include?(name) ? 2 : 1) ? "#{CV}_user(x) || #{wrong(:to_int)}" : "#{CV}_user(x)"
        body = "#{user} ? (#{body}) : x" if %w[x S m p w n o c b].include?(c) || (%w[i s h].include?(c) && (ConvertTable::LOOSE.include?(name) || k == :Regexp))
        # 端がこのファイルのクラスの Range は、端を左から変換して、組み込みの Range にする。長さは変換より前に読まれる
        body = "x.is_a?(#{RangeValuePass::NAME}) ? #{ends} : (#{body})" if own_range? && c == "i" && ConvertTable::LOOSE.include?(name) && (name == :values_at || argc == (%i[[]= fill].include?(name) ? 2 : 1))
        body = "x.nil? ? raise(TypeError, \"no implicit conversion #{c == "i" ? "from nil to integer" : "of nil into String"}\") : (#{body})" if form.match?(/[<>]/) && %w[i s r].include?(c) && !%i[match match? fill].include?(name)
        # 空の String は、引数に何も尋ねずに答えを返す
        body = "r.empty? && #{CV}_user(x) ? #{out_of("a conversion that an empty String skips")} : (#{body})" if k == :String && c == "s" && %i[lines chomp! delete delete!].include?(name)
        # 変換の中で受け手が凍結したとき、`update` はブロックを呼んだ後に例外にし、`replace` は例外にしない
        body = "(v = (#{body}); r.frozen? ? #{out_of("a conversion that freezes the Hash")} : v)" if %i[update merge! replace].include?(name) && c == "h"
        # `a[-9] = v` の範囲の誤りは、凍結より先
        body = "r.frozen?#{" && !x.is_a?(Integer)" if name == :[]= && argc == 2} ? raise(FrozenError, \"can't modify frozen \#{r.class}: \#{r.inspect}\") : (#{body})" if form.include?("!") && c != "-"
        "return #{body} if #{instance("r", k)}"
      end
      "#{head}#{cases.map { "#{_1}; " }.join}#{other(name)}; end"
    end

    def unchanged = "(was = \"\#{r}\"; v = #{need(:to_str)}(x); r == was ? v : #{out_of("a conversion that changes the String")})"

    # 表にないクラスの受け手。メソッドのない組み込みの値なら NoMethodError になる。ファイルのクラスなら、ファイルのメソッドに渡す
    def other(name)
      return "x" if ConvertTable::NEUTRAL.include?(name)

      owners = @nodes.grep(Prism::ClassNode).select { |c| descendants(c).any? { |d| d.is_a?(Prism::DefNode) && d.name == name } }.map(&:name).uniq
      files = @nodes.grep(Prism::ClassNode).map { _1.name.to_s }.uniq
      mine = [*("#{files.inspect}.include?(r.to_s)" if name == :new), "#{CV}_user(r)", *owners.map { "r.is_a?(#{_1})" },
              *%i[Integer Float String Symbol Array Hash NilClass TrueClass FalseClass].reject { core_owners(name).include?(_1) }.map { "r.is_a?(#{_1})" }].uniq.join(" || ")
      "#{mine} ? x : #{CV}_none_in(x)"
    end

    def instance(x, k) = ConvertTable::BY_NAME.key?(k) ? "#{x}.class.to_s == \"#{k}\"" : "#{x}.is_a?(#{k})"

    def kind_text(c, argc)
      case c
      when "-" then "x"
      # Rational の桁は変換しない。整数でない値の例外は、呼び先が half: を調べた後に起こす
      when "d" then "x.nil? ? false : x"
      when "x" then out_of("a value with a conversion method")
      when "i" then "#{need(:to_int)}(x)"
      when "s" then "#{need(:to_str)}(x)"
      # `n.chr(e)` は、n が範囲の外なら e を見ない
      when "E" then "r < 0 || 4_294_967_295 < r ? x : #{encoding}(x)"
      when "c"
        # 相手のクラスに `<=>` があれば、それを呼ぶ
        ordered = @nodes.grep(Prism::DefNode).select { |d| d.name == :<=> }.map { |d| home(d)&.name or raise GiveUp }.uniq.map { "x.is_a?(#{_1}) ? #{out_of("a comparison with an object that has <=>")} : " }.join
        trying(:to_str) { "#{ordered}raise(ArgumentError, \"comparison of String with \#{x.class} failed\")" }
      when "b" then "r < i ? \"\" : #{kind_text("c", argc)}"
      when "S" then trying(:to_str) { "x" }
      when "e" then trying(:to_str) { "#{CV}_user(x) || #{wrong(:to_str)} ? raise(TypeError, \"wrong argument type \#{x.class} (expected Regexp)\") : x" }
      # 1つにしか分けないときは、区切りを見ない
      when "p" then "i == 1 ? \" \" : #{kind_text("e", argc)}"
      when "h" then "#{need(:to_hash)}(x)"
      when "r" then "x.is_a?(Hash) ? x : " + trying(:to_hash) { "#{need(:to_str)}(x)" }
      when "m" then trying(:to_str) { "#{need(:to_int)}(x)" }
      when "w"
        # 添字が見つからないか、長さが負なら、変換する前に例外
        missing = argc == 2 ? "(i.is_a?(String) ? r.index(i).nil? : i.is_a?(Range) ? r[i].nil? : false)" : "i < 0"
        # 置き換えるところは変換の前に決まるので、変換が文字列を書き換えたら読まない
        "#{missing} ? \"\" : #{unchanged}"
      # 位置が外れていれば、変換する前に nil
      when "n", "o"
        "i.is_a?(Integer) && (#{"i > r.size || " if c == "n"}i < -r.size) ? \"\" : #{unchanged}"
      end
    end
  end
end
