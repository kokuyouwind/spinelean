# frozen_string_literal: true

require "prism"
require "set"
require_relative "core_methods"

# String の作り方をプログラムの文面でたどり、`x.encoding` の x が UTF-8 か US-ASCII かを調べる
# （docs/decisions/2026-12-23-string-encoding.md）。harness/ast.rb が使う。信頼する基盤。
#
# 意味論の String は中身だけを持つので、ASCII だけの中身では CRuby の UTF-8（リテラルなど）と US-ASCII（`1.to_s` など）を区別できない。
# ここで言い切れたものだけ、ast.rb が encoding を添えて読む。言い切れないものは今までどおり意味論の対象外になる。
#
# 式ごとに印 [enc, type] をつける。enc は「その値の中（配列などの要素も含む）にある String」の種類の上限:
#   :u  どれも UTF-8              :a  US-ASCII の String（中身は必ず ASCII）      :b  ASCII-8BIT の空の String
#   :m  どれも UTF-8 か US-ASCII  :x  わからない
# type は :num・:str・:ascii（中身も ASCII だけの String）・:coll（その場で作った配列か Hash）・:strs（その場で作った、要素がどれも String の
# 配列。変数などに入れたら、後から別の要素が入るかもしれないので :coll にする）・nil（わからない）。
#
# 引数・インスタンス変数・定数・メソッドの値・ブロックに渡す値には、名前ごとに、プログラムのどこかから入る印を全部合わせて持つ（@vars）。
# 印が増えなくなるまで全体を読み直す。どの名前に入るか追えない所（Struct のメンバー・Proc の引数・配列の中身の書き換えなど）には
# UTF-8 の String しか入らないと仮定し、そうでない値が入る所があれば仮定を捨てて、リテラルとローカル変数だけから言えるものを読む。
class StringEncoding
  Label = Struct.new(:enc, :type)

  # 仮定に反する値が入る所を見つけた
  class Escape < StandardError; end

  ORDER = { nil => 0, u: 1, a: 2, b: 2, m: 3, x: 4 }.freeze

  # 受け手も引数も UTF-8 の String だけなら、値・ブロックに渡す値・受け手の後の中身もそうなる組み込みのメソッド。
  # harness/string_encoding_check.rb --table が CRuby で総当たりして確かめる
  KEEPS = %w[
    ! != !~ % & * ** + +@ - -@ / < << <= <=> == === =~ > >= >> [] []= ^ abs abs2 add add? all? allbits? any? anybits? append
    ascii_only? assoc at begin between? bit_length bsearch bytes bytesize byteslice capitalize capitalize! captures casecmp
    casecmp? ceil ceildiv center chars chomp chomp! chop chop! chunk_while clamp class clear close close_read close_write closed?
    closed_read? closed_write? codepoints collect combination compact compact! concat count cover? cycle default delete delete! delete?
    delete_at delete_if delete_prefix delete_prefix! delete_suffix delete_suffix! denominator detect difference dig digits div divmod
    downcase downcase! downto drop drop_while dump dup each each_byte each_char each_codepoint each_cons each_entry
    each_grapheme_cluster each_index each_key each_line each_pair each_slice each_value each_with_index each_with_object empty?
    encoding end end_with? entries eof? eql? equal? even? except external_encoding fdiv fetch fetch_values filter filter! filter_map
    find find_all find_index finite? first flat_map flatten flatten! floor freeze frozen? gcd getbyte getc grapheme_clusters grep
    grep_v group_by gsub gsub! has_key? has_value? hash hex include? index infinite? inject insert integer? intern internal_encoding
    intersection invert is_a? itself keep_if key key? keys kind_of? last lcm length lineno lineno= lines ljust lstrip lstrip! map map!
    match? max max_by member? merge merge! min min_by minmax modulo nan? negative? next next! nil? none? nonzero? numerator oct odd?
    one? ord partition permutation pop pos pos= positive? post_match pow pre_match pred prepend product push quo reduce reject reject!
    remainder replace respond_to? reverse reverse! reverse_each rewind rindex rjust rotate rotate! round rpartition rstrip rstrip! scan
    scrub scrub! select select! shift size slice! slice_when sort sort! sort_by sort_by! split squeeze squeeze! start_with? step store
    string strip strip! sub sub! succ succ! sum swapcase swapcase! take take_while tally tap tell times to_a to_ary to_f to_h to_i
    to_int to_str to_sym tr tr! tr_s tr_s! transform_keys transform_keys! transform_values transform_values! transpose truncate
    unicode_normalize unicode_normalize! unicode_normalized? union uniq uniq! unshift upcase upcase! update upto valid_encoding?
    value? values values_at with_index with_object write zero? zip | ~ slice readchar readbyte ungetc ungetbyte gets readline readlines
    append_as_bytes setbyte
  ].to_set.freeze

  # 引数がどの encoding でも、受け手の encoding を変えずにバイトを書き込むもの
  RAW_WRITES = %w[append_as_bytes setbyte].to_set.freeze

  # 値に String を含まない（か、受け手と引数の String を含まない）メソッド。どんな String を渡してもよい
  PLAIN = %w[
    == != === =~ !~ <=> < <= > >= eql? equal? include? member? key? has_key? value? has_value? start_with? end_with? index rindex
    find_index casecmp casecmp? count match? is_a? kind_of? nil? respond_to? between? bytesize length size empty? any? all? none? one?
    to_i to_f hash encoding valid_encoding? ascii_only? ord bytes getbyte frozen? zero? hex oct to_sym intern ! codepoints
    byteindex byterindex each_byte
  ].to_set.freeze

  # 受け手が UTF-8 の String なら、引数の String が UTF-8 か US-ASCII（ASCII だけ）のどちらでも、値も受け手も UTF-8 のまま
  TAKES_ASCII = %w[
    + % center ljust rjust sub sub! gsub gsub! tr tr! tr_s tr_s! delete delete! squeeze squeeze! delete_prefix delete_prefix!
    delete_suffix delete_suffix! chomp chomp! split lines each_line scan
  ].to_set.freeze
  # 上に加えて、受け手が String だと分かっているときだけのもの（配列なら引数を要素に入れる）
  TAKES_ASCII_STR = %w[<< concat prepend insert].to_set.freeze

  # US-ASCII の String のメソッドで、引数が ASCII だけなら値も US-ASCII になるもの
  KEEPS_ASCII = %w[
    upcase downcase capitalize swapcase reverse succ next strip lstrip rstrip chomp chop chr squeeze delete tr tr_s sub gsub ljust
    rjust center + * dup itself to_s to_str delete_prefix delete_suffix +@ freeze [] slice
  ].to_set.freeze

  # いつも String を返すが、UTF-8 とは限らないもの（仮定のもとでは UTF-8 か US-ASCII）
  TO_STRING = %w[to_s inspect name id2name join].to_set.freeze
  # ほかの encoding になりうる String を返すが、受け手や引数の String には触らないもの
  MAKES_OTHER = %w[b encode read pread unpack unpack1 pack message full_message backtrace match named_captures names rationalize
                   strftime source crypt chr].to_set.freeze

  # ブロックの値を捨てるか、真偽・順序だけを見る組み込みのメソッド
  BLOCK_IGNORED = %w[each each_with_index each_char each_byte each_line each_pair each_key each_value each_slice each_cons each_entry
                     each_index reverse_each times upto downto step tap each_with_object cycle loop select filter reject any? all?
                     none? one? find detect find_index index count partition take_while drop_while sort_by min_by max_by delete_if
                     keep_if select! filter! reject! sort sort_by! each_codepoint each_grapheme_cluster].to_set.freeze
  # ブロックの値を集めて新しい値にする組み込みのメソッド
  BLOCK_COLLECTED = %w[map collect flat_map filter_map group_by to_h sum inject reduce then yield_self gsub sub transform_values
                       transform_keys catch].to_set.freeze

  # ブロックなしで呼ぶと Enumerator を作るもの（`count`・`sum`・`sort` のように、ブロックなしでも値を返すものを除く）
  MAKES_ENUMERATOR = (BLOCK_IGNORED + BLOCK_COLLECTED + %w[map! collect! transform_keys! transform_values! chunk_while slice_when to_enum
                                                           each_entry with_index with_object] -
                      %w[count sum inject reduce to_h sort any? all? none? one? index find_index catch loop gsub sub]).freeze

  # String の encoding を変えうる呼び出し。仮定を捨てたときは、これがあればローカル変数の String について何も言わない
  MUTATES = %w[<< concat prepend insert []= replace append push unshift store sub! gsub! tr! tr_s!].to_set.freeze

  NUM_OPS = %w[+ - * / % ** -@ +@ abs].to_set.freeze
  NUM_RESULTS = %w[length size to_i bytesize count ord hex oct].to_set.freeze

  def initialize(root)
    @root = root
    nodes = descendants(root)
    @defs = nodes.grep(Prism::DefNode).map { _1.name.to_s }.to_set
    calls = nodes.grep(Prism::CallNode)
    # Struct・Data のメンバーに入る値は追わない
    @members = Set.new
    calls.select { |c| c.receiver.nil? && %i[attr_reader attr_writer attr_accessor].include?(c.name) || record?(c) }.each do |c|
      syms = (c.arguments&.arguments || []).grep(Prism::SymbolNode).map(&:unescaped)
      @defs.merge(syms).merge(syms.map { "#{_1}=" })
      @members.merge(syms) if record?(c)
    end
    @consts = nodes.grep(Prism::ConstantWriteNode).map(&:name).to_set |
              nodes.select { |n| n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode) }
                   .filter_map { |n| n.constant_path.name if n.constant_path.is_a?(Prism::ConstantReadNode) }.to_set
    @records = (nodes.grep(Prism::ConstantWriteNode).select { record?(_1.value) }.map(&:name) +
                nodes.grep(Prism::ClassNode).select { record?(_1.superclass) }.filter_map { _1.constant_path.name if _1.constant_path.respond_to?(:name) }).to_set
    # クラスやモジュールではなく、配列などの値かもしれない定数（`ROWS.map { }` は組み込みのメソッド）
    @value_consts = nodes.grep(Prism::ConstantWriteNode).reject { |w| record?(w.value) || class_new?(w.value) }.map(&:name).to_set << :ARGV
    @opens_builtin = @consts.any? { CoreMethods::CLASSES.include?(_1.to_s) }
    # Symbol の `[]`・`slice` は US-ASCII の String を返すので、Symbol の値がありうるプログラムの `x[i]` は何も言わない
    keys = calls.select { |c| %i[[] attr_reader attr_writer attr_accessor private public inject reduce].include?(c.name) || record?(c) }
                .flat_map { |c| c.arguments&.arguments || [] }.grep(Prism::SymbolNode) +
           nodes.grep(Prism::BlockArgumentNode).map(&:expression).grep(Prism::SymbolNode)
    @symbols = (nodes.grep(Prism::SymbolNode).size + nodes.grep(Prism::InterpolatedSymbolNode).size > keys.size) ||
               calls.any? { |c| %i[to_sym intern __method__ methods members].include?(c.name) }
    @labels = {}.compare_by_identity
    # 引数を黙って渡す先: lambda・proc の `f[x]`・`f === x` と、組み込みのメソッドが呼ぶこのファイルの `==` など
    @procs = nodes.any? { _1.is_a?(Prism::LambdaNode) || _1.is_a?(Prism::BlockParameterNode) } || calls.any? { %i[proc lambda method to_proc].include?(_1.name) }
    @enumerators = calls.any? { |c| c.receiver && c.block.nil? && MAKES_ENUMERATOR.include?(c.name.to_s) }
    @compares = @defs.intersect?(%w[== === <=> eql? coerce].to_set)
    begin
      raise Escape if @defs.intersect?(%w[method_missing respond_to_missing?].to_set)

      solve(true)
    rescue Escape
      solve(false)
    end
  end

  # 式 node の値の String の種類: `:u`・`:a`・`:b`・`:to_s`（`r.to_s` で、r が String なら UTF-8、数・nil・真偽値・Symbol なら
  # その `to_s`）。言い切れなければ nil
  def of(node)
    l = @labels[node] or return nil
    return l.enc if %i[u a b].include?(l.enc)
    return :join if joined_strings?(node)
    # `n.chr` は 128 未満なら US-ASCII。128 以上なら意味論の値がバイト列の String で、encoding を持っている
    return :chr if node.is_a?(Prism::CallNode) && node.name == :chr && node.receiver && node.arguments.nil? && node.block.nil? &&
                 !record_name?("chr") && @labels[node.receiver]&.type == :num

    :to_s if to_s_of_clean?(node)
  end

  # 要素がどれも UTF-8 の String の配列の `join` か。空でなければ最初の要素の encoding で UTF-8、空の配列なら US-ASCII
  def joined_strings?(node)
    return false unless node.is_a?(Prism::CallNode) && node.name == :join && node.receiver && node.block.nil? && !record_name?("join")

    recv = @labels[node.receiver]
    recv&.type == :strs && recv.enc == :u && (node.arguments&.arguments || []).all? { %i[u a].include?(@labels[_1]&.enc) }
  end

  # 値が String だと文面から分かるか
  def string?(node) = %i[str ascii].include?(@labels[node]&.type)

  # 値が Integer か Float だと文面から分かるか
  def number?(node) = @labels[node]&.type == :num

  private

  def descendants(node)
    acc = []
    stack = [node]
    while (n = stack.pop)
      acc << n
      stack.concat(n.compact_child_nodes.reverse)
    end
    acc
  end

  def record?(node)
    node.is_a?(Prism::CallNode) && node.receiver.is_a?(Prism::ConstantReadNode) &&
      ((node.receiver.name == :Struct && node.name == :new) || (node.receiver.name == :Data && node.name == :define))
  end

  def to_s_of_clean?(node)
    node.is_a?(Prism::CallNode) && node.name == :to_s && node.receiver && node.arguments.nil? && node.block.nil? &&
      !node.safe_navigation? && @labels[node.receiver]&.enc == :u
  end

  # ローカル変数の印が変わらなくなるまで読む。印は増えるだけなので止まる
  def solve(clean)
    @clean = clean
    @vars = {}
    @mutates = false
    loop do
      before = [@vars.dup, @mutates]
      @labels.clear
      @scope = @root
      @method = nil
      @fresh_only = fresh_vars
      visit(@root.statements)
      break if before == [@vars, @mutates]
    end
  end

  # `x = []`・`x = {}` のように、その場で作った配列か Hash だけを代入するローカル変数（ほかの名前から同じものを指さない）。
  # スコープによらず、名前だけで調べる
  def fresh_vars
    @fresh_vars ||= begin
      all = descendants(@root).select { |n| n.class.name.match?(/LocalVariable.*Node\z|Parameter.*Node\z/) && n.respond_to?(:name) && !n.is_a?(Prism::LocalVariableReadNode) }
      good, bad = all.partition { |n| n.is_a?(Prism::LocalVariableWriteNode) && (n.value.is_a?(Prism::ArrayNode) || n.value.is_a?(Prism::HashNode)) }
      good.map(&:name).to_set - bad.map(&:name).to_set
    end
  end

  U = Label.new(:u, nil).freeze
  X = Label.new(:x, nil).freeze
  NUM = Label.new(:u, :num).freeze

  # どこから入るか追っていない値
  def base = @clean ? U : X

  # 名前ごとに集めた印。key は [:arg, メソッド]・[:ret, メソッド]・[:yield, メソッド]・[:block, メソッド]・[:ivar, 名前]・[:const, 名前]
  def named(key) = join(base, @vars[key])

  def put(key, label)
    @vars[key] = join(@vars[key], stored(label)) if label
  end

  # 名前に入れた値の印。配列には後から別の要素が入りうる
  def stored(label) = label.type == :strs ? Label.new(label.enc, :coll) : label

  def join(a, b)
    return b || a if a.nil? || b.nil?

    enc = if a.enc == b.enc then a.enc
      elsif [a.enc, b.enc].include?(:b) || [a.enc, b.enc].include?(:x) then :x
      elsif ORDER[a.enc] == ORDER[b.enc] || [a.enc, b.enc].include?(:a) then :m
      else ORDER[a.enc] > ORDER[b.enc] ? a.enc : b.enc
      end
    type = if a.type == b.type then a.type
      elsif ([a.type, b.type] - %i[str ascii]).empty? then :str
      end
    Label.new(enc, type)
  end

  def strs?(label) = %i[str ascii].include?(label.type)

  def joins(list) = list.compact.reduce { join(_1, _2) } || U

  # どの名前に入るか追えない所に入る値
  def flow(label)
    if label && label.enc != :u
      raise Escape if @clean

      # 中身を書き換えるメソッドまで届いて、変数が指す配列などに入るかもしれない
      @mutates = true
    end
    label
  end

  def assign_var(name, label)
    key = [@scope, name]
    @vars[key] = join(@vars[key], stored(label))
  end

  def read_var(name)
    l = @vars[[@scope, name]] || base
    # 仮定を捨てたときは、書き換えが encoding を変えているかもしれない
    !@clean && @mutates && l.type != :num ? X : l
  end

  def visit(node)
    return U if node.nil?

    @labels[node] = label(node)
  end

  def label(node)
    case node
    when Prism::StatementsNode
      node.body.map { visit(_1) }.last || U
    when Prism::ParenthesesNode then visit(node.body)
    when Prism::StringNode
      return X if node.forced_binary_encoding? || node.unescaped.encoding != Encoding::UTF_8

      Label.new(:u, node.unescaped.ascii_only? ? :ascii : :str)
    when Prism::IntegerNode, Prism::FloatNode then NUM
    when Prism::RationalNode, Prism::ImaginaryNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::SymbolNode,
         Prism::RetryNode, Prism::RegularExpressionNode, Prism::AliasMethodNode then U
    when Prism::SelfNode then base
    when Prism::InstanceVariableReadNode then named([:ivar, node.name])
    when Prism::InterpolatedStringNode then interpolation(node)
    when Prism::EmbeddedStatementsNode then visit(node.statements)
    when Prism::ArrayNode
      ls = node.elements.map { visit(_1) }
      Label.new(joins(ls).enc, !ls.empty? && ls.all? { strs?(_1) } && node.elements.none?(Prism::SplatNode) ? :strs : :coll)
    when Prism::HashNode, Prism::KeywordHashNode
      Label.new(joins(node.elements.map { visit(_1) }).enc, :coll)
    when Prism::AssocNode then Label.new(join(visit(node.key), visit(node.value)).enc, nil)
    when Prism::SplatNode, Prism::AssocSplatNode, Prism::ImplicitNode
      visit(node.is_a?(Prism::SplatNode) ? node.expression : node.value)
    when Prism::RangeNode then range(visit(node.left), visit(node.right), node.left, node.right)
    when Prism::LocalVariableReadNode then read_var(node.name)
    when Prism::LocalVariableWriteNode
      # `x = y = []` の x も同じものを指すので、y に後から入るものも含めた印を渡す
      assign_var(node.name, visit(node.value))
      read_var(node.name)
    when Prism::LocalVariableOrWriteNode, Prism::LocalVariableAndWriteNode
      assign_var(node.name, visit(node.value))
      join(read_var(node.name), U)
    when Prism::LocalVariableOperatorWriteNode
      operator(read_var(node.name), node.binary_operator.to_s, visit(node.value)).tap { assign_var(node.name, _1) }
    when Prism::InstanceVariableWriteNode, Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableAndWriteNode
      put([:ivar, node.name], visit(node.value))
      named([:ivar, node.name])
    when Prism::InstanceVariableOperatorWriteNode
      put([:ivar, node.name], operator(named([:ivar, node.name]), node.binary_operator.to_s, visit(node.value)))
      named([:ivar, node.name])
    when Prism::ConstantWriteNode
      return visit_record(node.value) if record?(node.value)

      put([:const, node.name], visit(node.value))
      named([:const, node.name])
    # グローバル変数を読んだ値はいつも言い切れない
    when Prism::GlobalVariableWriteNode, Prism::GlobalVariableOperatorWriteNode
      visit(node.value)
      X
    when Prism::ConstantReadNode then constant(node.name)
    when Prism::ConstantPathNode
      # `Math::PI` などの数・`Encoding::X`・このファイルのモジュールの定数
      parent = node.parent.is_a?(Prism::ConstantReadNode) ? node.parent.name : nil
      %i[Math Float Integer Encoding].include?(parent) ? U : (own_const?(parent, node.name) ? named([:const, node.name]) : X)
    when Prism::IfNode, Prism::UnlessNode
      visit(node.predicate)
      other = node.is_a?(Prism::IfNode) ? node.subsequent : node.else_clause
      join(visit(node.statements), visit(other))
    when Prism::ElseNode, Prism::EnsureNode then visit(node.statements)
    when Prism::AndNode, Prism::OrNode then join(visit(node.left), visit(node.right))
    when Prism::WhileNode, Prism::UntilNode
      visit(node.predicate)
      visit(node.statements)
      jumps?(node, Prism::BreakNode) ? base : U
    when Prism::CaseNode
      pred = visit(node.predicate)
      flow(pred) if @compares || @procs
      joins(node.conditions.map { visit(_1) } + [visit(node.else_clause)])
    when Prism::WhenNode
      node.conditions.each { visit(_1) }
      visit(node.statements)
    when Prism::BeginNode
      ls = [visit(node.statements), visit(node.rescue_clause), visit(node.else_clause)]
      visit(node.ensure_clause)
      joins(ls)
    when Prism::RescueNode
      targets(node.reference, X) if node.reference
      join(visit(node.statements), visit(node.subsequent))
    when Prism::RescueModifierNode then join(visit(node.expression), visit(node.rescue_expression))
    when Prism::MultiWriteNode
      l = Label.new(visit(node.value).enc, nil)
      node.lefts.each { targets(_1, l) }
      raise Escape if @clean && (node.rest || !node.rights.empty?)

      l
    when Prism::ReturnNode
      l = joins((node.arguments&.arguments || []).map { visit(_1) })
      returns(l)
      U
    when Prism::NextNode, Prism::BreakNode
      flow(joins((node.arguments&.arguments || []).map { visit(_1) }))
      U
    when Prism::YieldNode
      l = joins((node.arguments&.arguments || []).map { visit(_1) })
      return flow(l) && base if @method.nil? || IMPLICIT.include?(@method)

      put([:yield, @method], l)
      named([:block, @method])
    when Prism::SuperNode
      l = joins((node.arguments&.arguments || []).map { visit(_1) })
      # 親は組み込みのクラスかもしれない（Array の `push`、Struct の `initialize` など）
      flow(l)
      put(arg_key(@method), l) if @method
      visit_block(node.block, base) { flow(_1) } if node.block.is_a?(Prism::BlockNode)
      X
    when Prism::ForwardingSuperNode, Prism::NumberedReferenceReadNode, Prism::BackReferenceReadNode, Prism::GlobalVariableReadNode,
         Prism::DefinedNode then X
    when Prism::DefNode then definition(node)
    when Prism::ClassNode, Prism::ModuleNode
      visit_record(node.superclass) if node.is_a?(Prism::ClassNode) && record?(node.superclass)
      scoped(node) { visit(node.body) }
      U
    when Prism::LambdaNode
      proc_body(node)
      U
    when Prism::CallNode then call(node)
    else unknown(node)
    end
  end

  # 調べ方を決めていない節: 何が起きるか言わない。中で値が入る変数も言い切れない
  def unknown(node)
    raise Escape if @clean

    @mutates = true
    descendants(node).each { |n| assign_var(n.name, X) if n.class.name.match?(/Parameter|TargetNode/) && n.respond_to?(:name) && n.name }
    node.compact_child_nodes.each { visit(_1) }
    X
  end

  def constant(name)
    # 引数の文字列は、UTF-8 のロケールで起動すれば UTF-8（docs/decisions/2026-12-23-argv-frozen.md）
    return named([:const, name]) if @consts.include?(name) || name == :ARGV

    CoreMethods::CLASSES.include?(name.to_s) || %i[Set StringIO Math Comparable Enumerable Kernel].include?(name) ? U : X
  end

  def targets(node, label)
    case node
    when Prism::LocalVariableTargetNode then assign_var(node.name, label)
    when Prism::InstanceVariableTargetNode then put([:ivar, node.name], label)
    when Prism::MultiTargetNode then node.lefts.each { targets(_1, label) }
    else unknown(node)
    end
  end

  def scoped(node)
    saved = @scope
    @scope = node
    yield
  ensure
    @scope = saved
  end

  def definition(node)
    saved = @method
    @method = node.name.to_s
    scoped(node) do
      # `$stdout = obj` のあとの puts は、自分の `write` に US-ASCII の改行を渡す
      parameters(node.parameters, @method == "write" ? X : named(arg_key(@method)))
      returns(visit(node.body))
    end
    visit(node.receiver) if node.receiver
    U
  ensure
    @method = saved
  end

  # 組み込みのメソッドが、名前を書かなくても呼ぶこのファイルのメソッド（`each` は Enumerable のメソッド、`to_ary` は多重代入など）。
  # 値やブロックに渡す値がどこへ行くか追えない
  IMPLICIT = %w[each to_a to_ary to_h to_hash to_str to_proc call begin end succ].to_set.freeze

  # いま読んでいるメソッドの値
  def returns(label) = @method.nil? || IMPLICIT.include?(@method) ? flow(label) : put([:ret, @method], label)

  # Proc の本体。値は `call` した所の値で、`return` の行き先も追わない
  def proc_body(node)
    saved = @method
    @method = nil
    visit_block(node, base) { flow(_1) }
  ensure
    @method = saved
  end

  def parameters(params, label)
    return if params.nil?
    return unknown(params) unless params.is_a?(Prism::ParametersNode)

    params.compact_child_nodes.each do |p|
      case p
      when Prism::MultiTargetNode then multi_param(p, label)
      when Prism::OptionalParameterNode, Prism::OptionalKeywordParameterNode
        assign_var(p.name, label)
        assign_var(p.name, visit(p.value))
      else assign_var(p.name, label) if p.respond_to?(:name) && p.name
      end
    end
  end

  def multi_param(node, label)
    node.compact_child_nodes.each do |p|
      p.is_a?(Prism::MultiTargetNode) ? multi_param(p, label) : (assign_var(p.name, label) if p.respond_to?(:name))
    end
  end

  # ブロックか lambda の本体を読む。ブロックの値の印を渡す
  def visit_block(node, param)
    case node.parameters
    when nil then nil
    when Prism::BlockParametersNode then parameters(node.parameters.parameters, param)
    else unknown(node.parameters) # `_1`・`it`
    end
    l = visit(node.body)
    yield jumps?(node, Prism::NextNode) ? join(l, base) : l
  end

  # 値つきの `break v`・`next v` を中に含むか（仮定のもとでは v も UTF-8 なので、仮定を捨てたときだけ値を言い切れなくする）
  def jumps?(node, kind) = descendants(node).any? { _1.is_a?(kind) && _1.arguments }

  # `a..b`・`a.upto(b)` が渡す値。両端が数字だけの String なら、間の String は US-ASCII（`"08".upto("11")`）
  def range(from, to, from_node, to_node)
    l = Label.new(join(from, to).enc, nil)
    plain = [[from, from_node], [to, to_node]].any? do |x, n|
      x.type == :num || (n.is_a?(Prism::StringNode) && !n.unescaped.match?(/\A\d+\z/))
    end
    plain || l.enc != :u ? l : Label.new(:m, nil)
  end

  # Struct.new・Data.define（ブロックはクラスの本体）
  def visit_record(node)
    visit(node.block.body) if node.block.is_a?(Prism::BlockNode)
    U
  end

  # 式展開。最初の部分がリテラルか、部分が1つなら UTF-8。`"#{a}#{b}"` の encoding は最初の値の文字列で決まる
  def interpolation(node)
    parts = node.parts.map { visit(_1) }
    return X if parts.any? { %i[x b].include?(_1.enc) }

    ascii = ->(l, n) { l.enc == :a || l.type == :num || (l.type == :ascii && n.is_a?(Prism::StringNode)) }
    first = node.parts.first
    return Label.new(:a, :str) if node.parts.size > 1 && (parts[0].enc == :a || parts[0].type == :num) && parts.zip(node.parts).all? { ascii.(_1, _2) }

    known = first.is_a?(Prism::StringNode) || node.parts.size == 1 || (parts[0].enc == :u && %i[str ascii].include?(parts[0].type))
    Label.new(known ? :u : :m, :str)
  end

  # `Q::NAME` がこのファイルで代入した定数か（`class File` を開いたファイルの `File::SEPARATOR` は組み込みの値）
  def own_const?(parent, name)
    @consts.include?(parent) && @consts.include?(name) && !CoreMethods::CLASSES.include?(parent.to_s)
  end

  def class_name?(node) = node.is_a?(Prism::ConstantReadNode) && !@value_consts.include?(node.name)

  # `Class.new { }`・`Module.new { }`
  def class_new?(node)
    node.is_a?(Prism::CallNode) && node.name == :new && node.receiver.is_a?(Prism::ConstantReadNode) && %i[Class Module].include?(node.receiver.name)
  end

  def record_name?(name) = @defs.include?(name)

  # `x op= e` の値
  def operator(recv, name, arg) = builtin(name, recv, [arg], [nil], nil, nil)

  def call(node)
    name = node.name.to_s
    return visit_record(node) if record?(node)

    recv = node.receiver && visit(node.receiver)
    args = node.arguments&.arguments || []
    ls = args.map { visit(_1) }
    return builtin(name, recv, ls, args, node.block, node) if recv && !(node.receiver.is_a?(Prism::SelfNode) && record_name?(name)) &&
                                                             !class_name?(node.receiver)
    return class_call(node, name, ls) if class_name?(node.receiver)
    return own_call(node, ls) if record_name?(name)

    case name
    when "puts", "print", "require", "raise", "block_given?", "private", "public", "attr_reader", "attr_writer", "attr_accessor",
         "include", "printf", "Integer", "Float", "module_function", "srand"
      unknown_block(node)
      %w[Integer Float].include?(name) ? NUM : U
    when "p" then joins(ls)
    when "format", "sprintf"
      rest = joins(ls.drop(1))
      ls[0]&.enc == :u && rest.enc != :x && rest.enc != :b ? Label.new(:u, :str) : X
    when "proc", "lambda"
      node.block.is_a?(Prism::BlockNode) ? proc_body(node.block) : unknown_block(node)
      U
    when "loop"
      visit_block(node.block, U) { nil } if node.block.is_a?(Prism::BlockNode)
      base
    when "Array" then Label.new(joins(ls).enc, nil)
    when "String" then to_string(joins(ls))
    else
      flow(joins(ls))
      unknown(node)
    end
  end

  def unknown_block(node) = node.block && unknown(node.block)

  # 引数の種類を持つ名前。`new` に渡した値は、自分で定義した `self.new` にも initialize にも入りうる
  def arg_key(name) = [:arg, name == "new" ? "initialize" : name]

  # このファイルで定義したメソッド name に渡す値。`new` は initialize、代入のメソッドはインスタンス変数にも入る
  def pass(name, label)
    return if label.enc == :u && @clean

    # Struct の `new` に渡した値はメンバーに入る（クラスは Struct を何段か継承したものかもしれない）
    flow(label) if @members.include?(name.delete_suffix("=")) || (name == "new" && !@members.empty?)
    put(arg_key(name), label)
    put([:ivar, :"@#{name.delete_suffix('=')}"], label) if name.end_with?("=")
  end

  # このファイルで定義したメソッド name の値（attr_reader ならインスタンス変数）
  def returned(name) = join(named([:ret, name]), named([:ivar, :"@#{name}"]))

  # このファイルで定義したメソッドの呼び出し
  def own_call(node, args, name = node.name.to_s)
    pass(name, joins(args)) unless args.empty?
    case node.block
    when nil then nil
    when Prism::BlockNode then visit_block(node.block, named([:yield, name])) { own_block(name, _1) }
    else flow(visit(node.block.expression))
    end
    name == "new" ? base : returned(name)
  end

  # このファイルのメソッド name に渡したブロックの値（`&blk` で受け取るなら、`blk.call` の値になる）
  def own_block(name, label) = @procs ? flow(label) : put([:block, name], label)

  def class_call(node, name, args)
    c = node.receiver.name
    if @consts.include?(c)
      flow(joins(args)) if @records.include?(c) && !args.empty?
      # `Foo.name` のような、クラスが初めから持つメソッドは US-ASCII の String を返しうる
      return own_call(node, args) if record_name?(name) || %w[new []].include?(name) || !core_name?(name)
    end

    case [c, name]
    in [:String, "new"]
      return Label.new(args[0].enc, args[0].type && :str) if args.size == 1 && node.block.nil? && !node.arguments.arguments[0].is_a?(Prism::KeywordHashNode)

      args.empty? ? Label.new(:b, :str) : X
    in [:StringIO, "new"] if args.size == 1 && node.block.nil? then Label.new(args[0].enc, nil)
    in [:Array | :Hash | :Set, "new"]
      l = joins(args)
      return Label.new(l.enc, :coll) unless node.block

      return unknown(node.block) unless node.block.is_a?(Prism::BlockNode)

      visit_block(node.block, base) { flow(_1) }
      join(Label.new(l.enc, nil), base)
    in [:Math, _] | [:Integer, "sqrt"] then NUM
    else
      flow(joins(args)) unless args.empty?
      unknown_block(node)
      X
    end
  end

  def to_string(recv)
    case recv.type
    when :num then Label.new(:a, :str)
    when :str, :ascii then recv
    else Label.new(@clean && recv.enc != :x && recv.enc != :b ? :m : :x, :str)
    end
  end

  # レシーバつきの呼び出し。args は引数の印、nodes は引数の節（なければ nil の並び）
  def builtin(name, recv, args, nodes, blk, node)
    arg = args.empty? ? U : joins(args)
    own = record_name?(name)
    # このファイルで定義した名前なら、仮定に入る値だけを渡す。値は、組み込みにない名前なら仮定のとおり
    if own
      pass(name, arg) unless args.empty?
    elsif @opens_builtin && recv.enc != :u then flow(recv)
    end
    if name == "call" || (@procs && %w[[] ===].include?(name) && recv.type.nil?) || (@compares && arg.enc != :u)
      flow(arg)
      return base if name == "call" && blk.nil?
    end
    mutation(name, recv, args, nodes, node)
    recv = range(recv, arg, node&.receiver, nodes[0]) if name == "upto"
    result = value(name, recv, args, nodes, arg, node)
    # 組み込みのメソッドにない名前なら、呼ばれるのはこのファイルのメソッドだけ
    result = recv.enc == :u && !core_name?(name) ? returned(name) : join(result, returned(name)) if own
    return result unless blk

    result = with_block(name, recv, arg, blk, result, own)
    # 仮定を捨てたとき: ブロックが受け手や引数の中身を書き換えるか、`break v` で抜けるかもしれない
    !@clean && result.type != :num && (@mutates || jumps?(blk, Prism::BreakNode)) ? X : result
  end

  # 受け手や、受け手が持つ配列の中身を書き換える呼び出し
  def mutation(name, recv, args, nodes, node)
    return unless MUTATES.include?(name) || %w[force_encoding encode! binmode set_encoding].include?(name) || !known?(name)

    dirty = args.any? { _1.enc != :u }
    r = node&.receiver
    # いま作った String（`"a".dup.force_encoding(...)` など）はほかから指されていないので、変わるのはこの式の値だけ
    return if known_or_reencodes?(name) && fresh_string?(r) && !record_name?(name)

    # `out << x`: out がその場で作った配列だけを指すなら、中身が変わるのは out だけ
    if MUTATES.include?(name) && r.is_a?(Prism::LocalVariableReadNode) && @fresh_only.include?(r.name) && name != "replace"
      assign_var(r.name, Label.new(joins(args).enc, :coll)) if dirty
      return
    end
    # ASCII-8BIT の String は、バイトか ASCII だけの文字列を足しても ASCII-8BIT のまま
    return if recv.enc == :b && recv.type == :str && (RAW_WRITES + %w[<<]).include?(name) && !record_name?(name) && args.all? { %i[num ascii].include?(_1.type) }
    return if recv.enc == :u && known?(name) && (!dirty || takes_ascii?(name, recv, args))
    # 作ったばかりの値を書き換えて、その値だけを使う（`"a".b` などは KEEPS にないので、ここには来ない）
    raise Escape if @clean

    @mutates = true
  end

  REENCODES = %w[force_encoding encode!].freeze

  def known_or_reencodes?(name) = REENCODES.include?(name) || KEEPS.include?(name)

  # ほかの変数や配列から指されていない String を作る式か
  def fresh_string?(node)
    return true if node.is_a?(Prism::StringNode) || node.is_a?(Prism::InterpolatedStringNode)
    return fresh_string?(node.body.body[0]) if node.is_a?(Prism::ParenthesesNode) && node.body.is_a?(Prism::StatementsNode) && node.body.body.size == 1
    return false unless node.is_a?(Prism::CallNode) && node.receiver && !record_name?(node.name.to_s)

    %i[dup b +].include?(node.name) || (%i[+@ force_encoding].include?(node.name) && fresh_string?(node.receiver)) ||
      (node.name == :new && node.receiver.is_a?(Prism::ConstantReadNode) && node.receiver.name == :String && !@consts.include?(:String))
  end

  # `x.force_encoding("UTF-8")` か `x.force_encoding(Encoding::UTF_8)` か
  def utf8_name?(node)
    node.is_a?(Prism::StringNode) ? node.unescaped.casecmp?("UTF-8") : node.is_a?(Prism::ConstantPathNode) && node.slice == "Encoding::UTF_8"
  end

  # 値の作り方か、書き換えの有無を知っている名前か
  def known?(name)
    KEEPS.include?(name) || PLAIN.include?(name) || TO_STRING.include?(name) || MAKES_OTHER.include?(name) || record_name?(name)
  end

  CORE_NAMES = (CoreMethods::OBJECT + CoreMethods::SELF_CLASSES.values.flatten).to_set.freeze

  def core_name?(name)
    CORE_NAMES.include?(name) || [KEEPS, PLAIN, TO_STRING, MAKES_OTHER, TAKES_ASCII].any? { _1.include?(name) }
  end

  def takes_ascii?(name, recv, args)
    return false unless args.all? { %i[u a m].include?(_1.enc) }
    return true if TAKES_ASCII.include?(name)

    TAKES_ASCII_STR.include?(name) && %i[str ascii].include?(recv.type)
  end

  def value(name, recv, args, nodes, arg, node)
    # 引数のある `bytes`・`hex` は Random のメソッドで、ASCII-8BIT や US-ASCII の String を返す
    return X if %w[bytes hex].include?(name) && !args.empty?
    return NUM if NUM_RESULTS.include?(name) && !record_name?(name)
    return NUM if recv.type == :num && NUM_OPS.include?(name) && args.all? { _1.type == :num }
    return U if PLAIN.include?(name)
    return recv if RAW_WRITES.include?(name)

    if TO_STRING.include?(name)
      return literal_to_s(node, recv) if %w[to_s inspect].include?(name)
      return literal_join(node, recv, args) if name == "join" && node&.receiver.is_a?(Prism::ArrayNode) && !node.receiver.elements.empty?

      return Label.new(@clean && ![recv.enc, arg.enc].intersect?(%i[x b]) ? :m : :x, :str)
    end
    if %w[force_encoding encode].include?(name) && nodes.size == 1 && utf8_name?(nodes[0]) && !@consts.include?(:Encoding)
      return Label.new(:u, :str)
    end
    if name == "chr" && args.size == 1 && recv.type == :num && !@consts.include?(:Encoding)
      return Label.new(:u, :str) if utf8_name?(nodes[0])
      return Label.new(:a, :str) if %w[Encoding::US_ASCII Encoding::ASCII].include?(nodes[0]&.slice)
    end
    # Integer#chr は 128 以上なら ASCII-8BIT
    return recv if name == "chr" && args.empty? && %i[str ascii].include?(recv.type)
    return Label.new(:b, :str) if name == "b" && args.empty? && %i[str ascii].include?(recv.type)
    return Label.new(:x, nil) if MAKES_OTHER.include?(name) || !KEEPS.include?(name)
    return ascii_result(name, recv, args, nodes) if recv.enc == :a
    return Label.new(join(recv, arg).enc == :u ? :u : :x, nil) if recv.enc != :u && recv.enc != :m

    clean_result(name, recv, args, nodes, arg)
  end

  # `[a, b].join(sep)`: 最初の要素が UTF-8 の String なら UTF-8、要素も sep も数か US-ASCII（か ASCII だけの sep）なら US-ASCII
  def literal_join(node, recv, args)
    ls = node.receiver.elements.map { @labels[_1] }
    unknown = Label.new(@clean && ![recv.enc, *args.map(&:enc)].intersect?(%i[x b]) ? :m : :x, :str)
    return unknown if unknown.enc == :x || node.receiver.elements.any?(Prism::SplatNode)
    return Label.new(:u, :str) if ls[0].enc == :u && strs?(ls[0])

    ls.all? { _1.enc == :a || _1.type == :num } && args.all? { _1.enc == :a || _1.type == :ascii } ? Label.new(:a, :str) : unknown
  end

  def literal_to_s(node, recv)
    r = node&.receiver
    return Label.new(:a, :str) if [Prism::NilNode, Prism::TrueNode, Prism::FalseNode].any? { r.is_a?(_1) }
    return Label.new(r.unescaped.ascii_only? ? :a : :u, :str) if r.is_a?(Prism::SymbolNode) && node.name == :to_s
    # `"a".inspect` は、UTF-8 のロケールで起動すれば UTF-8（`ARGV` と同じ前提。docs/decisions/2026-12-23-argv-frozen.md）
    return Label.new(:u, :str) if node&.name == :inspect && strs?(recv) && %i[u a].include?(recv.enc)
    return Label.new(@clean && recv.enc != :x ? :m : :x, :str) if node&.name == :inspect && recv.type != :num

    to_string(recv)
  end

  # US-ASCII の String のメソッド。引数の String は ASCII だけのもの
  def ascii_result(name, _recv, args, nodes)
    ok = KEEPS_ASCII.include?(name) && args.zip(nodes).all? do |l, n|
      l.type == :num || (!%w[[] slice].include?(name) && (l.enc == :a || l.type == :ascii || n.is_a?(Prism::RegularExpressionNode))) ||
        (%w[[] slice].include?(name) && n.is_a?(Prism::RangeNode))
    end
    # `s[9]` は nil になりうる
    ok ? Label.new(:a, %w[[] slice].include?(name) ? nil : :str) : Label.new(:x, nil)
  end

  STR_TO_STR = %w[+ % upcase downcase capitalize swapcase reverse succ next strip lstrip rstrip chomp chop squeeze delete tr tr_s sub gsub
                  ljust rjust center * dup itself to_str delete_prefix delete_suffix +@ freeze << concat prepend insert clear].to_set.freeze

  # String を分けて、String の配列を返すもの
  SPLITS = %w[split chars lines].to_set.freeze
  # 配列の要素を選ぶか並べ替えた配列を返すもの
  SAME_ELEMS = %w[select filter reject sort sort_by uniq reverse take drop take_while drop_while dup to_a].to_set.freeze

  def clean_result(name, recv, args, nodes, arg)
    str = %i[str ascii].include?(recv.type)
    type = :str if str && STR_TO_STR.include?(name)
    type = :strs if (str && SPLITS.include?(name)) || (recv.type == :strs && SAME_ELEMS.include?(name))
    # 配列 * String は join
    return Label.new(:m, nil) if name == "*" && !str && recv.type != :num && args[0]&.type != :num
    if %w[[] slice].include?(name) && @symbols && !%i[str ascii coll strs].include?(recv.type) && !nodes[0].is_a?(Prism::SymbolNode)
      return X
    end
    return Label.new(recv.enc, type) if arg.enc == :u
    if takes_ascii?(name, recv, args)
      # `x + s` の s が String だと分かれば、x は配列ではない
      return Label.new(recv.enc, type) if str || args.all? { %i[str ascii num].include?(_1.type) }

      return Label.new(:m, nil)
    end
    Label.new(arg.enc == :a ? :m : (join(recv, arg).enc), nil)
  end

  def with_block(name, recv, arg, blk, result, own)
    unless blk.is_a?(Prism::BlockNode)
      e = blk.expression
      if e.is_a?(Prism::SymbolNode)
        # `&:sym` は要素の sym を呼ぶブロック
        elem = Label.new(recv.enc, elem_type(name, recv))
        body = builtin(e.unescaped, elem, [], [], nil, nil)
        return block_result(name, body, result, own)
      end
      flow(visit(e)) if e
      flow(recv)
      flow(arg)
      return join(result, base)
    end
    fold = %w[inject reduce each_with_object].include?(name)
    param = Label.new(fold ? join(recv, arg).enc : recv.enc, one_param?(blk) ? elem_type(name, recv) : nil)
    # `unpack` などは、値と同じ種類の String をブロックに渡す
    param = join(param, result) unless KEEPS.include?(name) || (own && !core_name?(name))
    param = join(param, named([:yield, name])) if own
    out = nil
    visit_block(blk, param) do |body|
      if %w[inject reduce].include?(name) && !own
        # `_1`・`it` のブロックは visit_block が中を追わない
        parameters(blk.parameters.parameters, Label.new(body.enc, nil)) if blk.parameters.is_a?(Prism::BlockParametersNode)
        result = join(result, body)
      end
      out = block_result(name, body, result, own)
    end
    # `break v` で抜けると、配列でない値になる
    out.type == :strs && jumps?(blk, Prism::BreakNode) ? Label.new(out.enc, nil) : out
  end

  # 配列の要素をそのまま1つずつブロックに渡すもの
  EACH_ELEM = %w[map collect each select filter reject filter_map sort_by].to_set.freeze

  # `:strs` の配列の要素を渡すブロックの引数は String
  def elem_type(name, recv) = recv.type == :strs && EACH_ELEM.include?(name) && !record_name?(name) ? :str : nil

  # 引数が `|x|` の1つだけのブロックか（`|x, y|` の y は nil になる）
  def one_param?(blk)
    ps = blk.parameters.is_a?(Prism::BlockParametersNode) && blk.parameters.parameters
    ps && ps.compact_child_nodes.size == 1 && ps.requireds.size == 1 && ps.requireds[0].is_a?(Prism::RequiredParameterNode)
  end

  # ブロックの値の印 body から、呼び出しの値の印を決める
  def block_result(name, body, result, own)
    own_block(name, body) if own
    # `a.map!` のようなブロックなしの呼び出しが作った Enumerator に `each { }` を呼ぶと、ブロックの値は元のメソッドに渡る
    if body.enc != :u && @enumerators && name.match?(/\A(each|with|reverse_each)/)
      flow(body)
      return join(result, body)
    end
    if !(BLOCK_IGNORED.include?(name) || BLOCK_COLLECTED.include?(name))
      flow(body) unless own && !KEEPS.include?(name)
      @mutates = true if body.enc != :u
      return join(result, body)
    end
    return result unless BLOCK_COLLECTED.include?(name)

    Label.new(join(result, body).enc, %w[map collect].include?(name) && strs?(body) && !own ? :strs : nil)
  end
end
