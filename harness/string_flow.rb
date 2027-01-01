# frozen_string_literal: true

# String の同一性か凍結が見えうる式を探す（docs/decisions/2026-12-25-string-identity.md）。証明の外で、信頼する基盤ではない:
# 見落としても、意味論が対象外で止まるだけで、誤った値にはならない（包んでよい式かどうかは fresh_strings.rb が決める）。
#
# `equal?`・`frozen?` で調べる式と、書き換えるメソッドの受け手から始めて、その値になりうる式を逆向きにたどる。
# ローカル変数はメソッドの定義ごと、インスタンス変数・定数・グローバル変数は名前だけで区別する。引数と戻り値は、名前の同じメソッドを
# まとめてたどる。配列・Hash の要素とブロックの引数は、どの入れ物のものかを区別しない。
class StringFlow
  # 受け手そのものを返しうる組み込みのメソッド
  SAME = %w[itself to_s to_str +@ -@ freeze then tap dedup].freeze
  # 引数を配列・Hash にしまう組み込みのメソッド
  STORES = %w[push unshift append insert store fill << []= fetch concat replace %exec].freeze

  # いつも新しいオブジェクトを返す組み込みのメソッド（受け手や要素そのものは返さない）
  MAKES = %w[dup clone to_ary to_h %str_new %fresh split chars map collect flat_map select filter reject filter_map sort sort_by to_a keys values zip
             flatten uniq compact drop take reverse rotate bytes codepoints lines partition rpartition scan each_slice group_by].freeze
  # 要素の1つを返す組み込みのメソッド
  PICKS = %w[[] at first last].freeze

  # 配列を分けて代入した値
  PART = { t: "%part" }.freeze

  # program: ast.rb の JSON。mutators: 受け手を書き換えるメソッドの名前。asks: 同一性か凍結を調べる内部の呼び出し。
  # added: 書き換えが足したクラスとメソッドか。その中の呼び出しからは始めない
  # fresh: いつも新しい String を返すメソッドの名前。ブロックは、書き換えるメソッドの受け手とそれを囲む定義から、配列とわかるかを返す
  # wide: どの式も、同一性か凍結が見えうるとみなす（docs/decisions/2027-01-01-string-sharing.md）
  def initialize(program, mutators:, asks:, fresh:, added:, asking: false, seeds: nil, wide: false, &array)
    @array = array
    @wide = wide
    @mutators = mutators
    @asks = asks
    @fresh = fresh
    @asking = asking
    @seeding = seeds
    @defs = Hash.new { |h, k| h[k] = [] }
    @args = Hash.new { |h, k| h[k] = [] }
    @values = Hash.new { |h, k| h[k] = [] }
    @elements = []
    @block_values = []
    @block_params = Set.new
    @scopes = {}
    @readers = Set.new
    @lists = Set.new
    @stored = Hash.new { |h, k| h[k] = [] }
    @seeds = []
    @seen = Set.new.compare_by_identity
    @keys = Set.new
    # Method の値の `==` は、受け手の同一性を調べる（source_rewrite_methods.rb の `__sr_one`）
    @method_eq = program.any? { _1[:t] == "def" && _1[:name] == "__sr_one" }
    @sets = []
    @literals = {}
    program.each do |top|
      @added = added.call(top)
      index(top)
    end
    # `x[i] = t` の x は、ほとんどが配列か Hash。リテラルの String が変数と引数だけを通って届くときだけ数える
    @sets.each { |r, scope| @seeds << [r, scope] if literal_reaches?(r, scope) }
    @work = @seeds.reject { |n, scope| list?(n, scope) }
    follow(*@work.pop) until @work.empty?
  end

  def seen?(n) = @wide || @seen.include?(n)

  # 調べる式か書き換える受け手から、たどって届いた式か
  def reached?(n) = @seen.include?(n)

  # たどった式に、ファイルのクラスのオブジェクトを作るものがあるか
  def made_objects? = @seen.any? { _1[:t] == "new" }

  # 変数 name の値の同一性か凍結が見えうるか
  def asked?(name, scope) = @wide || @keys.include?([scope.__id__, name])

  # 書き換えた後のノード new を、元のノード old と同じに扱う
  def moved(old, new) = reached?(old) && @seen << new

  # 文面にない名前でメソッドを呼びうる組み込みのメソッド
  DYNAMIC = %w[send __send__ public_send method instance_method public_method to_proc instance_exec %exec].freeze

  # n の値が String なら、必ずまだ書き換えていないリテラルか。変数は、代入（引数なら渡す値と既定値も）が全部そうであるものだけ
  def literal?(n, scope, depth = 0)
    return false if depth > 8 || !n.is_a?(Hash)

    case n[:t]
    when "str", "nil", "true", "false", "int", "float", "sym" then true
    when "neg" then literal?(n[:arg], scope, depth + 1)
    when "var" then literal_var?(key(n, scope), scope, depth + 1)
    when "call" then n[:args].empty? && literal_body?(n[:name])
    when "send"
      if n[:name] == "[]" && n[:recv].is_a?(Hash) && n[:recv][:t] == "array" then n[:recv][:elems].all? { literal?(_1, scope, depth + 1) }
      else n[:recv].is_a?(Hash) && n[:recv][:t] == "self" && n[:args].empty? && literal_body?(n[:name])
      end
    else false
    end
  end

  def literal_body?(name)
    ds = @defs[name[/[^.#]+\z/] || name]
    !ds.empty? && ds.all? { _1[:body].is_a?(Hash) && _1[:body][:t] == "str" }
  end

  def literal_var?(key, scope, depth)
    return false if @block_params.include?(key)
    return true if (@open ||= {})[key]

    @open[key] = true
    given = @values.fetch(key, [])
    if (i = scope && scope[:params].index(key[1]))
      calls = @args.fetch(scope[:name][/[^.#]+\z/] || scope[:name], [])
      given += [[nil, nil]] if @dynamic || calls.empty?
      given += calls.filter_map { |args, s| [args[i], s] if i < args.size }
    end
    !given.empty? && given.all? { |v, s| literal?(v, s, depth) }
  ensure
    @open.delete(key) if depth && @open && given
  end

  def block_param?(name) = @block_params.any? { |_, x| x == name }

  # 名前 name の変数に代入した式の全部。引数の名前でもあれば、中身のわからない値を含める
  def assigned(name)
    vs = @values.select { |k, _| (k.is_a?(Array) ? k[1] : k) == name }.values.flatten(1).map(&:first)
    block_param?(name) || @defs.each_value.any? { |ds| ds.any? { _1[:params].include?(name) } } ? vs + [PART] : vs
  end

  # 配列・Hash の要素かブロックの引数の同一性が見えうる
  def elements? = @wide || @keys.include?(:elements)

  private

  # 中身の同じメソッドの定義は1つとみなす。変数の鍵には、定義のハッシュを何度も計算しないように番号を使う
  def index(top)
    stack = [[top, nil]]
    until stack.empty?
      n, scope = stack.pop
      case n
      when Array then n.each { stack << [_1, scope] }
      when Hash
        scope = @scopes[n] ||= n if n[:t] == "def"
        note(n, scope)
        n.each_value { stack << [_1, scope] }
      end
    end
  end

  def note(n, scope)
    @seeding&.call(n)&.each { @seeds << [_1, scope] } unless @added
    # 受け手を返す Proc（`->() { o }`）
    if @method_eq && n[:t] == "new" && n[:class] == "Method__sr_object"
      n[:args].each { |a| @seeds << [a[:body].merge(t: "var"), scope] if a[:t] == "proc" && %w[var cvar].include?(a.dig(:body, :t)) }
    end
    case n[:t]
    when "def"
      @defs[n[:name]] << n
      n[:defaults]&.each { |d| n[:params].each { |x| @values[[scope.__id__, x]] << [d, scope] } }
    when "reader" then @readers << n[:name]
    when "assign", "ivar_set", "cassign", "const_set" then @values[key(n, scope)] << [n[:value], scope]
    when "masgn"
      n[:targets].each_with_index { |t, i| @values[key(t, scope)] << [n[:values].size == n[:targets].size ? n[:values][i] : PART, scope] }
      # 配列でない1つの値は、はじめの変数に入る
      @values[key(n[:targets][0], scope)] << [n[:values][0], scope] if n[:values].size == 1 && n[:targets].size > 1
    when "call", "call_block", "call_proc" then called(n[:name], n[:args], scope)
    when "new"
      called("initialize", n[:args], scope)
      n[:args].each { @elements << [_1, scope] }
    when "yield" then n[:args].each { @elements << [_1, scope] }
    when "array" then n[:elems].each { @elements << [_1, scope] } unless n[:elems].all? { _1[:t] == "str" } && !(@asking && n[:elems].size <= 64)
    when "hash" then n[:elems].each_with_index { |e, i| @elements << [e, scope] if i.even? }
    when "next" then @block_values << [n[:value], scope]
    when "send", "send_block", "send_proc" then note_send(n, scope)
    end
    return unless n[:params] && n[:t] != "def"

    @lists << [scope.__id__, n[:params][1]] if n[:name] == "each_with_object" && n[:args].to_a.dig(0, :t) == "array"

    n[:params].each { @block_params << [scope.__id__, _1] }
    @block_values << [n[:body], scope]
  end

  def note_send(n, scope)
    name = n[:name]
    @dynamic ||= DYNAMIC.include?(name) && !@added
    called(name, n[:args], scope)
    n[:args].each { @elements << [_1, scope] } if STORES.include?(name)
    @values["@#{name.delete_suffix('=')}"] << [n[:args].last, scope] if name.match?(/\A\w+=\z/)
    @stored[n[:recv][:name]] << n[:args].last if name == "[]=" && n[:recv][:t] == "const"
    return if @added

    if name == "%conv" then n[:args].drop(1).each { @seeds << [_1, scope] } if @asks.include?(n[:args][0][:v])
    elsif name == "[]=" then @sets << [n[:recv], scope]
    elsif @mutators.include?(name) && !(name == "<<" && (number?(n[:args][0]) || @array.call(n[:recv], scope))) then @seeds << [n[:recv], scope]
    end
  end

  # 書き換えていない String のリテラルが、変数・引数・枝だけを通って n の値になりうるか。変数の答え（`@literals`）は使い回す
  def literal_reaches?(n, scope)
    work = [[n, scope, nil]]
    seen = Set.new.compare_by_identity
    from = {}
    until work.empty?
      n, scope, via = work.pop
      next unless n.is_a?(Hash) && seen.add?(n)

      case n[:t]
      when "str" then return literal_through(via, from)
      when "if" then work << [n[:then], scope, via] << [n[:else], scope, via]
      when "or", "and" then work << [n[:lhs], scope, via] << [n[:rhs], scope, via]
      when "seq" then work << [n[:second], scope, via]
      when "var", "ivar", "cvar", "const"
        k = key(n, scope)
        return literal_through(via, from) if @literals[k]
        next if @literals.key?(k) || from.key?(k)

        from[k] = via
        work.concat(@values.fetch(k, []).map { [*_1, k] })
        i = k.is_a?(Array) && scope && scope[:params].index(k[1])
        @args.fetch(scope[:name][/[^.#]+\z/] || scope[:name], []).each { |args, s| work << [args[i], s, k] } if i
      end
    end
    from.each_key { |k| @literals[k] = false }
    false
  end

  # リテラルまでに通った変数に印をつける
  def literal_through(k, from)
    while k
      @literals[k] = true
      k = from[k]
    end
    true
  end

  # 配列とわかる式か。配列のリテラル、それだけを入れる定数・グローバル変数、配列の配列の要素、`each_with_object([])` のブロックの2つ目の引数
  def list?(n, scope)
    case n[:t]
    when "array" then true
    when "const" then (vs = @values.fetch(key(n, scope), [])).any? && vs.all? { |v, _| v[:t] == "array" }
    when "var" then @lists.include?(key(n, scope))
    when "send"
      return false unless n[:name] == "[]" && n[:recv][:t] == "const" && list?(n[:recv], scope)

      # `$log = []` は、`$log = [nil]; $log[0] = []` と読む
      held = @values[key(n[:recv], scope)].flat_map { |v, _| v[:elems] } + @stored[n[:recv][:name]]
      held.any? { _1[:t] == "array" } && held.all? { %w[array nil].include?(_1[:t]) }
    end
  end

  # 数とわかる引数。`xs << 0`・`xs << x * 2` は、ほとんどが配列に足すもの
  def number?(n) = !n.nil? && (n[:t] == "int" || (n[:t] == "binop" && n[:rhs][:t] == "int"))

  def called(name, args, scope) = @args[name[/[^.#]+\z/] || name] << [args, scope]

  def key(n, scope) = %w[var assign].include?(n[:t]) ? [scope.__id__, n[:name]] : n[:name]

  # n の値になりうる式を @work に足す
  def follow(n, scope)
    return unless n.is_a?(Hash) && @seen.add?(n)

    case n[:t]
    when "var", "ivar", "cvar", "const" then variable(key(n, scope), scope)
    when "assign", "ivar_set", "cassign", "const_set" then @work << [n[:value], scope]
    when "if" then @work << [n[:then], scope] << [n[:else], scope]
    when "or", "and" then @work << [n[:lhs], scope] << [n[:rhs], scope]
    when "seq" then @work << [n[:second], scope]
    when "rescue", "rescue_ex", "ensure" then @work.push([n[:body], scope], [n[:else], scope], *n[:handlers].to_a.map { [_1, scope] })
    when "case" then n[:bodies].each { @work << [_1, scope] }
    when "neg" then @work << [n[:arg], scope]
    when "call", "call_block", "call_proc" then result(n[:name])
    when "%part" then elements
    when "yield" then once(:blocks) { @work.concat(@block_values) }
    when "send", "send_block", "send_proc" then sent(n, scope)
    end
  end

  def once(key) = @keys.add?(key) && yield

  def variable(key, scope)
    once(key) do
      @work.concat(@values[key]) if @values.key?(key)
      next unless key.is_a?(Array)

      elements if @block_params.include?(key)
      i = scope && scope[:params].index(key[1])
      @args[scope[:name]].each { |args, s| @work << [args[i], s] } if i
    end
  end

  def elements = once(:elements) { @work.concat(@elements, @block_values) }

  def result(name)
    name = name[/[^.#]+\z/] || name
    once([:result, name]) { @defs[name].each { |d| @work << [d[:body], d] and returns(d) } if @defs.key?(name) }
  end

  def returns(d)
    stack = [d[:body]]
    until stack.empty?
      case n = stack.pop
      when Array then stack.concat(n)
      when Hash
        @work << [n[:value], d] if n[:t] == "return"
        stack.concat(n.values)
      end
    end
  end

  def sent(n, scope)
    name = n[:name]
    if @defs.key?(name) then result(name)
    elsif @readers.include?(name) then variable("@#{name}", scope)
    elsif name == "%conv" then n[:args].drop(1).each { @work << [_1, scope] }
    elsif SAME.include?(name) || name.start_with?("each") || @mutators.include?(name) then @work << [n[:recv], scope]
    # `[a, b][i]`
    elsif PICKS.include?(name) && n[:recv][:t] == "array" then n[:recv][:elems].each { @work << [_1, scope] }
    elsif !@fresh.include?(name) && !MAKES.include?(name)
      elements
      # `h.keys.first` の `h.keys`
      @work << [n[:recv], scope] if n[:recv].is_a?(Hash) && n[:recv][:t] == "send"
    end
  end
end
