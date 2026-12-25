# 組み込みのメソッドや構文が、値のどのメソッドを中で呼ぶかを、固定した CRuby で実測する（docs/decisions/2026-12-24-implicit-callers.md）。
#
#   $CRUBY harness/implicit_callers_probe.rb --update        # harness/implicit_callers.rb を作り直す（4コアで10分ほど）
#   $CRUBY harness/implicit_callers_probe.rb --check NAME …  # 表の NAME の行が実測と同じか（make check の tables-check が一部の名前で呼ぶ）
#
# 名前を1つ選び、組み込みのクラスでそれを定義し直し（持っていなければ新しく定義し）、値と引数の組み合わせで組み込みの操作を総当たりして、
# 書いた呼び出しのほかに呼ばれたものを記録する。操作は、メソッドの名前か、構文の印（`%interp` など。harness/source_rewrite_implicit.rb の
# TOKENS と同じもの）。CRuby は、組み込みの演算子が定義し直されていないときだけ呼び出しを省くので、定義し直した状態で測る。
# 試した組み合わせで見つかったものだけなので、抜けがないことの証明ではない。

require "set"
"\u00e9".unicode_normalize
$VERBOSE = nil

module Probe
  VALUE_CLASSES = [Integer, Float, Rational, Complex, String, Symbol, NilClass, TrueClass, FalseClass, Array, Hash, Range, Proc, Set, Regexp, MatchData, Time, Enumerator,
                   Struct, Exception, Object].freeze
  Made = Struct.new(:zz_a, :zz_b)
  class Plain; end

  class Cmp
    include Comparable
    attr_reader :zz_n

    def initialize(n) = @zz_n = n
    def <=>(other) = Probe.quietly { other.is_a?(Cmp) ? zz_n <=> other.zz_n : nil }
  end

  class Enu
    include Enumerable

    def initialize(a, b)
      @a = a
      @b = b
    end

    def each
      yield @a
      yield @b
      self
    end
  end

  # 値を作る手続き（操作が値を書き換えるので、使うたびに作り直す）
  MAKERS = [
    -> { 0 }, -> { 2 }, -> { -3 }, -> { 1.5 }, -> { Probe.rare(Rational(1, 2)) }, -> { Probe.rare(Complex(1, 2)) }, -> { +"" }, -> { +"zz" }, -> { +"1" }, -> { +"%s" }, -> { :zz_a }, -> { nil }, -> { true }, -> { false },
    -> { [] }, -> { [2, 1] }, -> { [[1, 2], [3, 4]] }, -> { [+"zz", +"zy"] }, -> { [nil, :zz_a, 1.5, true] }, -> { [[+"zz"], { 1 => nil }, (1..2)] },
    -> { {} }, -> { { 1 => 2, 3 => 4 } }, -> { { +"zz" => [1] } }, -> { { zz_a: { 1 => 2 } } }, -> { { nil => false, 1.5 => :zz_b } },
    -> { (1..3) }, -> { (1...3) }, -> { (1.0..2.0) }, -> { ("a".."c") }, -> { proc { |x| x } }, -> { lambda { |x| x } },
    -> { Probe.rare(Set[1, 2]) }, -> { Probe.rare(Set[[1], +"zz"]) }, -> { /z(z)/ }, -> { "zz".match(/z(z)/) }, -> { Probe.rare(Time.at(0)) }, -> { Made.new(1, +"zz") }, -> { Made.new([1], nil) },
    -> { RuntimeError.new("zz") }, -> { Plain.new }, -> { Cmp.new(1) }, -> { Enu.new(2, 1) }, -> { Enu.new([1, 2], [3, 4]) }, -> { Enu.new(+"zz", +"zy") },
    -> { Probe.rare([2, 1].each) }, -> { Probe.rare((1..3).each_slice(2)) }, -> { Probe.rare((1..3).each_cons(2)) }, -> { Probe.rare(1.step(5, 2)) }, -> { Probe.rare((1.0..2.0).step(0.5)) }, -> { 10**20 }, -> { Integer }, -> { Array }
  ].map { |mk| -> { Probe.quietly(&mk) } }.freeze
  # ブロックの回数や長さにすると終わらない値
  HUGE = MAKERS[-3]
  # 引数を2つ並べるときに使う値
  PAIR = [1, 3, 7, 11, 15, 21, 25, 30].freeze
  # 呼ぶと、この実測が壊れるか終わらないもの
  SKIP = %i[instance_eval instance_exec class_eval class_exec module_eval module_exec define_singleton_method singleton_method extend display send __send__ public_send
            instance_variable_set remove_instance_variable method public_method singleton_class define_method undef_method remove_method alias_method
            remove_class_variable class_variable_set const_set remove_const attr attr_accessor attr_reader attr_writer include prepend refine public private
            module_function protected private_class_method public_class_method private_constant deprecate_constant autoload set_temporary_name
            unicode_normalize! crypt freeze pry].freeze

  # 値にない名前を新しく定義するときの答え
  ANSWERS = {
    to_ary: -> { [] }, to_a: -> { [1, 2] }, to_str: -> { "zz" }, to_s: -> { "zz" }, inspect: -> { "zz" }, to_sym: -> { :zz_a }, to_proc: -> { proc { |*x| x } },
    to_hash: -> { {} }, to_h: -> { {} }, to_int: -> { 1 }, to_i: -> { 1 }, to_f: -> { 1.0 }, to_r: -> { Rational(1) }, to_c: -> { Complex(1) }, size: -> { 1 }, length: -> { 1 },
    message: -> { "zz" }, name: -> { "zz" }, begin: -> { 1 }, end: -> { 2 }, min: -> { 1 }, max: -> { 1 }, to_path: -> { "/zz/none" }, :<=> => -> { 0 }, coerce: -> { [1, 1] },
    deconstruct: -> { [1] }, deconstruct_keys: -> { { zz_a: 1 } }, hash: -> { 1 }, backtrace: -> { nil }
  }.freeze

  class << self
    attr_accessor :found

    # 使うプログラムが少ない値。これが関わるときだけの呼び出し（変換できないときの例外の文面など）は、分けて記録する
    def rare(value)
      (@rare ||= {})[value.class.name.split("::").first] = true
      value
    end

    # 組み込みのメソッドではなく、この実測のコードが呼ぶところ
    def quietly
      op = @op
      @op = nil
      yield
    ensure
      @op = op
    end

    # 操作の間に呼ばれた。記録する間に呼ぶものは数えない
    def note(name, object)
      op = @op or return
      @op = nil
      if @explicit
        # 操作として書いた呼び出し
        @explicit = false
      elsif (k = VALUE_CLASSES.find { |c| c === object })
        @classes << k
      end
      @op = op
    end

    # name を定義し直す
    def redefine(name)
      VALUE_CLASSES.each do |c|
        # Object はほかの値の親なので、Plain などの値だけを見る
        targets = c == Object ? [Plain, Cmp, Enu] : c == Struct ? [Made] : [c]
        targets.each do |k|
          answer = ANSWERS[name]
          if k.method_defined?(name)
            old = k.instance_method(name)
            k.define_method(name) do |*a, **o, &b|
              Probe.note(name, self)
              old.bind_call(self, *a, **o, &b)
            end
          elsif name == :each
            k.define_method(name) { |*, &b| Probe.note(name, self); b&.call(1); self }
          elsif name == :initialize || Object.private_method_defined?(name)
            next
          else
            k.define_method(name) { |*, &b| Probe.note(name, self); answer ? answer.call : nil }
          end
        end
      end
    end

    # 操作を1つ動かす。written は、操作が定義し直した名前そのものを呼ぶか
    def try(op, written = false)
      @classes = []
      @explicit = written
      @op = op
      yield
    rescue SignalException, NoMemoryError
      raise
    rescue Exception # rubocop:disable Lint/RescueException
      nil
    ensure
      @op = nil
      rare = @rare ? @rare.keys : []
      @rare = nil
      @classes.each { |k| h = (@found[k.name] ||= {}); (h[op] ||= []) << rare unless h[op]&.any? { |r| (r - rare).empty? } }
    end
  end
  self.found = {}
end

class Stop < Exception; end

def y1(v) = yield(v)

def blocks
  n = 0
  tick = -> { Probe.quietly { (n += 1) > 12 and raise Stop } }
  [proc { |a, *| tick.call; a }, proc { |a, b| tick.call; nil }, proc { |a, b| tick.call; b || 1 }]
end

module Probe
  def self.methods_of_values(name)
    MAKERS.each do |mk|
      made = []
      (mk.call.public_methods(true) - SKIP).each do |m|
        next if m.start_with?("zz_")

        # 大きな数では終わらないもの
        next if mk.equal?(HUGE) && %i[times upto downto step digits pred ** pow <<].include?(m)

        go = ->(args, blk = nil) { made = args.map(&:call); r = mk.call; try(m.to_s, m == name) { r.public_send(m, *made, &blk) } }
        go.call([])
        blocks.each { go.call([], _1) }
        MAKERS.each { |a| go.call([a]) unless a.equal?(HUGE) }
        [1, 3, 7, 11, 15, 21, 25].each { |i| go.call([MAKERS[i]], blocks[2]) }
        PAIR.each { |i| PAIR.each { |j| go.call([MAKERS[i], MAKERS[j]]) } }
      end
    end
  end

  KERNEL = %i[puts print p pp format sprintf printf Integer Float String Array Hash Rational Complex raise loop catch throw warn rand srand putc].freeze
  FORMATS = %w[%d %f %s %p %x %c %-5s %05d %%].freeze

  def self.functions
    # try の中で配列から取り出すと、その `[]` を操作が呼んだものと数えてしまう
    block = blocks[2]
    MAKERS.each do |mk|
      KERNEL.each do |f|
        next if f == :loop
        try(f.to_s) { Kernel.send(f, mk.call) }
        try(f.to_s) { Kernel.send(f, [mk.call, [mk.call]]) }
        try(f.to_s) { Kernel.send(f, mk.call, mk.call) }
      end
      try("raise") { raise RuntimeError, mk.call }
      try("message") { RuntimeError.new(mk.call).message }
      try("full_message") { RuntimeError.new(mk.call).full_message }
      try("inspect") { RuntimeError.new(mk.call).inspect }
      try("loop") { loop { raise StopIteration, mk.call } }
      FORMATS.each { |x| %i[format printf].each { |f| try(f.to_s) { send(f, x, mk.call) } }; try("%") { x % mk.call }; try("%") { x % [mk.call] } }
      %i[new [] at now escape union sqrt cbrt sin log exp hypot atan2 try_convert define compile].each do |m|
        [Array, Hash, String, Set, Struct, Range, Regexp, Time, Math, Exception, KeyError, Made, Proc, Integer, Enumerator, Random, Comparable, Object].each do |k|
          next unless k.respond_to?(m)
          try(m.to_s) { k.public_send(m, mk.call) }
          try(m.to_s) { k.public_send(m, mk.call, mk.call) }
          try(m.to_s) { k.public_send(m, 2, mk.call) }
          try(m.to_s) { k.public_send(m, mk.call, &block) }
        end
      end
    end
  end

  def self.syntax
    MAKERS.each do |mk|
      try("%interp") { "a#{mk.call}b" }
      try("%interp") { :"zz#{mk.call}" }
      try("%interp") { /zz#{mk.call}/ }
      try("%splat") { [*mk.call] }
      try("%splat") { [0, *mk.call, 1] }
      try("%splat") { y1(*mk.call) { 1 } }
      try("%splat") { case 5 when *mk.call then 1 end }
      try("%dsplat") { { **mk.call } }
      try("%dsplat") { y1(**mk.call) { 1 } }
      try("%masgn") { a, b = mk.call; [a, b] }
      try("%masgn") { a, *b = mk.call; [a, b] }
      try("%masgn") { a, (b, c) = 1, mk.call; [a, b, c] }
      try("%params") { y1(mk.call) { |a, b| [a, b] } }
      try("%params") { y1(mk.call) { |(a, b), c| [a, b, c] } }
      try("%params") { y1(mk.call) { |a, *b| [a, b] } }
      try("%params") { lambda { |(a, b)| [a, b] }.call(mk.call) }
      try("%block_arg") { [1, 2].each(&mk.call) }
      try("%block_arg") { proc(&mk.call) }
      try("%for") { for x in mk.call do break if x == 5 end }
      try("%not") { !mk.call }
      try("%not") { mk.call ? 1 : 2 }
      try("%not") { not mk.call }
      try("%safe") { mk.call&.object_id }
      try("%hash") { { mk.call => 1 } }
      try("%hash") { { mk.call => 1, mk.call => 2 } }
      try("%defined") { defined?(mk.call.zz_none) }
      try("%rescue") { begin; raise "zz"; rescue mk.call; 1; end }
      try("%rescue") { begin; raise "zz"; rescue *mk.call; 1; end }
      try("%rescue") { begin; raise "zz"; rescue => e; e; end }
      try("%yield") { y1(mk.call) { |a| a } }
      try("%in") { case mk.call; in [a, *] then a else 1 end }
      try("%in") { case mk.call; in { zz_a: } then zz_a else 1 end }
      try("%in") { case mk.call; in Integer | nil then 1 else 1 end }
      try("%in") { case mk.call; in [*, 1, *] then 1 else 1 end }
      MAKERS.each do |mw|
        try("%case") { case mk.call when mw.call then 1 else 2 end }
        try("%in") { v = mw.call; case mk.call; in ^v then 1 else 2 end }
        try("%in") { v = mw.call; case { zz_a: mk.call }; in { zz_a: ^v } then 1 else 2 end }
        try("%range") { (mk.call..mw.call) }
        try("!=") { mk.call != mw.call }
        try("%hash") { { mk.call => 1, mw.call => 2 }.compare_by_identity }
      end
    end
  end
end

module Probe
  # 値が持っていないが、組み込みが「持っていれば呼ぶ」名前
  HOOKS = %w[to_ary to_a to_str to_hash to_h to_proc to_sym to_i to_f to_r to_c to_path to_io coerce deconstruct deconstruct_keys each size length begin end exclude_end?
             succ write read name message dig call].freeze
  # 表に入れず、いつも断る名前。ほとんどの操作が呼ぶか、値の作り方・クラスが見える
  ALWAYS = %w[respond_to? exception backtrace to_str to_int class instance_of? initialize initialize_copy initialize_dup initialize_clone].freeze
  FILE = File.join(__dir__, "implicit_callers.rb")

  def self.names
    own = VALUE_CLASSES.flat_map { _1.public_instance_methods(true) }.uniq - SKIP
    ((own.map(&:to_s) + HOOKS).uniq - ALWAYS).reject { _1.start_with?("__", "instance_variable_s") || _1 == "!" }.sort
  end

  # 操作 op の表での書き方。found_with は、見つかったときに関わっていた少ない値のクラスの組の並びで、どの組でも起きる
  def self.tagged(op, found_with)
    found_with = found_with.reject { |r| found_with.any? { |q| q != r && (q - r).empty? } }
    found_with.map { |r| r.empty? ? op : "#{op}@#{r.min}" }.uniq
  end

  # name の行: [[クラスの並び, 操作の並び], ...]
  def self.measure(name)
    r, w = IO.pipe
    pid = fork do
      r.close
      $stdout = File.open(File::NULL, "w")
      $stderr = File.open(File::NULL, "w")
      redefine(name.to_sym)
      methods_of_values(name.to_sym)
      functions
      syntax
      found.each { |k, ops| w.syswrite("#{k}\t#{ops.flat_map { |op, found_with| tagged(op, found_with) }.sort.join(" ")}\n") }
      w.close
      exit!(0)
    end
    w.close
    text = r.read
    Process.wait(pid)
    abort "implicit-callers: #{name} の実測が最後まで動きませんでした" unless $?.success?

    text.lines(chomp: true).map { _1.split("\t") }.group_by(&:last).map { |ops, ks| [ks.map(&:first).sort.join(" "), ops] }.sort
  end

  def self.measure_all(names)
    queue = names.each_slice((names.size / 4.0).ceil).map do |part|
      r, w = IO.pipe
      fork do
        r.close
        w.write(Marshal.dump(part.map { |n| [n, measure(n)] }))
        w.close
        exit!(0)
      end
      w.close
      r.binmode
    end
    queue.map { |r| Thread.new { r.read } }.flat_map { Marshal.load(_1.value) }.tap { Process.waitall }
  end

  # ハッシュの値がぶつかったときだけ呼ばれる名前。起動ごとに種が変わって見つかる組も変わるので、前の表の組を残す
  KEPT = %w[eql?].freeze

  def self.keep(name, rows)
    return [name, rows] unless KEPT.include?(name) && File.exist?(FILE)

    load FILE
    pairs = (rows + (SourceRewrite::IMPLICIT_CALLERS[name] || {}).to_a).flat_map { |ks, ops| ks.split.product(ops.split) }
    [name, pairs.group_by(&:first).map { |k, ps| [k, ps.map(&:last).uniq.sort.join(" ")] }.group_by(&:last).map { |ops, ks| [ks.map(&:first).sort.join(" "), ops] }.sort]
  end

  def self.table_text(rows)
    body = rows.reject { _2.empty? }.sort.map do |name, groups|
      "    #{name.inspect} => {\n#{groups.map { |ks, ops| "      #{ks.inspect} => #{ops.inspect}" }.join(",\n")}\n    }"
    end
    <<~RUBY
      # frozen_string_literal: true

      # 組み込みのメソッドや構文が中で呼ぶメソッド（harness/implicit_callers_probe.rb --update の生成物。手で編集しない）。
      # 名前 => { それを呼ばれる値のクラス => 呼ぶ操作 }。`op@Time` は、Time の値が関わるときだけ呼ぶ。
      module SourceRewrite
        IMPLICIT_CALLERS = {
      #{body.join(",\n")}
        }.freeze
      end
    RUBY
  end
end

if __FILE__ == $PROGRAM_NAME
  case ARGV.shift
  when "--update"
    File.write(Probe::FILE, Probe.table_text(Probe.measure_all(Probe.names.shuffle(random: Random.new(1))).map { Probe.keep(*_1) }))
  when "--check"
    load Probe::FILE
    bad = Probe.measure_all(ARGV).reject { |name, rows| (SourceRewrite::IMPLICIT_CALLERS[name] || {}).to_a.sort == rows }
    abort "implicit-callers: 表が実測と違います（--update で作り直す）: #{bad.map(&:first).join(" ")}" unless bad.empty?
    puts "implicit-callers: #{ARGV.size} 個の名前の行が実測と同じ"
  else abort "usage: implicit_callers_probe.rb --update | --check NAME ..."
  end
end
