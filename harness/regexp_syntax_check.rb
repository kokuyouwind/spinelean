# frozen_string_literal: true

# 正規表現の書き方と ASCII でない文字（docs/decisions/2026-12-25-regexp-unicode.md）の差分テスト。CRuby と意味論（CRuby モード）を比べる。
#
# 1. 文字の種類: `[[:名前:]]`・`\p{名前}`・`\w` などと、それを組み合わせた文字クラスを、ASCII の全部の文字と代表の文字に総当たりで照合する
# 2. ランダムな正規表現: Onigmo の書き方（`\u`・`&&`・`(?>…)`・`\k<1>`・`*+`・空に当たる繰り返しなど）で作り、日本語などを含む文字列に
#    `match`・`gsub`・`sub`・`scan`・`split`・`index`・`rindex`・`partition`・`rpartition`・`inspect` を呼ぶ
# 3. ランダムな入れ子の文字クラス（`[a[^[\D]]]` など）: 固定した文字列の中の、当たる文字を比べる
# 4. 正しくない書き方も混ざるランダムな正規表現（`\g<1>`・`\G`・`\K`・`(?(1)…)`・`i` で2文字になる文字・閉じ忘れなど）: 作れるかと
#    RegexpError の文、作れれば当たった場所と組の場所を比べる（docs/decisions/2027-01-01-regexp-syntax-rest.md）
#
# 2 は、CRuby が RegexpError にする書き方を捨てる。意味論が読まない書き方と決めない照合は数えるだけにする（近い形に読み替えていれば 1・2 が見つける）。
#
#   harness/regexp_syntax_check.rb [--seed N] [--count N]

require "etc"
require "timeout"
require_relative "runners"
Encoding.default_external = Encoding::UTF_8

seed = 1
count = 600
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/regexp_syntax_check.rb [--seed N] [--count N]"
  end
end
abort "この検査は CRuby 4.0.4 で動かす" unless RUBY_VERSION == "4.0.4"

BUILD = File.join(ROOT, "build", "regexp-syntax-check")
FileUtils.mkdir_p(BUILD)

POSIX = %w[alnum alpha ascii blank cntrl digit graph lower print punct space upper word xdigit].freeze
PROPS = POSIX + %w[L Letter Lu Ll Lowercase_Letter Lo M N Nd P S Z Latin Greek Cyrillic Han hiragana Katakana Hangul Arabic Emoji Emoji_Presentation ExtendedPictographic]
CLASSES = POSIX.flat_map { |n| ["[[:#{n}:]]", "[[:^#{n}:]]", "[^[:#{n}:]]", "[[[:^#{n}:]]&&[^k]]"] } +
          PROPS.flat_map { |n| ["\\p{#{n}}", "\\P{#{n}}", "\\p{^#{n}}", "[\\p{#{n}}]", "[^\\P{#{n}}]", "[a\\P{#{n}}]"] } +
          %w[\w \W \d \D \s \S \h \H].flat_map { ["#{_1}", "[#{_1}]", "[^#{_1}]"] } +
          %w[[^k] [^K] [^a-z] [^[A-Z]] [[^k]] [[^k]s] [K&&[^k]] [k&&K] [^k&&K] [a-z&&[^k]] [^a-z&&k] [ぁ-ん] [^あ] [\u{3042}-\u3044\x41]]
# 大文字と小文字で答えが変わらないもの
CASELESS = CLASSES.reject { |c| c.match?(/upper|lower|[\u0080-\u{10FFFF}]|\\u/) || (c.match?(/\\p/i) && POSIX.none? { |n| c.include?("{#{n}}") || c.include?("^#{n}") }) }
# 大文字・小文字の組がない文字は `i` を付けても照合できる
PLAIN = [0x3042, 0x663, 0x3000, 0x85, 0xa0, 0x2028, 0x200b, 0xff10, 0x1f600, 0xe000, 0x378, 0x4e00, 0x30a2, 0xac00, 0x2764, 0x231a, 0x628, 0x20ac, 0xbd].freeze
CASED = [0xe9, 0xc9, 0x212a, 0x17f, 0xdf, 0x3b1, 0x416].freeze
# ASCII の文字と組にならないもの
FOLDS = (CASED - [0x212a, 0x17f, 0xdf]).freeze

class_programs = [["0", [*0..127, *PLAIN, *CASED]], ["1", [*0..127, *PLAIN]], ["1", [*FOLDS]]].flat_map do |opts, chars|
  (chars == FOLDS ? CASELESS : CLASSES).each_slice(80).map do |cs|
    <<~RUBY
      TEXT = #{chars.pack("U*").dump}.chars
      [#{cs.map(&:dump).join(", ")}].each do |src|
        re = Regexp.new(src, #{opts})
        puts src + " " + TEXT.select { |c| re.match?(c) }.map { |c| c.ord.to_s(16) }.join(" ")
      end
    RUBY
  end
end

ATOMS = (<<'TXT'.split.map { _1.tr("~", " ") } + [" ", "\n", "\t"]).freeze
  a b c . \d \w \s \W \D \h \b \B ^ $ \A \z \Z \R \X \x61 \u0062 \u3042 \u{61} \u{61~62} \0 \012 \e \cA \C-A \q \N é あ ß [a-c] [^a] [[:alpha:]] [[:^digit:]]
  [[:punct:]] \p{Alpha} \P{Upper} \p{^punct} \p{L} \p{Han} [a[bc]] [a-z&&[^b]] [\b] [\x61-c] [\u{61~62}] [a-] [-a] [\w-] [\W] [^\w] [あ-ん] [é] [^é] { } ] a{ {a
  (?#x) \1 \k<1> (?=a) (?!a) (?<=a) (?<!b) (?<=あ|b) (?<=a|bc) # - , / [\d-z] [a-\d] []a] [[a][b]] [^a&&b] [a&&b&&c] [\101] \8 (?i) (?i:a) (?-i:B) (?m) (?x) A B 1
TXT
QUANTIFIERS = ["", "", "", "", "*", "+", "?", "*?", "+?", "??", "{2}", "{1,2}", "{,2}", "{2,}", "{2}?", "{1,2}?", "{1}+", "*+", "++", "?+", "**", "+*", "{,}", "{2}{3}"].freeze
# 空に当たる組の繰り返し
EMPTIES = %w[a b (a) (b) (a?) (a*) (b?) (a|b) (a|) (|a) a? b* (?:a|b)? c (?:(a)|b)].freeze
CHARS = ["a", "b", "c", "A", "B", "1", " ", "\n", "\r", "é", "あ", "漢", "-", "_", "z", "ß", "K", "\u0085", "\u2028", "\0", "!", "$", "/"].freeze

rng = Random.new(seed)
pick = ->(xs) { xs[rng.rand(xs.size)] }
syntax = lambda do |depth|
  Array.new(1 + rng.rand(3)) do
    x = rng.rand
    atom = if depth.positive? && x < 0.3 then "(#{pick.(["", "?:", "?>", "?=", "?!", "?<n>", "?<=", "?i:", "?<m>"])}#{syntax.(depth - 1)})"
           elsif depth.positive? && x < 0.38 then "#{syntax.(depth - 1)}|#{syntax.(depth - 1)}"
           else pick.(ATOMS)
           end
    atom + pick.(QUANTIFIERS)
  end.join
end
empties = lambda do |depth|
  Array.new(1 + rng.rand(3)) do
    atom = depth.positive? && rng.rand < 0.6 ? "(#{pick.(["", "?:", "?>"])}#{empties.(depth - 1)})" : pick.(EMPTIES)
    atom + pick.(["", "", "*", "+", "*", "*?", "?", "{2,}", "+?"])
  end.join
end

# 入れ子の文字クラス。CRuby は、二重の否定を集合の計算と違う答えにすることがある
CLASS_ITEMS = %w[a 1 é b-y à-ü \u0080-\u{10ffff} \d \w \s \h \D \W \S \H [:alpha:] [:digit:] [:^alpha:] [:^digit:] \p{Alpha} \P{Digit} \p{^Alpha}].freeze
nested = lambda do |depth|
  item = -> { depth.positive? && rng.rand < 0.5 ? nested.(depth - 1) : pick.(CLASS_ITEMS) }
  "[#{"^" if rng.rand < 0.45}#{Array.new(1 + rng.rand(2)) { item.() }.join}#{"&&#{item.()}" if rng.rand < 0.2}]"
end

NESTED_BODY = <<~'RUBY'
  def show(src, _, text) = p(text.scan(Regexp.new(src)))
RUBY

# 4 の部品。`_` は空白にする
words = ->(text) { text.split.map { _1.tr("_", " ") } }
ANY_ATOMS = words.(<<~'TXT') + ["\n", ""]
  a b c s S k ß ſ K ẞ é É ﬁ i f あ . \w \W \d \s \S \h ^ $ \A \z \Z \b \B \G \K \R \X \n \x73 \x{} \u00df \u{73_73} \1 \2 \k<1> \k<-1> \10 \p{Ll} \P{Lu} \p{Upper}
  \p{^alpha} \p{Greek} \p{foo} [a-c] [^a] [s] [ß] [^ß] [a-zß] [[:upper:]] [[:^lower:]] [[:word:]k] [\w] [ſ] [a&&b] [a-c&&[^b]] [^[^a]] [[a-b]s] [a-] [-a] []a] \g<1> \cA
  \M-a \101 \e \/ /
TXT
ANY_CLASS = words.(<<~'TXT') + ["\n"]
  a b s z - - \- [ ] [a] [^b] && \d \w \W [:alpha:] [:^digit:] [:foo:] [: ^ \] \b \n \x41 ß ſ K \p{Lu} \p{^Lu} \p{Han} c-e \\ . ( \u{61} k \s é
TXT
ANY_QUANTIFIERS = words.("* + ? *? +? ?? *+ ++ ?+ {2} {1} {0} {,2} {2,} {1,2} {2,3} {0,1} {1,2}? {2}? {2}+ {0,2}? {3,1} {a} {,}")
ANY_GROUPS = ["(%s)", "(%s)", "(?:%s)", "(?:%s)", "(?=%s)", "(?!%s)", "(?<=%s)", "(?<!%s)", "(?>%s)", "(?i:%s)", "(?-i:%s)", "(?<n>%s)", "(?<m>%s)\\k<m>", "(?i)%s", "(?m:%s)",
              "(?x: %s )", "(?(1)%s)", "(a)?(?(1)%s|b)", "(?u:%s)", "(?#x)", "(?<n>%s)\\g<n>", "(%s)\\g<-1>"].freeze
ANY_CHARS = ["a", "b", "s", "S", "k", "K", "ß", "ẞ", "ſ", "K", "é", "É", "ﬁ", "f", "i", "\n", "A", "c", " ", "1", "あ", "🇯", "🇵", "\r"].freeze
any_alt = lambda do |depth|
  atom = lambda do
    x = rng.rand(100)
    if depth.positive? && x < 38 then pick.(ANY_GROUPS).sub("%s") { any_alt.(depth - 1) }
    elsif x < 46 then "[#{pick.(["", "^", ""])}#{Array.new(1 + rng.rand(4)) { pick.(ANY_CLASS) }.join}#{"]" if rng.rand(6).positive?}"
    else pick.(ANY_ATOMS)
    end
  end
  quantifier = -> { rng.rand(100) < 30 ? pick.(ANY_QUANTIFIERS) + (rng.rand(5).zero? ? pick.(ANY_QUANTIFIERS) : "") : "" }
  Array.new(rng.rand(4).zero? ? 2 : 1) { Array.new(1 + rng.rand(4)) { atom.() + quantifier.() }.join }.join("|")
end
# 途中で切るか、1文字を記号に置き換える
broken = lambda do |src|
  at = rng.rand(src.size + 1)
  next src[0...at] if rng.rand(2).zero?

  src.dup.tap { |s| s[at, 1] = pick.(%w[( ) [ ] < > \\ ? { } | * - 1 , ' #]) }
end
any_cases = Array.new(count * 5) do
  src = any_alt.(2 + rng.rand(2))
  src = broken.(src) if rng.rand(3).zero?
  [src, rng.rand(8), Array.new(rng.rand(7)) { pick.(ANY_CHARS) }.join]
end

ANY_BODY = <<~'RUBY'
  def show(src, opts, text)
    m = Regexp.new(src, opts).match(text)
    p m && (0...m.size).map { |i| m.offset(i) }
  rescue RegexpError => e
    puts e.message
  end
RUBY

BODY = <<~'RUBY'
  def show(src, opts, text)
    re = Regexp.new(src, opts)
    m = re.match(text)
    p re, re.names
    p m, m && [m.pre_match, m.post_match, m.offset(0), m.byteoffset(0), m.names]
    p text.gsub(re) { |x| "<" + x + ">" }, text.sub(re, "[\\0]"), text.scan(re), text.split(re), text.split(re, 2)
    p text.index(re), text.rindex(re), text.partition(re), text.rpartition(re), text.start_with?(re)
  end
RUBY

quiet = $VERBOSE
$VERBOSE = nil
cases = []
rejected = 0
while cases.size < count
  empty = rng.rand < 0.25
  src = empty ? empties.(1) : syntax.(2)
  opts = empty ? 0 : pick.([0, 0, 0, 1, 2, 4])
  text = Array.new(rng.rand(8)) { empty ? pick.(%w[a b c a b あ]) : pick.(CHARS) }.join
  begin
    # 後戻りが爆発するものは、CRuby でも終わらない
    Timeout.timeout(1) { text.scan(Regexp.new(src, opts)) }
    cases << [src, opts, text]
  rescue RegexpError, Timeout::Error, ArgumentError
    # CRuby の scan が、当たりの始まりと終わりを取り違えて「negative string size」の ArgumentError になる正規表現がある
    rejected += 1
  end
end
nested_cases = Array.new(count * 5) { nested.(1 + rng.rand(2)) }.uniq.filter_map do |src|
  Regexp.new(src)
  [src, 0, "aé1 Zü_あ\n"]
rescue RegexpError
  nil
end
# CRuby でも終わらないものと、`\M-a` のように CRuby が照合のときに ArgumentError にするものを捨てる
Regexp.timeout = 1.0
any_cases.select! do |src, opts, text|
  Regexp.new(src, opts).match(text) || true
rescue Regexp::TimeoutError, ArgumentError
  false
rescue RegexpError
  true
end
$VERBOSE = quiet

run_pair = lambda do |program, name|
  path = File.join(BUILD, "#{name}.rb")
  File.write(path, program)
  want = run_cruby(path, timeout: 60)
  got = run_lean(JSON.generate(SpinelAst.program(program, path), max_nesting: 0), "cruby", timeout: 60)
  cut = got.exc == "LeanOutOfModel"
  bad = cut ? !want.stdout.start_with?(got.stdout) : want.to_h != got.to_h
  if bad
    at = want.stdout.lines.zip(got.stdout.lines).index { |a, b| a != b }.to_i
    return_line = ->(r) { "exit=#{r.status} exc=#{r.exc.inspect} #{at + 1} 行目 #{r.stdout.lines[at].inspect}" }
    next [:bad, "#{path}\nCRuby: #{return_line.(want)}\n意味論: #{return_line.(got)}"]
  end
  [cut ? :cut : :same, got.exc]
end

# 対象外で止まったら、止まったものを1つずつに分けてもう一度動かす
run_cases = lambda do |cs, name, body = BODY|
  program = body + cs.map { |src, opts, text| "show(#{src.dump}, #{opts}, #{text.dump})\n" }.join
  kind, why = run_pair.(program, name)
  next [[kind, cs.size, why]] if kind != :cut || cs.size == 1

  half = cs.size / 2
  run_cases.(cs[0...half], "#{name}a", body) + run_cases.(cs[half..], "#{name}b", body)
end

jobs = class_programs.each_with_index.map { |prog, i| -> { run_pair.(prog, "class#{i}").then { |k, why| [[k == :cut ? :bad : k, 0, why]] } } } +
       cases.each_slice(12).each_with_index.map { |cs, i| -> { run_cases.(cs, "#{seed}_#{i}") } } +
       nested_cases.each_slice(100).each_with_index.map { |cs, i| -> { run_cases.(cs, "nested#{seed}_#{i}", NESTED_BODY).map { |k, m, why| [k == :bad ? k : :"nested_#{k}", m, why] } } } +
       any_cases.each_slice(25).each_with_index.map { |cs, i| -> { run_cases.(cs, "any#{seed}_#{i}", ANY_BODY).map { |k, m, why| [k == :bad ? k : :"any_#{k}", m, why] } } }
workers = [Etc.nprocessors, 4].min
pipes = Array.new(workers) do |w|
  reader, writer = IO.pipe
  pid = fork do
    reader.close
    writer.write(Marshal.dump(jobs.each_with_index.flat_map { |job, i| i % workers == w ? job.call : [] }))
    writer.close
    exit!(0)
  end
  writer.close
  [pid, reader]
end
results = pipes.flat_map { |pid, reader| Marshal.load(reader.read).tap { Process.wait(pid) } }
if (bad = results.find { _1[0] == :bad })
  abort "regexp-syntax-check: 違う結果になった（--seed #{seed}）\n#{bad[2]}"
end
n = results.group_by(&:first).transform_values { |rs| rs.sum { _1[1] } }
abort "regexp-syntax-check: 最後まで比べられたものが少ない（#{n}）" if n.fetch(:same, 0) * 3 < count
puts "regexp-syntax-check: ok（文字クラス #{CLASSES.size * 2 + CASELESS.size} 個と文字の総当たり、ランダムな正規表現 #{count} 個のうち一致 #{n[:same]}・意味論の対象外 #{n.fetch(:cut, 0)}、入れ子の文字クラス #{nested_cases.size} 個のうち一致 #{n.fetch(:nested_same, 0)}・意味論の対象外 #{n.fetch(:nested_cut, 0)}、正しくない書き方も混ざる正規表現 #{any_cases.size} 個のうち一致 #{n.fetch(:any_same, 0)}・意味論の対象外 #{n.fetch(:any_cut, 0)}、CRuby が断って捨てたもの #{rejected}）"
