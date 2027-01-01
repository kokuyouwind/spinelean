# frozen_string_literal: true

# Prism の AST を、Lean の意味論（lean/SpinelSem/Syntax.lean）の JSON に変換する。
# サブセットの外の構文は Unsupported を投げる（推測で近いものに置き換えない）。
#
#   ruby harness/ast.rb tests/programs/fact.rb   # JSON を stdout に出す

require "prism"
require "json"
require_relative "iseq_cache"
require_relative "core_methods"
require_relative "string_encoding"
require_relative "exception_identity"
require_relative "exception_names"
require_relative "nested_eq"
require_relative "fresh_strings"
require_relative "ast_pattern"
require_relative "ast_class_body"
require_relative "ast_instance_exec"
require_relative "ast_block_pass"
require_relative "ast_address"
require_relative "ast_private"
require_relative "ast_block_twin"
require_relative "ast_growth"
require_relative "ast_implicit"
require_relative "ast_regexp"
require_relative "repeated_procs"
require_relative "required_files"
require_relative "source_rewrite"

module SpinelAst
  class Unsupported < StandardError; end

  BINOPS = %w[+ - * / % < <= > >= == !=].freeze
  # レシーバつきで読む組み込みメソッド（docs/decisions/2026-11-30-string.md。配列のものを足した）
  # docs/decisions/2026-11-30-float.md で Float のもの（to_f floor ceil round）を足した
  # docs/decisions/2026-11-30-proc.md で Proc の call を足した
  # docs/decisions/2026-12-01-range-until.md で Range のもの（include? member? cover? === first last）を足した
  # docs/decisions/2026-12-01-block-return.md で truncate（Integer と Float）を足した
  # Hash のメソッド（empty? key? has_key? fetch delete keys values）を足した（docs/decisions/2026-12-01-hash.md）
  # sum を足した（docs/decisions/2026-12-01-map-select-sum.md）
  # count min max sort を足した（docs/decisions/2026-12-01-count-sort-inject.md）
  # inspect を足した（docs/decisions/2026-12-01-show-collections.md）
  # to_sym を足した（docs/decisions/2026-12-02-symbol-const-masgn.md）
  # shift を足した（docs/decisions/2026-12-03-shift-uniq-block.md）
  # unshift prepend insert を足した（docs/decisions/2026-12-04-unshift-insert-float-keys.md）
  # rotate rotate! を足した（docs/decisions/2026-12-04-slice-raise-rotate.md）
  # begin end exclude_end? を足した（Range と ArithmeticSequence。docs/decisions/2026-12-04-arith-seq.md）
  # 単項の +@（`+x`）と ~（`~n`）を足した（docs/decisions/2026-12-07-unary-plus.md）
  # succ を足した（String#succ・Integer#succ。String の next は ENUMERATOR_SENDS で読む。docs/decisions/2026-12-06-string-range.md）
  # 書き換えできる String の concat dup replace clear を足した（docs/decisions/2026-12-07-mutable-string.md）
  # 書き換えできる String の upcase! downcase! を足した（docs/decisions/2026-12-07-fresh-strings.md）
  # Integer の positive? negative? nonzero? integer? finite? infinite? pred div modulo remainder ceildiv を足した（docs/decisions/2026-12-11-int-queries.md）
  # Integer のビット演算 & | ^ >> bit_length allbits? anybits? nobits? を足した（<< と [] はもとからある。docs/decisions/2026-12-11-int-bits.md）
  # Float の magnitude nan? abs2 to_int next_float prev_float fdiv quo を足した（abs zero? positive? などは Integer と共通。docs/decisions/2026-12-11-float-queries.md）
  # String と Symbol の strip から rindex までと Symbol の name id2name を足した（between? clamp は COMPARABLE_METHODS。docs/decisions/2026-12-11-string-queries.md）
  # Hash の store から compare_by_identity? までを足した（docs/decisions/2026-12-12-hash-methods.md）
  # Hash の default= default_proc= を足した（docs/decisions/2026-12-17-rationalize-eps.md）
  # Array の at から one? までを足した（docs/decisions/2026-12-12-array-methods.md）
  # Array・Hash の dig を足した（docs/decisions/2026-12-12-dig.md）
  # String の count から slice! までを足した（docs/decisions/2026-12-12-string-edits.md）
  # Range の overlap? を足した（docs/decisions/2026-12-12-range-methods.md）
  # Integer の ** pow numerator から phase までを足した（next は ENUMERATOR_SENDS にある。docs/decisions/2026-12-13-int-more.md）
  # Integer の digits から gcdlcm までを足した（docs/decisions/2026-12-13-int-arrays.md）
  # Integer・Float の rect rectangular polar を足した（Float の divmod coerce は上と同じ名前。docs/decisions/2026-12-13-float-arrays.md）
  # String の dump から append_as_bytes までを足した（docs/decisions/2026-12-13-string-misc.md）
  # 正規表現の match と、Regexp・MatchData のメソッドの source から regexp までを足した（docs/decisions/2026-12-13-regexp.md）
  # Proc の arity から yield までを足した（<< >> [] === は上と同じ名前。docs/decisions/2026-12-13-proc-compose-curry.md）
  SENDS = %w[length [] to_s to_i size []= push pop shift unshift prepend insert rotate rotate! to_f floor ceil round call include? member? cover? === first last truncate
             empty? key? has_key? fetch delete keys values sum count min max sort inspect
             << join reverse even? odd? zero? abs chr ord upcase downcase split chars to_sym message <=>
             begin end exclude_end? succ +@ ~ concat dup replace clear upcase! downcase!
             positive? negative? nonzero? integer? finite? infinite? pred div modulo remainder ceildiv
             & | ^ >> bit_length allbits? anybits? nobits?
             magnitude nan? abs2 to_int next_float prev_float fdiv quo
             strip lstrip rstrip chomp chop capitalize swapcase squeeze to_str intern bytesize ascii_only? getbyte slice
             ljust rjust center eql? casecmp casecmp? start_with? end_with? delete_prefix delete_suffix index rindex
             name id2name between? clamp
             store assoc rassoc values_at fetch_values except invert compact compact! rehash flatten merge merge! update
             transform_keys has_value? value? key to_hash deconstruct_keys default default_proc compare_by_identity?
             default= default_proc=
             at drop delete_at append difference union intersection intersect? fill reverse! sort! uniq! flatten! slice!
             to_ary deconstruct product transpose one? dig
             count delete tr tr_s sub gsub match? byteindex byterindex byteslice hex oct sum bytes codepoints lines partition rpartition scan
             strip! lstrip! rstrip! chomp! chop! capitalize! swapcase! squeeze! delete_prefix! delete_suffix! delete! tr! tr_s! sub! gsub!
             reverse! succ! next! slice!
             overlap?
             detailed_message exception cause backtrace backtrace_locations
             ** pow numerator denominator real? real imag imaginary conj conjugate angle arg phase
             digits divmod coerce gcd lcm gcdlcm
             rect rectangular polar
             dump dedup encode encode! scrub scrub! valid_encoding? grapheme_clusters append_as_bytes unpack unpack1 encoding b force_encoding
             setbyte unicode_normalize unicode_normalize! unicode_normalized?
             ascii_compatible? dummy?
             match source options casefold? fixed_encoding? names named_captures pre_match post_match captures timeout
             offset byteoffset bytebegin byteend match_length string regexp
             arity lambda? parameters curry to_proc yield].freeze
  # `to_a` をつけた形だけを読む Enumerator のメソッド
  SLICE_WHEN = %w[chunk_while slice_when chunk].freeze
  # docs/decisions/2026-12-15-range-cycle-slice.md: `to_a` をつけた形だけを読む、パターンかブロックの一方をとる Enumerator のメソッド
  SLICE_PAT = %w[slice_before slice_after].freeze
  # docs/decisions/2026-12-15-enumerator-lazy.md: `x.lazy` から始まる段の並び。ブロックをとる段（名前は意味論の段の名前に
  # そろえる）、引数を1つとる段、引数もブロックもない段
  LAZY_BLOCK_OPS = { "map" => "map", "collect" => "map", "select" => "select", "filter" => "select", "find_all" => "select",
                     "reject" => "reject", "filter_map" => "filter_map", "take_while" => "take_while",
                     "drop_while" => "drop_while", "flat_map" => "flat_map", "collect_concat" => "flat_map" }.freeze
  LAZY_ARG_OPS = %w[take drop].freeze
  LAZY_PLAIN_OPS = %w[compact].freeze
  # docs/decisions/2026-12-15-enumerator-lazy-two.md: ブロックを省ける段（引数の数の上限。`each_with_index` は `with_index` と同じ）。
  # 段は `[前の段, :名前, [引数, Proc か nil]]`（`uniq` は `[前の段, :uniq, Proc か nil]`）
  LAZY_OPT_BLOCK_OPS = { "with_index" => 1, "each_with_index" => 0, "uniq" => 0, "grep" => 1, "grep_v" => 1 }.freeze
  # 段の並びをその場で回すメソッド（Enumerator::Lazy が Lazy を返すように定義し直していない Enumerable のメソッドと、
  # `to_a`・`force`）。LAZY_FORCE_BLOCK はブロックがないと Enumerator を返すので、ブロックが要る
  LAZY_FORCE = %w[to_a force first include? member? count sum min max sort sort_by inject reduce find detect find_index
                  any? all? none? tally group_by partition min_by max_by eager].freeze
  LAZY_FORCE_BLOCK = %w[sort_by find detect group_by partition min_by max_by].freeze
  # docs/decisions/2026-12-03-enumerator-chunk.md: ブロックなしで呼ぶと Enumerator を返す組み込みのメソッドのうち、
  # ほかの一覧にないもの。`with_index` は Enumerator のメソッド
  # ブロックなしの step（Integer・Float・Range。ArithmeticSequence を返す）
  # each_line は docs/decisions/2026-12-16-struct-regexp-string-rest.md
  # each_byte・each_codepoint は docs/decisions/2026-12-21-stringio-unget-enumerator.md（StringIO のブロックなし）
  ENUMERATOR_SENDS0 = %w[each times upto downto each_char with_index step with_object each_line each_byte each_codepoint].freeze
  # docs/decisions/2026-12-03-enumerator-next.md: 外部イテレータの next・peek・rewind（Integer#next などは意味論の対象外）
  # StopIteration#result（rescue で受け取った例外のオブジェクトのメソッド）
  # next_values・peek_values は docs/decisions/2026-12-15-enumerator-lazy-two.md
  # feed は docs/decisions/2026-12-22-sort-enumerator-rest.md
  ENUMERATOR_SENDS = (ENUMERATOR_SENDS0 + %w[next peek rewind result next_values peek_values feed]).freeze
  # docs/decisions/2026-12-02-module-comparable.md: Comparable が定義する比較の演算子と、レシーバつきで呼ぶメソッド
  CMP_OPS = %w[< <= > >= == !=].freeze
  # Set を使うプログラムで op_call に読む演算子（Set が `+`・`-` と比較を持つ）
  SET_OPS = %w[+ - < <= > >= == !=].freeze
  COMPARABLE_METHODS = %w[between? clamp].freeze
  # docs/decisions/2026-12-02-enumerable.md: Enumerable を include したクラスに意味論が写すメソッド（enumerableMethods）。
  # min_by 以降は（docs/decisions/2026-12-02-enum-more.md。enumMoreMethods）
  ENUMERABLE_METHODS = %w[to_a entries map collect select filter find_all reject filter_map partition take_while drop_while find detect
                          find_index include? member? count sum min max sort inject reduce each_with_index each_with_object
                          first take any? all? none?
                          min_by max_by sort_by group_by tally uniq to_h each_slice each_cons flat_map collect_concat
                          reverse_each zip minmax minmax_by].freeze
  # docs/decisions/2026-12-02-builtin-enum.md: Array・Range・Hash の値に、ブロックあり・なしで呼べる Enumerable のメソッド。
  # 組み込みのメソッドが扱わない名前は、意味論が Enumerable の本体（enumFallback）を呼ぶ。クラスによって扱わない名前は意味論の対象外
  # docs/decisions/2026-12-03-array-index-delete-uniq.md: Array#index（`find_index` と同じ）とブロックつきの Array#delete
  # docs/decisions/2026-12-12-array-block-methods.md: Array が自分で定義するブロックをとるメソッド（意味論の aryBlockMethods）
  ARRAY_BLOCK_METHODS = %w[map! collect! select! filter! keep_if reject! delete_if each_index sort_by! rindex uniq!
                           bsearch bsearch_index combination permutation].freeze
  # docs/decisions/2026-12-12-range-methods.md: Integer の Range が自分で定義する（か Enumerable から使う）ブロックをとれるメソッド
  # （意味論の rangeMoreMethods。bsearch は ARRAY_BLOCK_METHODS にある。each_entry は docs/decisions/2026-12-13-range-minmax-n.md）
  # cycle は docs/decisions/2026-12-15-range-cycle-slice.md
  RANGE_ENUM_METHODS = %w[one? grep grep_v each_entry cycle].freeze
  # docs/decisions/2026-12-13-hash-enum-methods.md: Hash が自分で定義するブロックをとるメソッド（意味論の hashMoreMethods）。
  # drop・one?・grep・grep_v・each_entry は RANGE_ENUM_METHODS と SENDS にある
  HASH_BLOCK_METHODS = %w[each_key each_value transform_values transform_keys transform_values! transform_keys!].freeze
  # docs/decisions/2026-12-13-array-rest.md: Array のブロックをとるメソッドの続き（意味論の aryRestMethods と、blockSendO の sort!。
  # one? grep grep_v each_entry は RANGE_ENUM_METHODS にある）
  ARRAY_REST_METHODS = %w[rfind fill sort!].freeze
  # docs/decisions/2026-12-15-array-cycle-combination.md: Array の repeated_combination・repeated_permutation（意味論の aryMoreMethods。
  # cycle は RANGE_ENUM_METHODS、to_h は ENUMERABLE_METHODS にある）
  ARRAY_MORE_METHODS = %w[repeated_combination repeated_permutation].freeze
  # docs/decisions/2026-12-14-set.md: Set が自分で持つメソッドのうち、ほかの一覧にないもの（意味論の setMethods・toSetMethods）
  SET_SENDS = %w[add add? delete? subset? superset? proper_subset? proper_superset? disjoint? subtract classify reset to_set
                 divide compare_by_identity].freeze
  # docs/decisions/2026-12-15-rational-complex.md: Rational・Complex を作る Integer・Rational のメソッドのうち、ほかの一覧にないもの
  # （意味論の intRatMethods・ratMethods）
  # rationalize は引数が 0 個か 1 個のときに読む。RECEIVER_SENDS に入れない（Float#rationalize(String) が引数の abs を問い合わせるので、
  # 入れると tables-check が abs をトップレベルに定義させなくなる。意味論は eps が Integer・Float・Rational でなければ対象外にするので、
  # 意味論で決まる実行では abs は問い合わせられない。docs/decisions/2026-12-16-complex-polar-float-rat.md、2026-12-17-rationalize-eps.md）
  RAT_SENDS = %w[to_r to_c i].freeze
  # ユーザーのクラスのオブジェクトに呼べる Object のメソッド（意味論の objIntrospectO。docs/decisions/2026-12-16-object-introspect.md）
  INTROSPECT_SENDS = %w[respond_to? __send__ send].freeze
  # Rational・Complex を使うプログラムで op_call に読む演算子（左辺が Rational・Complex なら自分のメソッドを、右辺がそうなら
  # 右辺の `%rop+` などを呼ぶ）
  NUM_OPS = %w[+ - * / % < <= > >= == !=].freeze
  # docs/decisions/2026-12-14-set-rest.md: Set#merge は引数を4つまで持つ（意味論の setMethods。可変長引数はない）
  SET_MERGE_MAX_ARGS = 4
  # docs/decisions/2026-12-16-time-utc.md: Time（UTC）が持つメソッド（意味論の timeMethods）。`Time.at(n)`・`Time.utc(...)` は
  # `nil.%time_at(...)`・`nil.%time_utc(...)` に読む。utc・gmtime は受け手を書き換える（受け手が `Time.at(...)` などなら `%getutc`）
  TIME_SENDS = %w[year mon month day mday hour min sec wday yday sunday? monday? tuesday? wednesday? thursday? friday? saturday?
                  usec nsec subsec tv_sec tv_usec tv_nsec zone utc gmtime getutc getgm gmt? utc? utc_offset gmt_offset gmtoff
                  dst? isdst ctime asctime iso8601 xmlschema].freeze
  # docs/decisions/2026-12-17-stringio.md: StringIO が持つメソッドのうち、ほかの一覧にないもの（意味論の sioMethods）
  STRINGIO_SENDS = %w[read gets readline readlines getc readchar readbyte eof eof? write print puts putc pos tell seek lineno
                      close closed? sync fsync isatty tty? flush string= pos= lineno= ungetc ungetbyte binmode
                      close_read close_write closed_read? closed_write? fileno pid external_encoding internal_encoding].freeze
  # docs/decisions/2026-12-17-mutex-queue.md: Mutex・Queue が持つメソッドのうち、ほかの一覧にないもの（意味論の mutexMethods・queueMethods）
  MUTEX_QUEUE_SENDS = %w[lock unlock try_lock locked? owned? synchronize enq deq num_waiting].freeze
  # `require` を読むライブラリ（トップレベルの最初の文の並びだけ。docs/decisions/2026-12-17-stringio.md）。
  # Set は CRuby 4.0 では組み込みで、`require "set"` は何もしない
  REQUIRE_LIBS = %w[stringio set].freeze
  BUILTIN_ENUM_SENDS = (ENUMERABLE_METHODS + %w[index delete] + ARRAY_BLOCK_METHODS + RANGE_ENUM_METHODS + HASH_BLOCK_METHODS +
                        ARRAY_REST_METHODS + ARRAY_MORE_METHODS + SET_SENDS + RAT_SENDS + TIME_SENDS + STRINGIO_SENDS +
                        MUTEX_QUEUE_SENDS).freeze
  # ブロックつきで読む組み込みメソッド（docs/decisions/2026-11-30-heap-array-block.md ほか）
  # docs/decisions/2026-12-12-string-blocks.md: String の each_byte から gsub まで（意味論の strValBlockO・strBlockO）
  # each_grapheme_cluster・grapheme_clusters は docs/decisions/2026-12-13-string-misc.md
  # unpack は docs/decisions/2026-12-15-string-unpack.md
  STRING_BLOCK_SENDS = %w[each_byte each_codepoint each_line bytes chars codepoints lines split scan sub gsub
                          each_grapheme_cluster grapheme_clusters unpack].freeze
  # docs/decisions/2026-12-22-string-block-more.md: ブロックの値を使うもの（String の sub!・gsub!、Hash・Array の fetch_values）
  # docs/decisions/2026-12-29-array-hash-rest.md: Array・Hash の fetch、Array の product
  BLOCK_VALUE_SENDS = %w[sub! gsub! fetch_values fetch product].freeze
  # Proc の call と別名。渡したブロックは使われない（docs/decisions/2026-12-14-proc-block-hash-to-proc.md）
  PROC_CALL_SENDS = %w[call [] === yield].freeze
  BLOCK_SENDS = (%w[each map times each_pair select filter reject sum count inject reduce each_with_index
                    upto downto each_char each_slice each_with_object step with_index with_object] + STRING_BLOCK_SENDS +
                 PROC_CALL_SENDS + %w[match] + BLOCK_VALUE_SENDS).freeze
  # 引数をとるブロックつきの組み込みメソッド（`sum(init) { ... }`・`inject(init) { ... }`・
  # `upto(m)`・`downto(m)`・`each_slice(k)`）
  # `each_with_object(memo)`・`step(s)`・`step(m, s)` は（docs/decisions/2026-12-02-enum-more.md）
  # `cycle(n)` は docs/decisions/2026-12-15-range-cycle-slice.md。`each(sep)`・`each_with_index(sep)` は StringIO
  # （docs/decisions/2026-12-22-stringio-close-sides.md）
  BLOCK_SENDS_WITH_ARGS = (%w[sum inject reduce upto downto each_slice each_with_object step with_index with_object
                             each_line lines split scan sub gsub unpack cycle match each each_with_index] + PROC_CALL_SENDS +
                             BLOCK_VALUE_SENDS).freeze
  # ブロックの値を使わない組み込みメソッド。（docs/decisions/2026-12-06-enumerator-block-value.md）で
  # each と each_with_index を外した: `[1, 2].map.each { ... }`・`map.with_index(1).each { ... }`・`map.each_with_index { ... }` は
  # Enumerator が覚えた map にブロックの値を返すので、ブロックの最後の文を値を使う位置として読む
  BLOCK_VALUE_UNUSED = (%w[times each_pair upto downto each_char each_slice each_with_object step] +
                        STRING_BLOCK_SENDS - %w[sub gsub]).freeze
  # ブロックなしでは読まない Kernel のメソッド。proc / lambda は（docs/decisions/2026-11-30-proc.md）で、
  # ブロックつきのときだけ読む。block_given? は入れた（引数なし・レシーバなし・ブロックなしだけ）
  NO_BLOCK_KERNEL = %w[proc lambda iterator?].freeze
  # ブロックを Proc にする Kernel のメソッド。`lambda` は引数の数を厳しく見る
  PROC_KERNEL = %w[proc lambda].freeze
  ATTRS = %i[attr_reader attr_writer attr_accessor].freeze
  # `Array.new(n, v)` の v に書けるノード（リテラル・定数・ローカル変数。評価しても何も起きないもの）
  # docs/decisions/2026-12-15-math-module.md: Math の定数（Float のリテラルに読む）
  MATH_CONSTS = { "PI" => "3.141592653589793", "E" => "2.718281828459045" }.freeze
  # `Float::EPSILON` などの CRuby 4.0.4 の値（Float のリテラル）。INFINITY（`1e400` は倍精度で +Infinity）・NAN（`0.0 / 0.0`）は
  # 式で、Integer の定数（DIG・MANT_DIG など）は整数のリテラルにする
  FLOAT_CONSTS = { "EPSILON" => "2.220446049250313e-16", "MAX" => "1.7976931348623157e+308",
                   "MIN" => "2.2250738585072014e-308", "INFINITY" => "1e400" }.freeze
  FLOAT_INT_CONSTS = { "DIG" => 15, "MANT_DIG" => 53, "MAX_EXP" => 1024, "MIN_EXP" => -1021, "MAX_10_EXP" => 308,
                       "MIN_10_EXP" => -307, "RADIX" => 2 }.freeze
  ARRAY_NEW_FILL = [Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::SymbolNode, Prism::NilNode,
                    Prism::TrueNode, Prism::FalseNode, Prism::ConstantReadNode, Prism::ConstantPathNode,
                    Prism::LocalVariableReadNode].freeze
  # docs/decisions/2026-12-02-raise-rescue-defaults.md: `raise C` と `rescue C` に書ける組み込みの例外クラス
  # （意味論の excParent と同じ並び）と、`is_a?` に書ける組み込みのクラスとモジュール（意味論の builtinClassNames）
  # 意味論が値を返す Math の関数と引数の数（docs/decisions/2026-12-15-math-functions.md・2026-12-15-math-module.md）
  MATH_FUNCTIONS = { "sqrt" => [1], "exp" => [1], "log" => [1, 2], "log2" => [1], "sin" => [1], "cos" => [1],
                     "tan" => [1], "atan" => [1], "asin" => [1], "acos" => [1],
                     "sinh" => [1], "cosh" => [1], "tanh" => [1], "asinh" => [1], "acosh" => [1], "atanh" => [1],
                     "cbrt" => [1], "log10" => [1], "log1p" => [1], "expm1" => [1], "erf" => [1], "erfc" => [1],
                     "gamma" => [1], "lgamma" => [1],
                     "ldexp" => [2], "frexp" => [1], "hypot" => [2], "atan2" => [2] }.freeze

  EXC_CLASSES = %w[Exception StandardError RuntimeError FrozenError ArgumentError TypeError ZeroDivisionError NameError
                   NoMethodError IndexError KeyError StopIteration RangeError FloatDomainError LocalJumpError Math::DomainError
                   IOError EOFError ThreadError ClosedQueueError UncaughtThrowError NoMatchingPatternError
                   NoMatchingPatternKeyError EncodingError Encoding::CompatibilityError
                   Encoding::UndefinedConversionError Encoding::InvalidByteSequenceError Encoding::ConverterNotFoundError
                   NoMemoryError].freeze
  IS_A_CLASSES = %w[Integer Float String Symbol Array Hash Range Proc NilClass TrueClass FalseClass
                    Numeric Comparable Enumerable Object Kernel BasicObject Struct Data Enumerator Set Rational Complex
                    StringIO Method].freeze
  # `Enumerator::Chain` のように書くクラス
  ENUMERATOR_CLASSES = %w[Chain Product Yielder ArithmeticSequence Lazy].freeze
  # 書き換えが置く、Enumerator の仲間を作る呼び出し
  ENUM_MAKERS = { "new_chain" => "Enumerator::Chain", "new_product" => "Enumerator::Product", "yielder" => "Enumerator::Yielder", "to_enum" => "%to_enum", "to_enum_sized" => "%to_enum_sized",
                  "to_enum_core" => "%to_enum_core", "enum_shown" => "%shown",
                  "root_inspect" => "%root_inspect", "root_to_s" => "%root_to_s" }.freeze
  # 意味論の is_a? が受け取らず、クラスの値の === だけが答える組み込みのクラス（docs/decisions/2026-12-27-reflection-calls.md）
  VALUE_KINDS = %w[Regexp MatchData Encoding Class].freeze
  # docs/decisions/2026-12-22-freeze.md: 組み込みの本体が Ruby の式で、ブロックを呼んだ後で書き換えるメソッド。CRuby はブロックを呼ぶ前に
  # 凍結を調べるので、freeze のあるプログラムでは受け手を `nil.%conv("%thawed", recv)` に包む（印は freeze_mark）
  FREEZE_GUARD = %w[map! collect! select! filter! keep_if reject! delete_if sort_by! uniq! sort! transform_values!
                    transform_keys! merge! update].freeze
  # そのうち、ブロックがなければ Enumerator を返すもの（凍結を調べるのは Enumerator を回すときなので読まない）
  FREEZE_GUARD_ENUM = %w[map! collect! select! filter! keep_if reject! delete_if sort_by! transform_values!].freeze
  # 例外の変数をこのメソッドの受け手にしか使わなければ、FrozenError のメッセージを読まない
  EXC_NO_MESSAGE = %i[class is_a? kind_of? instance_of? receiver].freeze
  # Struct のメンバーの名前（Ruby の識別子。? ! = で終わる名前と、Struct や Object がすでに持つ名前は入れない）
  STRUCT_MEMBER = /\A[a-z_][A-Za-z0-9_]*\z/
  STRUCT_RESERVED = %w[initialize to_a to_s inspect to_h members values size length each select filter dig hash eql?
                       deconstruct deconstruct_keys class object_id send freeze frozen? dup clone tap then display
                       method methods nil? is_a? kind_of? instance_of? respond_to? equal? itself].freeze
  # Struct・Data が作るメソッドのうち、本体の def と module で定義し直させない名前（意味論の structGenNames）
  GEN_NAMES = %w[to_a to_h members each with to_s inspect].freeze
  # Data のメンバーにしない名前（Struct の分に加えて、Data が持つ with）
  DATA_RESERVED = (STRUCT_RESERVED + %w[with]).freeze
  # 既定引数の式に書かないもの。既定値はメソッドの本体の前に代入として足すので、本体の中と同じに読めるが、
  # ブロック・Proc・制御の移動・例外の扱いは、引数の並びの中で CRuby と同じに振る舞うかを確かめていないので入れない
  DEFAULT_FORBIDDEN = %w[proc send_block call_block call_proc send_proc yield block_given next break return
                         rescue ensure raise_c raise_v masgn ivar_set cassign].freeze

  module_function

  # spinelean の Ruby のメソッド名（意味論の isMethodName と同じ形。予約した名前は意味論の ClassDef.ok が外す）
  METHOD_NAME = /\A[a-z_][A-Za-z0-9_]*[?!]?\z/
  # 代入のメソッドの名前（意味論の isSetterName）
  SETTER_NAME = /\A[a-z_][A-Za-z0-9_]*=\z/
  # --- レシーバなしの呼び出しの行き先（docs/decisions/2026-12-04-receiverless-calls.md） ---
  # レシーバなしで書くと、同じ名前のメソッドがあっても組み込み（構文）として読む名前。クラス・モジュールの本体に定義させない
  # （def・attr_reader・attr_accessor・Struct と Data のメンバー。`puts`・`p` も同じだが、こちらは意味論の reservedMethodNames が
  # 断る。トップレベルでは CoreMethods::OBJECT に入っている）。定義した場所で知らせるための検査で、呼び出しの側でも
  # kernel_call_check が断る
  SYNTAX_METHOD_NAMES = %w[block_given? proc lambda].freeze
  # include・継承・定数の代入・メソッドの定義のときに Ruby が暗黙に呼ぶ、モジュール・クラスの関数の名前。CLASS_HOOKS・MODULE_HOOKS は
  # Ruby と同じ時点で呼ぶ（ast_class_body.rb）。ほかは呼ばないので、読むと本体が黙って無視される。だから定義させない
  # （docs/decisions/2026-12-23-cruby-mismatches.md）
  HOOK_METHOD_NAMES = %w[included extended prepended inherited append_features extend_object prepend_features
                         method_added method_removed method_undefined singleton_method_added singleton_method_removed
                         singleton_method_undefined const_added const_missing].freeze
  # トップレベルに定義させない名前。トップレベルの def は Object の private メソッドになり、どのオブジェクトもその名前に応答する
  # ようになるので、Ruby が値に暗黙に問い合わせる名前（変換・フック）と重なると、組み込みのクラスの値の挙動が変わる。
  # 1つ目の並びは意味論の reservedMethodNames と同じ（クラスのメンバーに定義させない名前。harness/tables_check.rb が照合する）。
  # 2つ目は、Object 全体に効くときだけ困る変換（`format("%d", true)` の to_i、`zip` の to_a、`raise obj` の exception など）。
  # allocate もここ（トップレベルの def は Object 全体に効くので断るが、クラスのインスタンスのメソッドには定義してよい）。
  # 3つ目は、組み込みの操作が、その名前を持たない値に「応答すれば呼ぶ」形で問い合わせる名前のうち、上の2つにないもの
  # （`e.rewind` は元の配列の rewind、Enumerable の `each_slice` は size、`zip(x)` は x の each、`find(x)` は x の call、
  # Range の `each`・`count` は端の succ・integer?、Float の比較は相手の infinite?、Array・Hash の `dig` は途中の値の dig）。harness/implicit_calls_probe.rb が
  # 固定した CRuby で実測し、実測した名前がこの表か CoreMethods::OBJECT にあることを tables-check が確かめる。
  # 4つ目はキーワード（レシーバなしでは呼べない。`begin`・`end` は添字の Range らしさの問い合わせにも使われる）。
  # Object・Kernel・main がすでに持つ名前（CoreMethods::OBJECT）も定義させない（top_def_name）
  RESERVED_MEMBERS = %w[coerce to_str to_int to_ary to_hash to_proc to_sym to_io to_path to_regexp
                     method_missing respond_to_missing? respond_to? initialize_copy initialize_clone initialize_dup
                     puts p print raise new class send __send__ public_send
                     instance_variable_get instance_variable_set freeze dup clone equal? object_id __id__
                     hash eql? inspect to_s].freeze
  TOP_RESERVED = (RESERVED_MEMBERS +
                  %w[to_a to_h to_i to_f to_r to_c to_open exception allocate] +
                  %w[call dig each infinite? integer? rewind size succ] +
                  %w[alias and begin break case class def defined? do else elsif end ensure false for if in module next nil not or
                     redo rescue retry return self super then true undef unless until when while yield
                     __FILE__ __LINE__ __ENCODING__]).uniq.freeze
  # 開いてメソッドを足せる組み込みのクラスと、意味論が組み込みとして扱うメソッドの名前（Eval.lean の
  # openableClasses・builtinMethodNames と同じ。この名前のメソッドは足せない）
  OPEN_CLASSES = {
    "Integer" => %w[initialize to_s to_f floor ceil round truncate inspect even? odd? zero? abs times upto downto step succ pred +@ ~
                   positive? negative? nonzero? integer? finite? infinite? div modulo remainder ceildiv
                   & | ^ << >> [] bit_length allbits? anybits? nobits?
                   magnitude next ord to_i to_int numerator real conj conjugate denominator imag imaginary real? angle arg phase
                   abs2 size eql? === between? clamp ** pow fdiv],
    "Float" => %w[initialize to_f to_s to_i floor ceil round truncate inspect step +@
                 abs magnitude zero? positive? negative? nonzero? integer? finite? infinite? nan? abs2
                 to_int next_float prev_float fdiv quo modulo div remainder
                 eql? === between? clamp real conj conjugate imag imaginary real? angle arg phase numerator denominator ** to_r],
    "String" => %w[initialize length [] to_i inspect to_s ord empty? include? reverse upcase downcase to_sym split chars succ next upto each_char +@
                   dup << concat prepend replace clear size insert upcase! downcase!
                   strip lstrip rstrip chomp chop capitalize swapcase squeeze chr to_str intern bytesize ascii_only? getbyte slice
                   ljust rjust center eql? === casecmp casecmp? start_with? end_with? delete_prefix delete_suffix index rindex
                   between? clamp
                   count delete tr tr_s sub gsub match? byteindex byterindex byteslice hex oct sum to_f bytes codepoints lines partition
                   rpartition scan strip! lstrip! rstrip! chomp! chop! capitalize! swapcase! squeeze! delete_prefix! delete_suffix!
                   delete! tr! tr_s! sub! gsub! reverse! succ! next! slice! each_byte each_codepoint each_line
                   dump dedup encode scrub valid_encoding? []= append_as_bytes encode! scrub! grapheme_clusters
                   each_grapheme_cluster match unpack unpack1 to_r to_c b force_encoding encoding setbyte
                   unicode_normalize unicode_normalize! unicode_normalized?]
  }.freeze
  # 意味論が組み込みの値に持つメソッドの名前の全部: レシーバつきの呼び出しとして読む名前（下の call の最後の分かれ目と block_call）と、
  # 開ける組み込みのクラスのメソッド（OPEN_CLASSES。SENDS にない succ・pred は、同じ名前のメンバーを持つクラスがファイルにあるときに
  # 読む）。ユーザーのクラスのメンバーと同じ名前はこのほかにも読むが、組み込みの値では意味論の対象外になる。
  # harness/tables_check.rb が、この名前の操作の中で Ruby が値に暗黙に問い合わせる名前を実測する（TOP_RESERVED）
  RECEIVER_SENDS = (SENDS + BUILTIN_ENUM_SENDS + ENUMERATOR_SENDS + BLOCK_SENDS + SLICE_WHEN + COMPARABLE_METHODS + GEN_NAMES + INTROSPECT_SENDS +
                    %w[is_a? kind_of? with new] + OPEN_CLASSES.values.flatten).uniq.freeze
  # 読んでいる途中の状態をモジュールに持つので、複数のスレッドから呼ばれても1つずつ読む
  READ_LOCK = Mutex.new
  private_constant :READ_LOCK

  # reread が偽なら、そのまま読めたものを、対象外で止まりにくい文面に書き換えて読み直すことをしない（文字列化した AST の照合。harness/fuzz.rb）
  def program(source, path = "(source)", reread: true)
    READ_LOCK.synchronize do
      @problems = nil
      read_first(source, path, reread:)[1]
    end
  end

  # source を読み、[実際に読んだ文面, AST] を返す。
  # docs/decisions/2026-12-23-source-rewrite.md: そのまま読めないときだけ、意味論の AST に直接の形がない書き方を、
  # 同じに動く Ruby に書き換えて読み直す。
  # クラスの `def ==` は、書き換え（OperatorPass。組み込みのメソッドが中で呼ぶ `==` も写す）で読めないときだけ、メソッドの呼び出しとして
  # 読む（docs/decisions/2026-12-24-value-object-keys.md）
  def read_first(source, path, reread: true)
    growth_source(source)
    text, out = read_first_program(source, path, reread:)
    return [text, out] unless @growth_root && Growth.possible?(@growth_root) && !GrowthMarks.grows?(out)

    @top_lines << @top_lines.last if @top_lines&.any?
    [text, out + [GrowthMarks::WITNESS]]
  end

  # 書き換えの前の文面を覚える（`growth_init` が使うので、`read_program` の前に必ず呼ぶ）
  def growth_source(source)
    @growth_source = source
    @growth_bytes = source.b
    @growth_words = nil
    @growth_root = source.b.include?("while") ? Prism.parse(source).value : nil
    @growth_locals = nil
  end

  # 書き換えの前の文面と同じ変数が見つかったときだけ、Spinel が Bignum の型にする計算に印をつける（docs/decisions/2026-12-25-int-overflow.md）
  def growth_init(root)
    @marking = nil
    growth = Growth.new(root)
    same = growth.locals == (@growth_locals ||= Growth.new(Prism.parse(@growth_source).value).locals)
    @exact = same ? growth.exact : {}
  end

  def read_first_program(source, path, reread:)
    refuse_other_encodings(source)
    refuse_nil_size(source)
    begin
      read_ways(source, path, reread:)
    rescue Unsupported => e
      # 文字列の中身を空白にして調べたために動いた書き換えで、読めない形になったのかもしれない
      text = SourceRewrite.apply(source)
      SourceRewrite.keeping_text do
        raise e if SourceRewrite.apply(source) == text

        begin
          read_ways(source, path, reread:)
        rescue Unsupported
          raise e
        end
      end
    end
  end

  # 書き換えた文面は UTF-8 として読むので、ASCII でない文字を UTF-8 以外の約束（`# encoding: euc-jp` など）で書いたファイルは先に断る
  def refuse_other_encodings(source)
    return unless source.b.match?(/coding[:=]/n) && !source.b.ascii_only?

    parsed = Prism.parse(source)
    # Prism は、`ascii-8bit` と書いたファイルの encoding も UTF-8 と答える
    binary = parsed.magic_comments.any? { |c| c.key.match?(/coding\z/i) && c.value.match?(/\A(?:ascii-8bit|binary)\z/i) }
    raise Unsupported, "non-ASCII characters in a source whose encoding is not UTF-8" if binary || parsed.encoding != Encoding::UTF_8
  end

  # 大きさの決まらない Enumerator を作りうる名前（CRuby が `RETURN_SIZED_ENUMERATOR` に大きさの関数を渡さないものと、大きさを nil にできるもの）
  NIL_SIZE_NAMES = %w[each_line lines gsub gsub! upto step chunk chunk_while slice_when slice_before slice_after find detect
    find_index index rindex take_while drop_while bsearch bsearch_index each_entry lazy enum_for to_enum new].freeze
  # どのオブジェクトも（nil も）引き継ぐメソッドを書けるクラスとモジュール
  EVERY_OBJECT = %w[Object Kernel BasicObject NilClass].freeze
  # 1つ目の引数の名前のメソッドを呼ぶか、取り出すもの
  NAME_CALLS = %i[send __send__ public_send method public_method instance_method public_instance_method alias_method to_enum enum_for].freeze
  private_constant :NIL_SIZE_NAMES, :EVERY_OBJECT, :NAME_CALLS

  # EVERY_OBJECT のクラスとモジュールを開くところ。`module Box; class NilClass` は別のクラス（`NilClass = …` と書いた名前は、どちらともわからない）
  def core_openings(root)
    all = nodes_of(root).select { |n| n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode) }
    renamed = nodes_of(root).any? { |n| n.is_a?(Prism::ConstantWriteNode) && EVERY_OBJECT.include?(n.name.to_s) }
    outer = all.reject { |n| n.constant_path.slice.delete_prefix("::") == "Object" }
    all.select do |n|
      path = n.constant_path.slice
      next false unless EVERY_OBJECT.include?(path.delete_prefix("::"))

      renamed || path.start_with?("::") || outer.none? { |o| !o.equal?(n) && o.location.start_offset < n.location.start_offset && o.location.end_offset >= n.location.end_offset }
    end
  end

  # `Enumerator#size` は、大きさが nil でもその `call` を呼ぶ（CRuby の `enumerator_size` の `rb_check_funcall`）。トップレベルに
  # `def call` があると nil が答え、大きさはそのメソッドの値か例外になる。意味論にない形なので読まない
  # （docs/decisions/2026-12-28-string-symbol-rest.md）
  def refuse_nil_size(source)
    return unless source.b.match?(/\bcall\b/n) && source.b.match?(/\bsize\b/n)

    owners = [Prism.parse(source).value]
    owners += core_openings(owners[0])
    return unless owners.any? { |o| own_defs(o).include?(:call) }

    # 名前の文字列や Symbol は、名前で呼ぶメソッドがあるときだけ関係する
    named = nodes_of(owners[0]).any? { |n| n.is_a?(Prism::BlockArgumentNode) || n.is_a?(Prism::AliasMethodNode) || n.is_a?(Prism::CallNode) && NAME_CALLS.include?(n.name) }
    made = nodes_of(owners[0]).any? do |n|
      case n
      when Prism::CallNode
        # 引数のある `index(x)` は Enumerator を作らない。`new` は `Enumerator.new`
        # `3.upto(4)` の大きさは整数
        next false if n.name == :upto && n.receiver.is_a?(Prism::IntegerNode)

        NIL_SIZE_NAMES.include?(n.name.to_s) && !n.block.is_a?(Prism::BlockNode) && !(n.name.end_with?("index") && n.arguments) && n.name != :new ||
          n.name == :new && n.receiver&.slice&.end_with?("Enumerator")
      when Prism::SymbolNode, Prism::StringNode then named && NIL_SIZE_NAMES.include?(n.unescaped)
      end
    end
    raise Unsupported, "Enumerator#size beside a method named call that every object has" if made
  end

  # node の本体に直接書いた（クラスとモジュールの中は見ない）メソッドの名前
  def own_defs(node)
    body = node.is_a?(Prism::ProgramNode) ? node.statements : node.body
    todo = [body].compact
    found = []
    while (n = todo.pop)
      found << n.name if n.is_a?(Prism::DefNode) && n.receiver.nil?
      todo.concat(n.compact_child_nodes) unless n.is_a?(Prism::DefNode) || n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)
    end
    found
  end

  # 呼び出しを1つ読めないためにファイル全体を読めないときは、その呼び出しを、動いたところで対象外で止まるもの（`%oom:`）か、受け手が
  # 持たなければ NoMethodError になる呼び出しとして読む（docs/decisions/2026-12-28-late-calls.md）。ほかの読み方がなくなってから使うので、
  # 読めていたファイルの読み方は変わらない
  LATE_WAYS = %i[all plain unchecked structs records structs_and_records none hooks].freeze

  def read_ways(source, path, reread: true)
    @late_wanted = @late = @late_read = false
    if reread && source.b.match?(IMPLICIT_HOOK)
      # `method_missing` などは、どの組み込みの呼び出しからも呼ばれうる。文面の書き換えで読むのは、組み込みに渡すところがないときだけにし、
      # あれば意味論で動かす読み方を先に試す
      found = begin
        read_each_way(source, path, reread:)
      rescue Unsupported
        nil
      end
      return found if found && !found[0].include?(SourceRewrite::MissingPass::GUARD) && !reserved_member?(found[1], RESERVED_MEMBERS - %w[hash eql? inspect])

      hooked = implicit_read(source, path, [false])
      return hooked if hooked

      @late_wanted = @late = @late_read = false
    end

    found = read_each_way(source, path, reread:)
    return found unless reread && reserved_member?(found[1], RESERVED_MEMBERS - %w[hash eql? inspect])

    implicit_read(source, path) || found
  rescue Unsupported
    raise unless @late_wanted || source.b.match?(IMPLICIT_DEF)

    (late_read(source, path) if @late_wanted).then { |r| r unless r && reserved_member?(r[1], RESERVED_MEMBERS - %w[hash eql? inspect]) } || implicit_read(source, path) || raise
  end

  # `method_missing` が受け取りうる呼び出しの名前: 代入のメソッドの値は代入した値で、`&b` を受け取る `method_missing` に書いたブロックは Proc にする
  def implicit_names(root)
    missing = @all_defs.select { _1.name == :method_missing }
    return if missing.empty?

    calls = find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && _1.receiver }
    raise Unsupported, "[]= called by name beside method_missing" if calls.any? { _1.name == :[]= && _1.call_operator }
    @def_setters |= calls.select(&:attribute_write?).map { _1.name.to_s }.grep(SETTER_NAME)
    return unless @implicit == :procs && missing.any? { _1.parameters&.block }

    @blk_methods |= calls.select { |n| n.block.is_a?(Prism::BlockNode) && !IMPLICIT_FIXED.include?(n.name) && !literal_receiver?(n.receiver) }.map { _1.name.to_s }
  end
  IMPLICIT_FIXED = %i[new tap then instance_eval instance_exec].freeze
  def literal_receiver?(n) = [Prism::ArrayNode, Prism::HashNode, Prism::RangeNode, Prism::IntegerNode, Prism::StringNode, Prism::ConstantReadNode, Prism::ParenthesesNode].any? { _1 === n }

  # 暗黙に呼ばれる名前のメソッドを、書き換えずに意味論で動かす読み方（ast_implicit.rb）。はじめは呼び出しを後に延ばさずに読む
  IMPLICIT_DEF = /\bdef\s+(?:#{Regexp.union(Implicit::HOOKS + Implicit::CONVERSIONS)})(?!\w)|\balias\b|\balias_method\b/n
  IMPLICIT_HOOK = /\bdef\s+(?:#{Regexp.union(Implicit::HOOKS)})(?!\w)/n
  def implicit_read(source, path, lates = [false, true])
    # 読めなければ、ふだんの読み方の状態に戻す
    kept = instance_variables.to_h { [_1, instance_variable_get(_1)] }
    texts = [SourceRewrite.apply(source, Implicit::PASSES), SourceRewrite.apply(source, Implicit::NARROW)].uniq
    lates.product(texts, %i[procs blocks], [false, true]).each do |late, text, how, own_eq|
      @implicit = how
      @late = late
      @read_own_eq = own_eq
      @rewritten = text != source
      out = read_program(text, path)
      next unless reserved_member?(out, RESERVED_MEMBERS - %w[hash eql? inspect])

      out = Implicit.mark(out)
      @late_read = late
      return [text, out]
    rescue Unsupported
      next
    end
    kept.each { |k, v| instance_variable_set(k, v) }
    nil
  ensure
    @late = @rewritten = @read_own_eq = @implicit = false
  end

  def late_read(source, path)
    # 読めなければ、ふだんの読み方の状態に戻す（problems の説明が、ここで読んだものに引きずられないように）
    kept = instance_variables.to_h { [_1, instance_variable_get(_1)] }
    @late = true
    LATE_WAYS.each do |how|
      out = read_each_way(source, path, reread: false, only: how)
      @late_read = true
      return out
    rescue Unsupported
      next
    end
    kept.each { |k, v| instance_variable_set(k, v) }
    nil
  ensure
    @late = false
  end

  # 来る前の動きまで変える呼び出し。`exec` と `exit!` は、CRuby がまだ書き出していない出力を捨てる
  NOT_LATE = %i[exec exit! fork].freeze

  # 組み込みのクラスの private なメソッドのうち、Kernel のもの以外。意味論はないものとして NoMethodError にするので、後に延ばすときは対象外で止める
  CORE_PRIVATE = %w[_dump _load marshal_dump marshal_load state left convert recv receive import_methods singleton_method_added singleton_method_removed
                    singleton_method_undefined included extended prepended const_added method_added remove_const method_removed method_undefined
                    append_features prepend_features refine using extend_object module_function public protected private ruby2_keywords inherited
                    initialize initialize_copy initialize_dup initialize_clone respond_to_missing? method_missing].freeze

  # 最後に読んだプログラムが、上の読み方でだけ読めたか。止まりうる呼び出しは `problems` が並べる
  def late_read? = @late_read ? true : false

  # 読めない呼び出しに来た。それを後に延ばして読んでよければ真
  def late_call?
    @late_wanted = true
    @late
  end

  # 呼び出し node を読む block が Unsupported なら、node を、来たところで対象外で止まるものとして読む。引数を動かす前に止まってもよい
  # （それまでの出力は同じ）。読みかけの状態は、読む前に戻す
  def late_stop(node)
    kept = @late && instance_variables.to_h { [_1, instance_variable_get(_1)] }
    yield
  rescue Unsupported => e
    raise if NOT_LATE.include?(node.name) || !late_call?

    kept.each { |k, v| instance_variable_set(k, v) }
    { t: "send", recv: { t: "nil" }, name: "%oom:#{e.message.sub(/ \(line \d+\)\z/, "")}", args: [] }
  end

  # only: この読み方だけを使う
  def read_each_way(source, path, reread: true, only: nil)
    # docs/decisions/2026-12-24-heap-objects.md: 意味論が中身を持たないメソッドの定義を足した文面。読めなければ、足さずに読む
    filled = SourceRewrite.fill(source)
    rewritten = plain = nil
    classed = {}
    first = nil
    # 代わりの Time で読めなければ、組み込みの Time のまま、ほかの書き換えだけで読む
    ways = %i[fill none all named symbols plain unchecked structs records structs_and_records]
    ways << :core_time if source.b.match?(/\bTime\b/n)
    # 代わりの Range の Enumerator を読めなければ、ブロックなしの呼び出しを対象外で止める形で読む
    ways.insert(4, :ranges) if source.b.include?("..")
    ways << :hooks if source.b.match?(SourceRewrite::HookBodyPass::HOOK_DEF)
    if only
      ways = [only]
      rewritten = SourceRewrite.apply(source)
    end
    [false, true].each do |own_eq|
      # docs/decisions/2026-12-25-error-fields.md: 呼ぶ前にメソッドの有無を調べる文を足すと、後の書き換えが読める形にできないことがある。
      # そのときは、足さずに読む。端が数でない Range の代わりのクラス（docs/decisions/2026-12-25-range-values.md）と、`&` で渡す値の
      # 読み替え（docs/decisions/2026-12-25-block-arguments.md）も同じ
      ways.each do |how|
        rewrite = %i[all named ranges symbols plain unchecked structs records structs_and_records core_time hooks].include?(how)
        text = { fill: -> { filled }, none: -> { SourceRewrite.apply(source, []) }, all: -> { rewritten ||= SourceRewrite.apply(source) }, symbols: -> { strict_text(source) || source }, plain: -> { plain ||= SourceRewrite.apply(source, SourceRewrite::PASSES - BLOCK_PASSES) },
                 unchecked: -> { SourceRewrite.apply(source, SourceRewrite::PASSES - [SourceRewrite::LacksPass, SourceRewrite::RangeValuePass, *BLOCK_PASSES]) },
                 # 文面にない名前を送る式（docs/decisions/2026-12-27-runtime-calls.md）を足すと、後の書き換えが諦めることがある
                 named: -> { rewritten.include?("__send__") ? SourceRewrite.apply(source, NAMED_SENDS) : rewritten },
                 ranges: -> { rewritten.include?(SourceRewrite::RangeValuePass::NAME) ? SourceRewrite.apply(source, BLOCK_RANGES) : rewritten },
                 **%i[structs records structs_and_records].to_h { |w| [w, -> { classed[w] ||= SourceRewrite.public_send(w, source) }] },
                 # ast.rb がそのまま読むフックも、動くところの文に書き下す（docs/decisions/2026-12-30-hook-and-body-stops.md）
                 hooks: -> { SourceRewrite.apply(source, WRITTEN_HOOKS) },
                 core_time: -> { SourceRewrite.apply(source, SourceRewrite::PASSES - [SourceRewrite::TimePass, SourceRewrite::TimeClassPass]) } }[how].call
        next if how != :none && text == source || %i[named ranges symbols plain unchecked hooks].include?(how) && text == rewritten || how == :unchecked && text == plain
        # 代わりのクラスの `def ==` は、own_eq のときに読む
        next if %i[symbols plain unchecked].include?(how) && !own_eq && rewritten.include?("def ==")

        @read_own_eq = own_eq
        @rewritten = how != :none
        @filled = how == :fill
        @proc_passed = false
        out = read_program(text, path)
        # クラスに使えない名前のメソッド（to_s・to_ary など）は、書き換え（OperatorPass など）で読めるかもしれない。読めなければこのまま返し、
        # 呼ぶ側が知らせる
        reserved = !rewrite && reserved_member?(out)
        # 組み込みの Time では動いたら対象外で止まる形も、代わりのクラスで読めればそちらを使う（docs/decisions/2026-12-25-time-values.md）。
        # 端が数でない Range も同じ（docs/decisions/2026-12-25-range-values.md）
        time = !rewrite && (@uses_time && SourceRewrite::TimePass.better?(source) || SourceRewrite::RangeValuePass.better?(source) || SourceRewrite::BlockArgumentPass.better?(source) || SourceRewrite::ProcJumpPass.better?(source) || SourceRewrite::OwnExecPass.better?(source) || SourceRewrite::ChangedConstantPass.better?(source) || SourceRewrite::ErrorFieldsPass.better?(source))
        return handed_program(source, path, send_only: @proc_passed == :send && !reserved && !time) || [text, out] if reread && !rewrite && (@proc_passed || reserved || time)

        return [text, out]
      rescue Unsupported => e
        first = e if first.nil? || how == :all || own_eq && !%i[named ranges plain unchecked structs records structs_and_records core_time hooks].include?(how)
      end
      break unless [source, rewritten, *classed.values].compact.any? { _1.b.match?(/\bdef\s+==|:==|\balias\b/n) }
    end
    raise first || Unsupported.new("no other way to read")
  ensure
    @rewritten = @read_own_eq = @filled = false
  end

  ENUM_PASSES = [SourceRewrite::LazyPass].freeze
  MARKS = [SourceRewrite::LazyPass::MARK, SourceRewrite::ValueOpPass::MARK, SourceRewrite::IdentityHashPass::MARK, SourceRewrite::LastMatchPass::LM].freeze
  # 引数の配列をそのまま送る枝（SplatPass）は、元の呼び出しと同じなので、印に数えない
  SEND_ARM = /#{SourceRewrite::SendPass::ARM}(?!; [\w.@$]+\.__send__\(:__send__, \*)/n
  BLOCK_RANGES = SourceRewrite::PASSES.map { |k| k == SourceRewrite::RangeValuePass ? SourceRewrite::BlockRangePass : k }.freeze
  WRITTEN_HOOKS = SourceRewrite::PASSES.map { |k| k == SourceRewrite::HookBodyPass ? SourceRewrite::HookWritePass : k }.freeze
  NAMED_SENDS = SourceRewrite::PASSES.map { |k| k == SourceRewrite::SendPass ? SourceRewrite::NamedSendPass : k }.freeze
  BLOCK_PASSES = [SourceRewrite::BlockArgumentPass, SourceRewrite::BlockParameterPass].freeze

  # クラスの関数の `hash`・`eql?`・`inspect` は、意味論がふつうの名前として受け付ける
  def reserved_member?(prog, names = RESERVED_MEMBERS)
    prog.any? { |c| c[:t] == "class" && (c[:members].none? { _1[:name] == Implicit::MARK } && c[:members].any? { names.include?(_1[:name]) } || (c[:smethods] || []).any? { (names - %w[hash eql? inspect]).include?(_1[:name]) }) }
  end

  # `program` が読んだ文の並びの1つずつが、元のトップレベルの文の何行目からのものか
  def top_lines(source, path = "(source)")
    program(source, path)
    @top_lines
  end

  # docs/decisions/2026-12-23-argv-args.md・2026-12-23-stdin-env.md: `program` が読んだ AST の、外の入力を持つ定数の最初の値
  # （空の配列か Hash。gvar_init が最初の文に置く）を、input（ProgramInput）のものにした AST。入力を使わないプログラムはそのまま返す。
  # この定数への代入は読まないので、AST にあるのは gvar_init のものだけ。
  #   ARGV: 引数の配列、STDIN: 標準入力の行の配列（改行を含む）、ENV: 環境変数の Hash、$%zone: 環境の時差の秒数、$%random: 乱数を作る整数の配列、
  #   $%clock: 時計を読むたびに取り出すナノ秒の配列、$%ruby: RUBY_ENGINE などの配列（決めていなければ空のままにし、動かすときに ProgramInput.ruby_json が入れる）
  # 引数と環境変数の値は凍結しているので、凍結を調べるプログラムでは、文字列リテラルの `.freeze`（freeze_call）と同じ式で作る
  # （docs/decisions/2026-12-23-argv-frozen.md）
  def with_input(prog, input)
    i = prog.index { _1[:t] == "expr" }
    return prog unless i

    str = ->(s) { { t: "str", v: utf8(s) } }
    fixed = input_frozen?(prog) ? ->(s) { frozen_str(utf8(s)) } : str
    values = {
      "ARGV" => { t: "array", elems: input.args.map(&fixed) },
      "STDIN" => { t: "array", elems: utf8(input.stdin).lines.map(&str) },
      "ENV" => { t: "hash", elems: [{ t: "nil" }] + input.full_env.flat_map { |k, v| [str[k], fixed[v]] } },
      "$%zone" => { t: "int", v: input.zone.to_i.to_s },
      "$%random" => { t: "array", elems: (input.random || ProgramInput::DRAWS).map { |x| { t: "int", v: x.to_s } } },
      "$%clock" => { t: "array", elems: (input.clock || ProgramInput::CLOCK).map { |x| { t: "int", v: x.to_s } } },
      "$%ruby" => { t: "array", elems: input.ruby.to_a.map(&str) },
      "$%address" => { t: "array", elems: (input.address || ProgramInput::ADDRESS).map { |x| { t: "int", v: x.to_s } } }
    }
    prog.dup.tap { _1[i] = prog[i].merge(e: set_input(prog[i][:e], values)) }
  end

  # 乱数か時計を使うのに列を渡していないとき、別の列を渡した AST（出力が同じかを調べる）。ほかは nil
  def other_draws(prog, input)
    used = inputs_used(prog)
    more = {}
    more[:random] = ProgramInput::OTHER_DRAWS if input.random.nil? && used.include?("$%random")
    more[:clock] = ProgramInput::OTHER_CLOCK if input.clock.nil? && used.include?("$%clock")
    more[:address] = ProgramInput::OTHER_ADDRESS if input.address.nil? && used.include?("$%address")
    with_input(prog, input.with(**more)) unless more.empty?
  end

  # ARGV・標準入力・ENV・環境の時差・乱数の列・時刻の列のうち、読んだ AST が使うもの
  def inputs_used(prog)
    e = prog.find { _1[:t] == "expr" }&.fetch(:e)
    names = []
    while e
      a = e[:t] == "seq" ? e[:first] : e
      names << a[:name] if a[:t] == "const_set" && INPUT_CONSTS.include?(a[:name])
      e = e[:t] == "seq" ? e[:second] : nil
    end
    names
  end
  INPUT_CONSTS = %w[ARGV STDIN ENV $%zone $%random $%clock $%ruby $%address].freeze

  def utf8(s)
    v = s.encode(Encoding::UTF_8)
    raise ArgumentError, "input is not valid UTF-8: #{s.inspect}" unless v.valid_encoding?
    v
  end

  # プログラムが凍結を調べるか（`frozen?` か FrozenError を書くか）。`spinel-sem lean-src` の programToLean と同じ判定。
  # 文字列の中に書いてあるだけのときも真になるが、凍結した文字列で作るほうが実物に近いので害はない
  def input_frozen?(prog) = JSON.generate(prog, max_nesting: 0).match?(/%frozen\?|FrozenError/)

  # 凍結した String をヒープに作る式
  def frozen_str(v)
    str = { t: "send", recv: { t: "str", v: }, name: "%str_new", args: [] }
    { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: "%freeze" }, str] }
  end

  # 式の先頭に並ぶ初期化（gvar_init）の中の、入力を持つ定数の代入の右辺を替える
  def set_input(e, values)
    return e.merge(value: values[e[:name]]) if e[:t] == "const_set" && values.key?(e[:name])
    return e unless e[:t] == "seq"

    e.merge(first: set_input(e[:first], values), second: set_input(e[:second], values))
  end

  STRICT = /\bto_proc\b/n
  STRICT_PASSES = SourceRewrite::PASSES.map { _1 == SourceRewrite::SendPass ? SourceRewrite::SendStrictPass : _1 }.freeze

  def strict_text(source) = (SourceRewrite.apply(source, STRICT_PASSES) if source.b.match?(STRICT))

  # `xs.map(&f)` のように、意味論が Proc を受け取らないメソッドに Proc を渡すファイルは、ブロックに書き換えたものが読めればそちらを使う
  # （docs/decisions/2026-12-24-proc-parameters.md）
  # send_only は、読み直す理由が `o.send(m)` か lazy だけのとき。SendPass か LazyPass が書き換えていなければ、
  # 元のまま読む
  # `&` で渡す値の読み替えがあって読めなければ、読み替えずに試す。代わりの Range や Time が、ほかの書き換えとぶつかって読めないときは、
  # 組み込みのクラスのままで読む
  def handed_program(source, path, send_only: false)
    sets = [SourceRewrite::PASSES, SourceRewrite::PASSES - BLOCK_PASSES]
    sets.insert(1, STRICT_PASSES) if source.b.match?(STRICT)
    # 値の変わる定数か、proc の return・break だけを書き換えて読めれば、ほかは元のまま読む
    sets.unshift([SourceRewrite::ChangedConstantPass]) if SourceRewrite::ChangedConstantPass.better?(source)
    sets.unshift([SourceRewrite::ProcJumpPass]) if SourceRewrite::ProcJumpPass.better?(source)
    sets += [BLOCK_RANGES, BLOCK_RANGES - BLOCK_PASSES] if SourceRewrite::RangeValuePass.better?(source)
    sets << SourceRewrite::PASSES - [SourceRewrite::RangeValuePass]
    sets << SourceRewrite::PASSES - [SourceRewrite::TimePass] if source.b.match?(/\bTime\b/n)
    # ほかの書き換えが要らないファイルでは、lazy だけを書き換える（関係のない書き換えで、読めていたものが読めなくならないように）
    sets.unshift(ENUM_PASSES) if send_only && !marked?(SourceRewrite.apply(source, SourceRewrite::PASSES - ENUM_PASSES), source)
    texts = sets.lazy.map { SourceRewrite.apply(source, _1) }
    texts.uniq.each { |text| (out = handed_text(text, source, path, send_only)) and return out }
    nil
  end

  # 書き換えないと意味論が止まる形があったか
  def marked?(rewritten, source)
    MARKS.any? { rewritten.include?(_1) } || rewritten.b.match?(SEND_ARM) || SourceRewrite::StringFormPass.changes?(source) || SourceRewrite::CoreSendPass.changes?(source) || SourceRewrite::CountedBlockPass.changes?(source)
  end

  def handed_text(rewritten, source, path, send_only)
    return nil if rewritten == source || (send_only && !marked?(rewritten, source))

    @rewritten = true
    out = read_program(rewritten, path)
    # 書き換えても、意味論が受け付けない名前（Eval.lean の reservedMethodNames）が残ったものは、読めないのと同じ
    reserved_member?(out, RESERVED_MEMBERS - %w[hash eql? inspect]) ? nil : [rewritten, out]
  rescue Unsupported
    return nil if @read_own_eq || !rewritten.include?(SourceRewrite::RangeValuePass::NAME)

    # 代わりのクラスの `def ==` を、メソッドの呼び出しとして読む
    @read_own_eq = true
    retry
  ensure
    @rewritten = @read_own_eq = false
  end

  # spinelean で読めないところを全部集める。トップレベルの文・クラスのメンバー・文の並びの文ごとに読み、
  # 読めない文は飛ばして次を読む（1つの文の中では最初の1つだけ）。メッセージは Unsupported と同じ「理由 (line N)」の形
  def problems(source, path = "(source)")
    READ_LOCK.synchronize do
      @problems = []
      growth_source(source)
      begin
        rewritten = SourceRewrite.apply(source)
        @rewritten = rewritten != source
        @read_own_eq = true
        read_program(rewritten, path)
      rescue Unsupported => e
        @problems << e.message
      end
      # モジュールの中から出したクラスの名前（harness/source_rewrite_namespaces.rb）は、元の書き方で知らせる
      @problems.map { _1.gsub(/(?<=\w)__sr_(?=[A-Z])/, "::") }.uniq.sort_by.with_index { |m, i| [m[/\(line (\d+)\)\z/, 1].to_i, i] }
    ensure
      @problems = nil
      @rewritten = @read_own_eq = false
    end
  end

  # program が実際に読む文面（書き換えたときはその後のもの。行の番号は source と同じ）
  def source_read(source)
    READ_LOCK.synchronize do
      read_first(source, "(source)")[0]
    rescue Unsupported
      SourceRewrite.apply(source)
    end
  end

  # 書き換えが `require` の代わりに入れたクラス（harness/library_sources/ の、`__sr_library` を持つもの）か
  def library_class?(node)
    # `Fiber` の書き換え（source_rewrite_fibers.rb）が置く `class FiberError < StandardError; end`。CRuby では何もしない文
    return true if node.is_a?(Prism::ClassNode) && node.constant_path.slice == "FiberError" && node.superclass&.slice == "StandardError" && node.body.nil?
    # `exit` の書き換え（source_rewrite_exit.rb）が置く `class SystemExit < Exception; end`。CRuby では何もしない文
    return true if @rewritten && node.is_a?(Prism::ClassNode) && node.constant_path.slice == "SystemExit" && node.superclass&.slice == "Exception" && node.body.nil?
    # システムコールの例外の書き換え（source_rewrite_errno.rb）が置く `class SystemCallError < StandardError; end`。CRuby では何もしない文
    return true if @rewritten && node.is_a?(Prism::ClassNode) && node.constant_path.slice == "SystemCallError" && node.superclass&.slice == "StandardError" && node.body.nil?
    # 意味論が持たない例外クラス（source_rewrite_small_calls.rb の CoreErrorPass）
    return true if @rewritten && node.is_a?(Prism::ClassNode) && node.body.nil? && node.superclass && SourceRewrite::CoreErrorPass::CLASSES[node.constant_path.slice.to_sym].to_s == node.superclass.slice

    @rewritten && node.body.is_a?(Prism::StatementsNode) && node.body.body.any? { |s| s.is_a?(Prism::DefNode) && s.name == :__sr_library }
  end

  # problems のとき、読めない文を記録して nil を読んだことにする（結果の AST は使わない）
  def guard
    return yield unless @problems
    begin
      yield
    rescue Unsupported => e
      @problems << e.message
      { t: "nil" }
    end
  end

  # docs/decisions/2026-12-07-alias-gvar.md: `alias g f`（どこでも）と `alias_method :g, :f`（クラス・モジュールの本体）を、
  # 同じ文の並びで前に書いた `def f` の写しの `def g` に読み替える。Ruby の alias はその時点の f の本体を g に写すので、
  # あとで f を定義し直しても g は変わらない。写しはこれと同じ。前に `def f` がないもの（継承したメソッド・組み込みのメソッド・
  # attr_reader が作るメソッド）、f の本体に super・__method__ があるもの（写すと探す名前が g になる）は読まない
  class AliasExpander < Prism::MutationCompiler
    # problems が配列なら、読めない alias を例外にせずそこに記録して、文を取り除く（SpinelAst#problems）
    def initialize(problems)
      super()
      @problems = problems
    end

    def visit_class_node(node)
      node.copy(constant_path: visit(node.constant_path), superclass: visit(node.superclass), body: class_body(node.body))
    end

    def visit_module_node(node)
      node.copy(constant_path: visit(node.constant_path), body: class_body(node.body))
    end

    def visit_statements_node(node) = expand(node, false)

    private

    def class_body(body) = body.is_a?(Prism::StatementsNode) ? expand(body, true) : visit(body)

    def expand(node, in_class)
      out = []
      node.body.each do |n|
        pair = alias_pair(n, in_class)
        next out << visit(n) unless pair

        begin
          out << alias_def(out, n, *pair)
        rescue Unsupported => e
          raise unless @problems

          @problems << e.message
        end
      end
      node.copy(body: out)
    end

    # [新しい名前, 元の名前]。alias の形でなければ nil
    def alias_pair(n, in_class)
      if n.is_a?(Prism::AliasMethodNode)
        return nil unless n.new_name.is_a?(Prism::SymbolNode) && n.old_name.is_a?(Prism::SymbolNode)

        [n.new_name.unescaped, n.old_name.unescaped]
      elsif in_class && n.is_a?(Prism::CallNode) && n.name == :alias_method && n.receiver.nil? && n.block.nil?
        args = n.arguments&.arguments || []
        return nil unless args.size == 2 && args.all? { _1.is_a?(Prism::SymbolNode) }

        args.map(&:unescaped)
      end
    end

    def alias_def(prev, n, new_name, old_name)
      i = prev.rindex { _1.is_a?(Prism::DefNode) && _1.receiver.nil? && _1.name.to_s == old_name }
      raise Unsupported, "alias of #{old_name} without a preceding def #{old_name} in the same body (line #{n.location.start_line})" unless i
      # 間の文の中で f を定義し直していない
      if prev[(i + 1)..].any? { |s| nested_def?(s, old_name) }
        raise Unsupported, "alias of #{old_name} redefined inside a statement (line #{n.location.start_line})"
      end
      d = prev[i]
      if uses?(d.body) { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) || (x.is_a?(Prism::CallNode) && x.name == :__method__) }
        raise Unsupported, "alias of #{old_name} whose body uses super or __method__ (line #{n.location.start_line})"
      end
      d.copy(name: new_name.to_sym)
    end

    def nested_def?(node, name) = uses?(node) { _1.is_a?(Prism::DefNode) && _1.name.to_s == name }

    def uses?(node, &pred)
      return false if node.nil?
      return true if pred.(node)

      node.compact_child_nodes.any? { uses?(_1, &pred) }
    end
  end

  NUM_MAKERS = %i[Rational Complex to_r to_c quo i rationalize].freeze

  def num_node?(node)
    return true if node.is_a?(Prism::RationalNode) || node.is_a?(Prism::ImaginaryNode)
    return true if node.is_a?(Prism::CallNode) && NUM_MAKERS.include?(node.name)
    # `2 ** -1`・`2.pow(-1)` は Rational（法のある `5.pow(-1, 3)` は Integer）。指数が変数なら、文面からはわからない（意味論が Rational の演算を対象外にする）
    if node.is_a?(Prism::CallNode) && %i[** pow].include?(node.name) && node.arguments&.arguments&.size == 1
      n = node.arguments.arguments.first
      n = n.body.body.first while n.is_a?(Prism::ParenthesesNode) && n.body.is_a?(Prism::StatementsNode)
      return true if n.is_a?(Prism::IntegerNode) && n.value.negative?
    end
    node.is_a?(Prism::ConstantReadNode) && %i[Rational Complex].include?(node.name)
  end

  # 2度書いた引数 `|_a, _a|` を本体で読むと、1つ目の値になる。意味論は後のものを読むので、読まない（SelfCallPass が名前を分ける）
  def repeated_parameters(node, scope = nil)
    scope = node if node.is_a?(Prism::DefNode) || node.is_a?(Prism::BlockNode) || node.is_a?(Prism::LambdaNode)
    if node.respond_to?(:repeated_parameter?) && node.repeated_parameter? && scope && find_nodes(scope) { |x| x.is_a?(Prism::LocalVariableReadNode) && x.name == node.name }.any?
      raise Unsupported, "the parameter #{node.name} written twice (#{loc(node)})"
    end
    node.compact_child_nodes.each { repeated_parameters(_1, scope) }
  end

  # UncaughtThrowError は、引数2つ（タグと値）から作る。意味論はほかの例外と同じに作ってしまうので、作りうる使い方は読まない
  ASKS_CLASS = %i[is_a? kind_of? instance_of? == != equal? eql?].freeze

  def throw_error_uses(root)
    nodes = nodes_of(root)
    asked = nodes.flat_map do |n|
      case n
      when Prism::RescueNode then n.exceptions
      when Prism::WhenNode then n.conditions
      when Prism::InNode then nodes_of(n.pattern)
      when Prism::CallNode then ASKS_CLASS.include?(n.name) ? [n.receiver, *n.arguments&.arguments] : []
      else []
      end
    end
    made = nodes.find { |n| n.is_a?(Prism::ConstantReadNode) && n.name == :UncaughtThrowError && asked.none? { _1.equal?(n) } }
    raise Unsupported, "UncaughtThrowError as a value (#{loc(made)})" if made
  end

  def read_program(source, path)
    @file = path
    result = Prism.parse(source, filepath: path)
    raise Unsupported, "parse error: #{result.errors.map(&:message).join('; ')}" unless result.success?

    root = result.value
    repeated_parameters(root) if source.b.match?(/\b_\w*\b.*\b_\w*\b/mn)
    throw_error_uses(root) if source.b.include?("UncaughtThrowError")
    root = root.accept(AliasExpander.new(@problems)) if source.b.include?("alias")
    stmts = root.statements.body
    @pass_root = root
    @shadow_reads = nil
    @all_nodes = @pass_symbols = @user_defs = @one_value_each = @trailing_comma = @method_values = @rescues = @named = @plain_each = @adds_enumerators = @makes_sequences = @plain_tag_names = @held_ranges = @held_count = @class_freeze = nil
    @live_jumps = @rewritten && source.include?(SourceRewrite::ProcJumpPass::LIVE)
    # 出したクラスの名前の見えるところを、もう直してあるか
    @names_back = @rewritten && source.b.include?("def #{SourceRewrite::NamespacePass::NAMES_BACK} = nil;")
    @dual_depth = 0
    # トップレベルの最初に並べた `require "stringio"` などは読み飛ばす（値は使われない。ライブラリを使えるのはその後）
    @required = []
    while (lib = require_lib(stmts.first))
      @required << lib
      stmts = stmts.drop(1)
    end
    # docs/decisions/2026-12-14-set.md: Set を使うプログラムでは、比較の演算子と `+`・`-` を左辺のメソッドの呼び出し（op_call）に読む
    @uses_io = source.b.match?(/StringIO|STDIN|\$stdin/n)
    @uses_set = source.b.match?(/\bSet\b|\bto_set\b/n)
    # docs/decisions/2026-12-16-time-utc.md: Time を使うプログラムも同じ（Time の `+`・`-`・比較は左辺のメソッド）
    @uses_time = source.b.match?(/\bTime\b/n)
    # docs/decisions/2026-12-15-rational-complex.md: Rational・Complex を作るかもしれないプログラム（コメントは見ない）では、
    # 算術と比較の演算子を op_call に、`-x` を `x.-@` に読む（Integer・Float どうしでは同じ値になる）
    @uses_num = find_nodes(root) { num_node?(_1) }.any?
    @rescues = source.b.match?(/\brescue\b/n)
    @top_defs = stmts.grep(Prism::DefNode).select { _1.receiver.nil? }.map(&:name)
    # docs/decisions/2026-12-02-data-module.md: トップレベルの `module M ... end`。名前から、本体のノード
    @module_defs = {}
    stmts.grep(Prism::ModuleNode).each do |m|
      next unless m.constant_path.is_a?(Prism::ConstantReadNode)
      @module_defs[m.constant_path.name.to_s] ||= m
    end
    @defined_modules = []
    hooks_init(root)
    stages_init(stmts)
    # docs/decisions/2026-12-22-class-values.md: トップレベルの文（クラスの定義の順を調べる）
    @top_stmts = stmts
    @late_consts = []
    @late_top_consts = []
    @range_reads = range_only_reads(root)
    @array_vars = find_nodes(root, Prism::LocalVariableWriteNode) { |n| n.is_a?(Prism::LocalVariableWriteNode) && n.value.is_a?(Prism::ArrayNode) }.map { _1.name.to_s }.uniq
    # レシーバつきの呼び出し `x.m` として読むメソッド名（どれかのクラスのメンバー）
    @program_root = root
    growth_init(root)
    @capacities = nil
    @enumerable_only = nil
    @class_methods = stmts.grep(Prism::ClassNode).flat_map { |c| class_member_names(c) }.uniq
    # docs/decisions/2026-12-16-rest-setter.md: クラスの本体に def で書いた代入のメソッド `x=` の名前と、`o.x = e` の値を
    # 入れておく隠れた変数の番号
    @def_setters = stmts.select { |c| c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode) }.flat_map { |c| class_body(c).grep(Prism::DefNode) }.map { |d| d.name.to_s }
                        .select { |n| SETTER_NAME.match?(n) }.uniq
    @uses_default_setter = find_nodes(root, Prism::DefNode, Prism::SymbolNode, Prism::CallNode) { default_setter?(_1) }.any?
    @asgn_tmp = 0
    @binary_text = nil
    # docs/decisions/2026-12-23-string-encoding.md: `x.encoding` の x の作り方（最初の `encoding` を読むときに調べる）
    @enc_root = result.encoding == Encoding::UTF_8 ? root : nil
    @enc_info = nil
    @enc_tmp = 0
    @private_names = private_method_names(stmts)
    # ブロックつきの呼び出し `f(...) { }` をトップレベルのメソッドとして読む名前
    @top_methods = SourceRewrite::Names.new(stmts.grep(Prism::DefNode).map { |d| d.name.to_s }.uniq)
    # docs/decisions/2026-12-18-catch-throw-method.md: `method(:f)` の引数を調べる def（レシーバなしのもの全部）と、
    # catch・throw を読んだか（読んだら隠れた定数 `$%catch` を作る）
    @all_defs = find_nodes(root, Prism::DefNode) { _1.is_a?(Prism::DefNode) && _1.receiver.nil? }
    @called_in = nil
    # `def self.f` の名前。クラスの値への呼び出しが、組み込みのメソッドでなくこれを呼ぶことがある
    @singleton_names = find_nodes(root, Prism::DefNode) { _1.is_a?(Prism::DefNode) && _1.receiver }.map { _1.name.to_s }
    # トップレベルに書いた proc の return は、lambda が動いている間に呼ぶと、プログラムを終えずに LocalJumpError になる
    if (ret = top_return(root)) && find_nodes(root, Prism::LambdaNode, Prism::CallNode) { lambda_node?(_1) }.any?
      raise Unsupported, "return in a top-level proc of a file with lambdas (#{loc(ret)})"
    end
    @uses_catch = false
    exec_init(root)
    # ファイルの中のクラスの名前と、代入している定数の名前（どちらでもない定数の参照は読まない）
    @class_names = stmts.grep(Prism::ClassNode).map { |c| c.constant_path.name.to_s rescue nil }.compact - OPEN_CLASSES.keys
    # docs/decisions/2026-12-02-struct-retry.md: Struct のクラス。トップレベルの `C = Struct.new(:a, ...)`（do ... end の
    # 中に def を書ける）と `class C < Struct.new(:a, ...) ... end`。クラスの名前から、Struct.new の呼び出しと本体の def の並び
    @struct_defs = {}
    stmts.each do |n|
      if n.is_a?(Prism::ConstantWriteNode) && record_call?(n.value)
        @struct_defs[n.name.to_s] ||= [n.value, struct_block_body(n.value)]
      elsif n.is_a?(Prism::ClassNode) && record_call?(n.superclass) && n.constant_path.is_a?(Prism::ConstantReadNode)
        raise Unsupported, "block on #{record_label(n.superclass)} in a class definition (#{loc(n)})" if n.superclass.block
        @struct_defs[n.constant_path.name.to_s] ||= [n.superclass, class_body(n)]
      end
    end
    @class_names |= @struct_defs.keys
    @struct_defs.each_value do |call, body|
      # 読めない引数はここでは飛ばす（Struct のクラスを読むときに、場所つきで知らせる）
      names = begin
        struct_member_list(call)
      rescue Unsupported
        []
      end
      @class_methods |= names + (data_define_call?(call) ? [] : names.map { |x| "#{x}=" }) + GEN_NAMES
      @class_methods |= body.grep(Prism::DefNode).map { |d| d.name.to_s }
      @class_methods |= body_includes(body).flat_map { |m| module_method_names(m) }
    end
    check_include_order(stmts)
    # モジュールのメソッドもレシーバつきで呼べる
    @class_methods |= @module_defs.keys.flat_map { |m| module_method_names(m) }
    # 書き換える前のファイルに `inspect` を定義したクラスかモジュールがあるか
    # （shown_twin。書き換えが足すクラスの `inspect` は数えない）
    @own_inspect = @class_methods.include?("inspect") && @growth_source.to_s.b.match?(/\bdef\s+inspect\b|:inspect\b/n)
    # 表示を別に持つ Enumerator の受け手は、`inspect` を定義したクラスのオブジェクト
    @own_inspect ||= @rewritten && find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && _1.name == :"#{SourceRewrite::PREFIX}enum_shown" }.any?
    @uses_address = @force_identity != false && address_text?(root)
    @const_names = const_writes(root).uniq
    # クラスの中にだけある定数は、トップレベルから読むと NameError になる。モジュールか組み込みの定数と同じ名前なら、そちらを指すので読まない
    hiding = find_nodes(root, Prism::ModuleNode) { _1.is_a?(Prism::ModuleNode) }.map { _1.constant_path.slice } + SourceRewrite::CORE_NAMES.map(&:to_s) + SourceRewrite::ConstLookupPass::OTHERS + SourceRewrite::RubyConstantPass::NAMES.map(&:to_s)
    @top_const_names = const_writes(root, modules: false).uniq - (hiding - root.statements.body.grep(Prism::ConstantWriteNode).map { _1.name.to_s })
    # docs/decisions/2026-12-23-argv-empty.md: ARGV は、引数なしで起動したときの空の配列。最初の文で作る定数（gvar_init）。
    # 引数を渡すときは with_input が値を差し替える
    @uses_argv = find_nodes(root, Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::GlobalVariableReadNode) { argv?(_1) }.any?
    # 標準入力の行と ENV。書き換え（harness/source_rewrite_input.rb）が作った名前から読む（docs/decisions/2026-12-23-stdin-env.md）
    @uses_stdin, @uses_env = %i[__sr_stdin __sr_env].map { |x| @rewritten && find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && _1.name == x }.any? }
    # 環境の時差（harness/source_rewrite_time.rb。docs/decisions/2026-12-25-time-zone-input.md）
    @uses_zone = @rewritten && find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && _1.name == :__sr_zone }.any?
    # 乱数を作る整数の列（harness/source_rewrite_random_draws.rb。docs/decisions/2026-12-25-random-input.md）
    @uses_random = @rewritten && find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && _1.name == :__sr_random }.any?
    # RUBY_ENGINE などの値（harness/source_rewrite_ruby_constants.rb）
    @uses_ruby = @rewritten && find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && _1.name == :__sr_ruby }.any?
    # 時計を読むたびに取り出すナノ秒の列（harness/source_rewrite_time.rb・source_rewrite_clock.rb。docs/decisions/2026-12-25-current-time-input.md）
    @uses_clock = @rewritten && find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && _1.name == :__sr_clock }.any?
    { "ARGV" => @uses_argv, "STDIN" => @uses_stdin, "ENV" => @uses_env }.each { |x, used| [@const_names, @top_const_names].each { _1 << x } if used }
    # 継承（class C < P）。クラスの名前から、本体のノードとすぐ上のクラスの名前
    @class_nodes = {}
    @opened = {}
    @class_parents = {}
    @own_includes = {}
    stmts.grep(Prism::ClassNode).each do |c|
      next unless c.constant_path.is_a?(Prism::ConstantReadNode)
      n = c.constant_path.name.to_s
      @class_nodes[n] ||= @stages[n]&.node || c
      (@opened[n] ||= []) << c if OPEN_CLASSES.key?(n)
      @class_parents[n] = c.superclass.name.to_s if c.superclass.is_a?(Prism::ConstantReadNode)
      # `class A < B` と `class B < A`。Ruby では NameError か TypeError
      raise Unsupported, "a class that is its own ancestor (#{loc(c)})" if ancestors_of(n).include?(n)
    end
    # クラスの関数の名前（継承・extend したものを含む）。クラスの値への呼び出し `k.f(...)` に読む
    @class_fn_names = @class_nodes.keys.flat_map { |c| class_function_names(c) }.uniq
    # Comparable を include するクラスがあるか（あれば比較の演算子を op_call に読む）
    @comparable = @class_nodes.values.any? do |c|
      body_includes(class_body(c)).include?("Comparable")
    rescue Unsupported
      false
    end
    @comparable ||= @struct_defs.values.any? { |_, body| body_includes(body).include?("Comparable") }
    @defined_classes = []
    # `&blk` を受け取るメソッドの名前。この名前にブロックを書いた呼び出しは、ブロックを Proc にして渡す
    @blk_methods = (stmts.grep(Prism::DefNode) + stmts.grep(Prism::ClassNode).flat_map { |c| class_body(c).grep(Prism::DefNode) })
      .select { |d| d.parameters&.block }.map { |d| d.name.to_s }.uniq
    implicit_names(root) if @implicit
    # レシーバなしの呼び出しの行き先（docs/decisions/2026-12-04-receiverless-calls.md）: self が main でないところから
    # 呼ばれうるトップレベルのメソッドと、このファイルで self になりうる組み込みのクラス
    @nonmain_tops = nonmain_top_methods(stmts)
    @self_classes = builtin_self_classes(stmts)
    @class_selves = stmts.grep(Prism::ClassNode).any? { |c| find_nodes(c) { |d| d.is_a?(Prism::DefNode) && d.receiver.is_a?(Prism::SelfNode) || d.is_a?(Prism::SingletonClassNode) }.any? }
    @in_nonmain_top = false
    @early_names = early_names(stmts)
    # Proc にとらえられる変数: スコープ（ノード）ごとの変数名と、Proc ごとのとらえる変数の並び
    @cells = {}.compare_by_identity
    @captures = {}.compare_by_identity
    @repeated_procs = RepeatedProcs.find(root)
    @slice_to_a = {}.compare_by_identity
    # その場で回す呼び出しのレシーバになった Lazy の段（lazy_stage_call で読んでよいもの）
    @lazy_forced = {}.compare_by_identity
    # `&.` のレシーバのノードと、その値を入れた変数（safe_nav_call）。`&.` ごとに別の名前 `%sn<i>` を使う
    @safe_recv = {}.compare_by_identity
    @safe_count = 0
    # `$!`・引数のない raise・cause の読み方（docs/decisions/2026-12-22-exception-cause.md）
    @exc_full = find_nodes(root, Prism::CallNode, Prism::SymbolNode, Prism::GlobalVariableReadNode) { exc_name?(_1, EXC_CAUSE_NAMES) || bare_raise?(_1) || (_1.is_a?(Prism::GlobalVariableReadNode) && _1.name == :$!) }.any? && exc_dynamic?(root, :top)
    @exc_bt = @exc_full && !find_nodes(root, Prism::CallNode, Prism::SymbolNode) { exc_name?(_1, EXC_BT_NAMES) }.empty?
    @exc_id = 0
    @pass_id = 0
    @exc_stack = []
    @exc_same = {}.compare_by_identity
    # ブロックや lambda の中から、外側のローカル変数に代入している変数の名前
    @exc_closure_writes = find_nodes(root) { exc_local_write?(_1) && _1.depth.positive? }.map { _1.name.to_s }.uniq
    freeze_init(root)
    # initialize の中の self と、ブロックの中の `@x = e` があるので、クラスはどれもヒープに置く
    @freeze_heap ||= @exec_used
    analyze(root, [[root, false]])
    @scopes = [root]
    @in_proc = false
    @in_blk_method = false
    @ctx = nil
    # いちばん内側の、next / break が抜ける先（:block か :while。メソッドの本体やトップレベルでは nil）。
    @jump = nil
    # return を読んでよいか（メソッドの本体と Proc の本体。initialize の本体とトップレベルでは読まない）。
    @ret_ok = false
    # initialize の本体の中か（lambda の本体を除く）。`&blk` を受け取るメソッドに書いたブロックの return は、
    # ブロックを書いたメソッドから戻るので、initialize の中では読まない。
    @in_init = false
    # retry を読んでよいか（rescue の節の本体の中。ブロック・proc・メソッドの定義・while の条件の中を除く）と、
    # いま読んでいる rescue の節で読んだ retry の数
    @retry_ok = false
    @retry_hits = 0
    # `$~` を読むトップレベル（docs/decisions/2026-12-13-regexp.md）
    @re_values = RegexpValues.new(root)
    @re_scope = stmts.any? { re_reads?(_1) }
    # モジュールの定義は、クラスの文と、本体の定数の代入の文の並びになる
    @top_lines = []
    @raised_values = []
    @plain_classes = []
    out = stmts.flat_map do |n|
      @foreign = foreign_name?(n)
      r = guard { top(n) }
      r = [r] unless r.is_a?(Array)
      @top_lines.concat([n.location.start_line] * r.size)
      r
    end
    # `raise k, msg` は `k.new(msg)` を先に呼ぶ形に読む。k が例外クラスでなければ、CRuby は new を呼ばずに TypeError にする
    raise Unsupported, "raise with a class value in a program that uses #{@plain_classes[0]} as a value (#{@raised_values[0]})" if @raised_values.any? && @plain_classes.any?

    out = exec_defs_top(out) unless @exec_defs.empty?
    out = top_last_match_init(out) if @re_scope
    out = out.map { |j| j[:t] == "expr" && json_convs(j).include?("%hash") ? hash_mix(j) : j } if @calls_hash
    freeze_guard(out) if @freezes
    return identity_program(source, path) if @force_identity.nil? && (@uses_address || compares_objects?(out))

    mark_strings(root, out)
  end

  # クラスを全部ヒープに置いて読み直す。それでは読めないプログラムは、もとのとおりに読む
  def identity_program(source, path)
    [true, false].each do |force|
      @force_identity = force
      return read_program(source, path)
    rescue Unsupported
      raise unless force
    end
  ensure
    @force_identity = nil
  end

  # 書き換えの前の文面にないクラスやメソッドの名前（標準ライブラリの代わりなど、読む側が足したもの）か
  def foreign?(name)
    word = name.to_s[/[^.#:]+\z/].to_s.b
    # 語としてあれば、文面全体から探さなくてよい
    name.to_s.include?("__sr") || !((@growth_words ||= @growth_bytes.scan(/\w+/n).to_h { [_1, true] }).key?(word) || @growth_bytes.include?(word))
  end

  def foreign_name?(node)
    case node
    when Prism::ClassNode, Prism::ModuleNode then foreign?(node.constant_path.slice)
    when Prism::DefNode then foreign?(node.name)
    else false
    end
  end

  def nested_eq(program) = @own_eq && @growth_source.b.match?(/def\s*\S*==|:==|Comparable/) ? NestedEq.mark(program) { foreign?(_1) } : program

  # `eql?`・`hash` を定義したクラスのあるプログラムの `a.eql?(b)` と `h.rehash`
  def nested_eql(program)
    source = @growth_source.b
    return program unless source.include?("rehash") || (source.include?("eql?") && source.match?(/def\s+(?:eql\?|hash)|:eql\?|:hash/))

    structs = program.filter_map { |c| c[:name] if c[:t] != "def" && @struct_defs.key?(c[:name].to_s) && (c[:members] || []).none? { _1[:name] == "eql?" } }
    NestedEq.mark_eql(program, structs) { foreign?(_1) }
  end

  def mark_strings(root, out)
    # 計算した文字列をしまう位置では書き換えできる String にする（docs/decisions/2026-12-07-fresh-strings.md）
    program = nested_eql(nested_eq(gvar_init(root, late_top_consts_init(late_consts_init(out)))))
    program = ExceptionNames.mark(program, @growth_source.b) { |name| foreign?(name) }
    program = ExceptionIdentity.mark(program, EXC_CLASSES) { foreign?(_1) }
    out = FreshStrings.mark(program, @class_methods | @top_methods, sets: @by_identity, literals: @literals, foreign: ->(name) { foreign?(name) },
                      names: @growth_source.b.match?(/\bname\b|encod|US.ASCII/i), plus: unary_plus?(root),
                      core: core_method_names(root),
                      large: @growth_source.b.match?(/(?:\d{2,}_000|\d{5,})\s*(?:\)|\.(?:times|upto|step))/n),
                      busy: @growth_source.b.match?(/\d_?\d{3}\.(?:times|upto|step)|\b(?:upto|downto|step)\([^)]*\d_?\d{3}|Array\.new\(\d{3}/n),
                      ends: @growth_source.b.match?(/[.:](?:begin|end|first|last|min|max|minmax)\b/n))
    FreshStrings.heap_strings?(out) ? out : without_conv(out, "%ascii_utf8")
  end

  # はじめに置いた印 name を除く（`gvar_init` が、最初の文の前につないでいる）
  def without_conv(n, name)
    case n
    when Array then n.map { without_conv(_1, name) }
    when Hash
      return without_conv(n[:second], name) if n[:t] == "seq" && n[:first] == conv_call(name)

      n.transform_values { without_conv(_1, name) }
    else n
    end
  end

  # 組み込みの値かクラスの値への呼び出しで、組み込みのメソッドの代わりに動きうる定義の名前
  def core_method_names(root)
    (@opened.keys + %w[Object Kernel BasicObject Comparable Enumerable]).uniq.flat_map { opened_names(_1) } + @module_defs.keys.flat_map { module_method_names(_1) } +
      @singleton_names + @top_methods.to_a + (find_nodes(root, Prism::SingletonClassNode) { _1.is_a?(Prism::SingletonClassNode) }.empty? && !@growth_source.b.match?(/define_method|define_singleton|class_eval|\.extend|alias/) ? [] : @class_methods.to_a)
  end

  # --- freeze と frozen?（docs/decisions/2026-12-22-freeze.md） ---

  # `# frozen_string_literal: true` が効いているファイルか。Prism は、Hash のキー・when のリテラル・式展開の中の文字には、
  # 書いていなくても凍結の印を付けるので、そこは見ない
  def frozen_literals?(node)
    case node
    when Prism::StringNode then node.frozen?
    when Prism::InterpolatedStringNode, Prism::InterpolatedSymbolNode, Prism::InterpolatedRegularExpressionNode then false
    when Prism::AssocNode then frozen_literals?(node.value)
    when Prism::WhenNode then !node.statements.nil? && frozen_literals?(node.statements)
    else node.compact_child_nodes.any? { frozen_literals?(_1) }
    end
  end

  # 同一性か凍結が見えうるリテラルの読み方（docs/decisions/2026-12-25-string-literals.md）。:frozen は凍結した String、:fresh は `%str_lit`
  # （CRuby では書き換えできる String、Spinel では凍結した String）、nil は読まない（意味論が対象外で止まる）。
  # 次のファイルは読まない: `x.+@`（CRuby の `+x` は、x が書き換える前のリテラルのときだけ複製する）、リテラルの `.freeze`
  # （凍結を調べないファイルでは、ただのリテラルに読む）。そのうち `"lit".frozen?` のように、じかに調べるリテラルだけは読める（:asked）
  def literals_as(root, calls)
    return :frozen if @frozen_literals

    text = ->(n) { n.is_a?(Prism::StringNode) || n.is_a?(Prism::InterpolatedStringNode) }
    freezes = !@freeze_literals && calls.any? { _1.name == :freeze && text.(_1.receiver) }
    return nil if frozen_literals?(root)

    freezes || unary_plus?(root) ? :asked : :fresh
  end

  # 文字列を、呼ぶメソッドの名前として使いうる呼び出し
  NAME_TAKERS = /\b(?:\w*send\w*|\w*method\w*|to_sym|intern|to_proc|inject|reduce|sum|\w*eval)\b/n

  # リテラルでない x への `+x` があるか。文字列の "+@" は、メソッドの名前として使いうるファイルでだけ数える
  def unary_plus?(root)
    text = ->(n) { n.is_a?(Prism::StringNode) || n.is_a?(Prism::InterpolatedStringNode) }
    named = @growth_source.b.match?(NAME_TAKERS)
    find_nodes(root) { |n| n.is_a?(Prism::CallNode) ? n.name == :+@ && !text.(n.receiver) : (n.is_a?(Prism::SymbolNode) || named && n.is_a?(Prism::StringNode)) && n.unescaped == "+@" }.any?
  end

  # `"lit".freeze` を書き換えようとして、その例外を受け止めうるファイルか（`FrozenError` とは書いていない）
  def frozen_literal_changed?(root)
    lits = find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && _1.name == :freeze && _1.receiver.is_a?(Prism::StringNode) }
    return false if lits.empty?
    return true if rescued_change?(root)

    vars = find_nodes(root, Prism::LocalVariableWriteNode) { |n| n.is_a?(Prism::LocalVariableWriteNode) && lits.any? { |l| l.equal?(n.value) } }.map(&:name)
    changed = find_nodes(root, Prism::CallNode) { |n| n.is_a?(Prism::CallNode) && FreshStrings::MUTATORS.include?(n.name.to_s) }.map(&:receiver)
    changed.any? { |r| lits.any? { |l| l.equal?(r) } || (r.is_a?(Prism::LocalVariableReadNode) && vars.include?(r.name)) }
  end

  # String を書き換えうる呼び出しと rescue が、どちらもあるファイルか
  def rescued_change?(root)
    !find_nodes(root, Prism::RescueNode, Prism::RescueModifierNode) { _1.is_a?(Prism::RescueNode) || _1.is_a?(Prism::RescueModifierNode) }.empty? &&
      !find_nodes(root, Prism::CallNode) { |n| n.is_a?(Prism::CallNode) && (n.name == :[]= || FreshStrings::MUTATORS.include?(n.name.to_s)) }.empty?
  end

  def freeze_init(root)
    # `frozen_string_literal: true` と書いたファイルのリテラル。StringIO は凍結した String を渡すと読むだけになるので、足さない
    @frozen_literals = (root.slice.match?(/frozen\?|FrozenError|equal\?/) || rescued_change?(root)) && !@required.include?("stringio") && frozen_literals?(root)
    # 凍結した String は CRuby が共有しうるので、`equal?` を `%same_frozen` に読む
    @writes_freeze = root.slice.include?("freeze") || @frozen_literals
    calls = find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && %i[freeze frozen?].include?(_1.name) }
    # 文字列リテラルの `.freeze` は、プログラムが凍結を調べる（`frozen?` か FrozenError を書く）ときだけ、凍結した String をヒープに置く
    # 2つの String が同じオブジェクトかを調べる（`equal?`）ときも置く（docs/decisions/2026-12-27-object-identity.md）
    asks_same = !find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && _1.name == :equal? }.empty?
    asks_same ||= find_nodes(root, Prism::CallNode) { |n| n.is_a?(Prism::CallNode) && n.receiver.nil? && %i[catch throw].include?(n.name) && identity_tag?(n) }.any?
    @asks_same = asks_same && !@required.include?("stringio")
    # StringIO のあるプログラムでは、同じ文面の `-"..."` が同じオブジェクトになることを写せない
    @hides_same = asks_same && !@asks_same
    @freeze_literals = @asks_same || calls.any? { _1.name == :frozen? } ||
                       !find_nodes(root, Prism::ConstantReadNode) { _1.is_a?(Prism::ConstantReadNode) && _1.name == :FrozenError }.empty? ||
                       frozen_literal_changed?(root)
    @freezes = calls.any? { _1.name == :freeze && (@freeze_literals || !_1.receiver.is_a?(Prism::StringNode)) }
    # 値オブジェクトは凍結の印を持てないので、`frozen?` か、クラスの中の `freeze` のあるプログラムではクラスをヒープに置く
    @freeze_heap = calls.any? { _1.name == :frozen? || _1.receiver.nil? || _1.receiver.is_a?(Prism::SelfNode) }
    @literals = literals_as(root, calls)
    # 要素を同一性で比べる Set があれば、値オブジェクトの同一性も見える（docs/decisions/2026-12-23-set-hash-rest.md）
    @by_identity = !find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && _1.name == :compare_by_identity }.empty?
    @freeze_heap ||= @by_identity
    # `==`・`eql?`・`hash` を定義したクラスのあるプログラム（docs/decisions/2026-12-24-value-object-keys.md）。値オブジェクトは、同じオブジェクトか
    # どうかを持たないので、クラスをヒープに置く
    names = @class_nodes.keys.flat_map { |c| class_member_names(@class_nodes[c]) + opened_names(c) } + @all_defs.reject(&:receiver).map { _1.name.to_s }
    @calls_hash = !find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && _1.name == :hash }.empty?
    @own_eq = names.include?("==")
    @own_key = names.include?("hash") || names.include?("eql?")
    @freeze_heap ||= @own_eq || @own_key
    @heap_classes = heap_classes(root)
    @freeze_quiet = @freezes && !exc_message_read?(root)
    @late_names = {}
    @private_calls = private_call_names(root)
    @match_quiet = pattern_quiet?(root)
    # ARGV の要素は、freeze を書かなくても凍結している
    if (@freezes || (@freeze_literals && (@uses_argv || @uses_env))) && @required.include?("stringio") && frozen_contents?(root, calls)
      raise Unsupported, "freeze in a program with StringIO"
    end
  end

  # StringIO の中身の String が凍結しうるか（docs/decisions/2027-01-01-argument-rest-stops.md）。凍結した String の上の StringIO は、CRuby では
  # 初めから書けず、開いた後に凍結すると IOError になる。意味論は区別しない。
  # どの StringIO もその場で作った String の上にあり、その String を取り出さないファイルか、凍結するのが配列などのリテラルだけのファイルなら凍結しない
  def frozen_contents?(root, calls)
    literals = [Prism::ArrayNode, Prism::HashNode, Prism::RangeNode, Prism::RegularExpressionNode, Prism::SymbolNode, Prism::IntegerNode, Prism::FloatNode]
    symbols = !find_nodes(root, Prism::SymbolNode) { _1.is_a?(Prism::SymbolNode) && _1.unescaped == "freeze" }.empty?
    only_containers = !symbols && !@uses_argv && !@uses_env && calls.all? { _1.name != :freeze || literals.include?(_1.receiver.class) }
    return false if only_containers && find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && _1.name == :-@ && _1.arguments.nil? }.empty?

    made = find_nodes(root, Prism::CallNode) { |n| n.is_a?(Prism::CallNode) && n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :StringIO }
    library = find_nodes(root, Prism::ClassNode) { _1.is_a?(Prism::ClassNode) && _1.name == :FileData__sr }.flat_map { |k| find_nodes(k, Prism::CallNode) { _1.is_a?(Prism::CallNode) } }
    asked = find_nodes(root, Prism::CallNode) { |n| n.is_a?(Prism::CallNode) && %i[is_a? kind_of? instance_of?].include?(n.name) }.flat_map { |n| n.arguments&.arguments.to_a }
    asked += find_nodes(root, Prism::WhenNode) { _1.is_a?(Prism::WhenNode) }.flat_map(&:conditions)
    known = made.map(&:receiver) + asked
    names = find_nodes(root, Prism::ConstantReadNode) { _1.is_a?(Prism::ConstantReadNode) && _1.name == :StringIO }
    taken = find_nodes(root) { |n| n.is_a?(Prism::CallNode) ? %i[string string= reopen].include?(n.name) && n.receiver && n.receiver.slice != "Files__sr" : n.is_a?(Prism::SymbolNode) && %w[string string= reopen].include?(n.unescaped) }
    !names.all? { |n| known.any? { _1.equal?(n) } } || !taken.empty? || !made.all? { |n| library.any? { _1.equal?(n) } || own_text?(n) }
  end

  # StringIO.new に渡すのが、ほかに読む人のいない、作ったばかりの String か
  def own_text?(call)
    as = call.arguments&.arguments.to_a
    text = ->(n) { n.is_a?(Prism::StringNode) || n.is_a?(Prism::InterpolatedStringNode) }
    as.empty? || (as.size == 1 && (text.(as[0]) || (as[0].is_a?(Prism::CallNode) && as[0].name == :+@ && text.(as[0].receiver))))
  end

  # 値オブジェクトのままでは意味論が値を決められないので、ヒープに置くクラスの名前（docs/decisions/2026-12-24-heap-objects.md）。
  # 値オブジェクトは initialize が終わるまで番地も self も持たず、できた後も同じオブジェクトかどうかを持たない。
  # 意味論は、インスタンス変数を書き換えるクラスを、その initialize の先頭でヒープに置く（ClassDef.mutable）ので、足りないものだけを選ぶ
  def heap_classes(root)
    @member_names = @class_nodes.values.flat_map { class_member_names(_1) } + @opened.keys.flat_map { opened_names(_1) } + @module_defs.keys.flat_map { module_method_names(_1) }
    inits = @class_nodes.transform_values { |k| class_body(k).grep(Prism::DefNode).reverse.find { |d| d.name == :initialize && d.receiver.nil? } }
    writers = @class_nodes.keys.select { |c| writes_ivars?(c) }
    identity = @heap_identity = @force_identity || object_identity?(root)
    if identity && (c = inits.keys.find { |k| inits[k] && made_constant?(root, k, inits[k]) })
      raise Unsupported, "K = #{c}.new whose initialize reads K, in a program that compares object identity"
    end
    needs = identity ? @class_nodes.keys : inits.keys.select { |c| inits[c] && !made_constant?(root, c, inits[c]) && !find_nodes(inits[c], Prism::SelfNode, Prism::LambdaNode, Prism::BlockArgumentNode, Prism::CallNode) { |n| self_or_proc?(n) }.empty? }
    # `send` に渡す名前が `instance_variable_set` になりうるファイル（docs/decisions/2026-12-27-runtime-calls.md）
    needs = inits.keys.select { |c| inits[c] && !made_constant?(root, c, inits[c]) } if !identity && @growth_source.b.match?(/(?<![.\w])instance_variable_set|variable(?=[_"'].*set)|\binstance(?=_?["'#])/n) && @growth_source.b.match?(/\b(?:send|__send__|public_send)\b/n)
    # 作ったオブジェクトをそのまま Hash のキーか Set の要素にするクラス（同じ中身でも、別のオブジェクトなら別のキー）
    needs |= keyed_classes(root).flat_map { |c| [c, *ancestors_of(c)] } & inits.keys.select { |c| inits[c] && !made_constant?(root, c, inits[c]) }
    # 作った後に initialize をもう一度呼びうるファイルでは、同じオブジェクトを書き換える
    needs |= inits.keys.select { |c| inits[c] && !made_constant?(root, c, inits[c]) } if calls_initialize?(root)
    # 書き換えるのが祖先のメソッドで、祖先の initialize を呼ばないクラス
    needs |= inits.keys.select { |c| inits[c] && !contains_super?(inits[c]) && !(ancestors_of(c) & writers).empty? }
    needs - writers
  end

  # def・undef・可視性の宣言のほかに、`initialize` の名前を書いた呼び出しがあるか
  def calls_initialize?(root)
    @growth_source.b.match?(/(?<!def )\binitialize\b/n) && find_nodes(root, Prism::CallNode) { |n|
      n.is_a?(Prism::CallNode) && (n.name == :initialize || %i[send __send__ public_send].include?(n.name) &&
        (a = n.arguments&.arguments&.first) && (a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) && a.unescaped == "initialize")
    }.any?
  end

  # `{ C.new(…) => v }`・`h[C.new(…)] = v`・`s.add(C.new(…))` の C のうち、`hash` を定義していないもの
  def keyed_classes(root)
    made = ->(n) { n.is_a?(Prism::CallNode) && n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) ? [n.receiver.name.to_s] : [] }
    calls = %i[[]= add add? store]
    # 自作の `add` などは Set のものとは限らないので、引数をそのまま Hash か Set に渡すもの（`def add(v) = @seen.add(v)`）だけ数える
    hands = find_nodes(root, Prism::DefNode) { |n| n.is_a?(Prism::DefNode) && calls.include?(n.name) && n.parameters&.requireds&.first.is_a?(Prism::RequiredParameterNode) }
            .group_by(&:name)
    keeps = lambda do |name|
      !@member_names.include?(name.to_s) || (hands[name] || []).any? do |d|
        v = d.parameters.requireds[0].name
        find_nodes(d.body, Prism::CallNode) { |n| n.is_a?(Prism::CallNode) && calls.include?(n.name) && n.receiver }.any? do |n|
          a = n.arguments&.arguments&.first
          a.is_a?(Prism::LocalVariableReadNode) && a.name == v
        end
      end
    end
    pairs = @growth_source.b.match?(/\bto_h\b/n)
    names = find_nodes(root) { true }.flat_map do |n|
      case n
      when Prism::AssocNode then made[n.key]
      # `[[C.new(…), v]].to_h`
      when Prism::ArrayNode then pairs && n.elements.size == 2 ? made[n.elements[0]] : []
      when Prism::CallNode
        as = n.arguments&.arguments || []
        calls.include?(n.name) && n.receiver && keeps[n.name] && as.size == (%i[add add?].include?(n.name) ? 1 : 2) ? made[as[0]] : []
      else []
      end
    end
    names.uniq.select { |c| @class_nodes.key?(c) && !class_member_names(@class_nodes[c]).include?("hash") }
  end

  # クラス c の、このファイルで定義した祖先
  def ancestors_of(c)
    out = []
    while (c = @class_parents[c]) && !out.include?(c)
      out << c
    end
    out
  end

  # 意味論の ClassMember.mutates
  def writes_ivars?(c)
    class_member_names(@class_nodes[c]).any? { _1.match?(/\w=\z/) } ||
      class_body(@class_nodes[c]).grep(Prism::DefNode).any? { |d| d.receiver.nil? && d.name != :initialize && ivar_write_inside?(d) }
  end

  def self_or_proc?(n)
    case n
    when Prism::SelfNode, Prism::LambdaNode then true
    when Prism::BlockArgumentNode then !n.expression.nil? && !n.expression.is_a?(Prism::SymbolNode)
    when Prism::CallNode
      own = @member_names.include?(n.name.to_s)
      return own || %i[proc lambda method].include?(n.name) || (n.block.is_a?(Prism::BlockNode) && @all_defs.any? { _1.name == n.name }) if n.receiver.nil?

      n.block.is_a?(Prism::BlockNode) && (own || n.name == :new)
    else false
    end
  end

  # `K = C.new` の C の initialize が K を読むか。まだ代入していない K を読んだときの NameError のメッセージを、意味論は CRuby と違う形にする
  def made_constant?(root, c, d)
    names = find_nodes(d, Prism::ConstantReadNode) { _1.is_a?(Prism::ConstantReadNode) }.map(&:name)
    !find_nodes(root, Prism::ConstantWriteNode) { |n| n.is_a?(Prism::ConstantWriteNode) && names.include?(n.name) && n.value.is_a?(Prism::CallNode) && n.value.name == :new && n.value.receiver.is_a?(Prism::ConstantReadNode) && n.value.receiver.name.to_s == c }.empty?
  end

  # オブジェクトが同じものかを尋ねるプログラムか。`==` は、片方が self か、`x = C.new(…)` の x だとわかるものだけ
  def object_identity?(root)
    made = find_nodes(root, Prism::LocalVariableWriteNode) { |n| n.is_a?(Prism::LocalVariableWriteNode) && n.value.is_a?(Prism::CallNode) && n.value.name == :new && n.value.receiver.is_a?(Prism::ConstantReadNode) && @class_nodes.key?(n.value.receiver.name.to_s) }.map(&:name)
    object = ->(n) { n.is_a?(Prism::SelfNode) || (n.is_a?(Prism::LocalVariableReadNode) && made.include?(n.name)) }
    !find_nodes(root, Prism::CallNode) do |n|
      next false unless n.is_a?(Prism::CallNode) && n.receiver
      next true if n.name == :equal?

      %i[== !=].include?(n.name) && (object[n.receiver] || object[n.arguments&.arguments&.first])
    end.empty?
  end

  # 数のリテラルを含む計算か（`1 * i * 2 + 0`）。値は、ふつうオブジェクトでない（そうでなくても、対象外で止まるだけ）
  def arithmetic?(node) = node[:t] == "binop" && [node[:lhs], node[:rhs]].any? { %w[int float].include?(_1[:t]) || arithmetic?(_1) }

  # `==` で要素か印を探す組み込みのメソッド
  SEARCHES = %w[include? member? index find_index rindex count].freeze

  # 読んだプログラムで、値オブジェクトのクラスのオブジェクトを `==` で比べうるか（docs/decisions/2026-12-27-object-identity.md）。
  # `==` などの両辺・`include?` などの引数・`catch` の印になりうる式を逆向きにたどって、`C.new` に着くかを見る
  def compares_objects?(program)
    return false if @class_nodes.empty? || @heap_identity

    seeds = lambda do |n|
      case n
      in { t: "binop" | "op_call", op: "==" | "!=", lhs:, rhs: } then [lhs, rhs].any? { NestedEq.scalar?(_1) || arithmetic?(_1) } ? [] : [lhs, rhs]
      in { t: "send", name:, args: [x, *] } if SEARCHES.include?(name) then [x]
      in { t: "call_block", name: "%catch", args: [x, *] } then [x[:name] == "%conv" ? x[:args][1] : x]
      in { t: "send", recv:, name: "===" | "<=>" | "eql?" => name, args: [x] } unless @class_methods.include?(name) then [recv, x]
      else []
      end
    end
    StringFlow.new(program, mutators: [], asks: [], fresh: [], added: ->(top) { FreshStrings.added?(top) }, seeds:) { false }.made_objects?
  end

  # 例外 `errors` のメッセージをプログラムが値として読みうるか（読まなければ、ユーザーのクラスのオブジェクトの表示を決めなくてよい）
  def exc_message_read?(root, errors = %i[FrozenError RuntimeError StandardError Exception], own_inspect: false, masked: true)
    # Object.new の書き換えが足すクラスの `inspect`（元の文面にはない）と、いつも同じ文字列を返す `inspect` は、呼ばれなくても結果が変わらない
    added = find_nodes(root, Prism::ClassNode) { _1.is_a?(Prism::ClassNode) && _1.name == :Object__sr_new }.flat_map { |c| find_nodes(c, Prism::DefNode) { _1.is_a?(Prism::DefNode) } }
    return true unless own_inspect || find_nodes(root, Prism::DefNode) { |n| n.is_a?(Prism::DefNode) && n.name == :inspect && !fixed_string?(n) && added.none? { _1.equal?(n) } }.empty?
    ok = find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && EXC_NO_MESSAGE.include?(_1.name) }.map(&:receiver)
    # アドレスを決まった文字に替えてから読む `e.message.sub(/0x\h+/, "X")`
    ok += find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && address_masked?(_1) }.map { _1.receiver.receiver } if masked
    ok = ok.compact.to_set(&:__id__)
    return true if find_nodes(root, Prism::GlobalVariableReadNode) { _1.is_a?(Prism::GlobalVariableReadNode) && _1.name == :$! }.any? { !ok.include?(_1.__id__) }

    clauses = find_nodes(root, Prism::RescueNode) { _1.is_a?(Prism::RescueNode) && _1.reference }
    return false if clauses.empty?
    return true unless clauses.all? { _1.reference.is_a?(Prism::LocalVariableTargetNode) }

    reads = ->(node) { nodes_of(node).select { |r| r.is_a?(Prism::LocalVariableReadNode) && !ok.include?(r.__id__) } }
    inside = Set.new
    caught = clauses.any? do |c|
      own = reads[c.statements].select { _1.name == c.reference.name }
      inside.merge(own.map(&:__id__))
      catches?(c, errors) && own.any?
    end
    # ブロックの引数の同じ名前は、別の変数
    find_nodes(root, Prism::BlockNode) { _1.is_a?(Prism::BlockNode) && _1.parameters.is_a?(Prism::BlockParametersNode) }.each do |b|
      given = nodes_of(b.parameters).grep(Prism::RequiredParameterNode).map(&:name) - nodes_of(b).grep(Prism::RescueNode).filter_map { _1.reference&.name }
      inside.merge(reads[b].select { given.include?(_1.name) }.map(&:__id__)) if given.any?
    end
    # 節の外で読む同じ名前の変数は、捕まえた例外かもしれない
    names = clauses.select { catches?(_1, errors) }.map { _1.reference.name }
    caught || reads[root].any? { names.include?(_1.name) && !inside.include?(_1.__id__) }
  end

  # `errors`（FrozenError なら、その祖先まで）を捕まえうる節か。組み込みの、ほかの例外クラスだけを書いた節は捕まえない
  def catches?(clause, errors)
    clause.exceptions.empty? || clause.exceptions.any? do |c|
      !c.is_a?(Prism::ConstantReadNode) || !EXC_CLASSES.include?(c.name.to_s) || errors.include?(c.name)
    end
  end

  # `x.message.sub(/0x\h+/, "X")`・`gsub`
  def address_masked?(call)
    m, (re, to) = call.receiver, call.arguments&.arguments
    %i[sub gsub].include?(call.name) && m.is_a?(Prism::CallNode) && m.name == :message && m.arguments.nil? && re.is_a?(Prism::RegularExpressionNode) &&
      ["0x\\h+", "0x[0-9a-f]+", "0x[0-9a-f]*", "0x[0-9a-fA-F]+"].include?(re.unescaped) && to.is_a?(Prism::StringNode)
  end

  # パターンマッチの例外のメッセージを値として読まないファイルか。読まなければ、オブジェクトの番地を決まった文字列にしてよい
  def pattern_quiet?(root)
    return false if @class_names.empty? || find_nodes(root, Prism::CaseMatchNode, Prism::MatchRequiredNode) { true }.empty?

    # `p` と同じ表示は、ASCII でない文字を返す自作の inspect で止まる
    return false if @growth_source.b.match?(/[^\x00-\x7f]|\\[ux\d]/n) && @growth_source.match?(/\binspect\b/)

    !exc_message_read?(root, %i[NoMatchingPatternKeyError NoMatchingPatternError StandardError Exception], own_inspect: true)
  end

  # 引数がなく、本体が文字列のリテラル1つだけの def か
  def fixed_string?(d) = d.parameters.nil? && d.body.is_a?(Prism::StatementsNode) && d.body.body.size == 1 && d.body.body[0].is_a?(Prism::StringNode)

  # 書き換えの前の文面が `name` を定義しうるか。Method の代わりのクラス（source_rewrite_methods.rb）が定義する
  # `frozen?` は、意味論の答え（いつも偽）と同じ
  def user_defines?(name) = !@growth_source.include?(".method(") || @growth_source.b.match?(/(?:def|alias|define_method|attr\w*|alias_method)\b[^\n]*#{Regexp.escape(name)}/)

  # `x.freeze`・`x.frozen?`（クラスの中ではレシーバなしも）
  def freeze_call(node)
    name = node.name.to_s
    raise Unsupported, "#{name} with arguments or a block (#{loc(node)})" if node.arguments || node.block
    raise Unsupported, "#{name} in a program that defines it (#{loc(node)})" if (@singleton_names.include?(name) || @all_defs.any? { _1.name.to_s == name }) && user_defines?(name)
    if node.receiver.is_a?(Prism::StringNode) && name == "freeze"
      return expr(node.receiver) unless @freeze_literals
      text = expr(node.receiver)
      return conv_call("%fstr", text) if @asks_same && text[:t] == "str"
      recv = { t: "send", recv: text, name: "%str_new", args: [] }
    elsif node.receiver
      recv = expr(node.receiver)
    else
      raise Unsupported, "#{name} without a receiver outside a class (#{loc(node)})" unless @ctx && @ctx[:members] && !@ctx[:sfuncs]
      recv = { t: "self" }
    end
    # MatchData は凍結の印を持てないので、何も凍結しないプログラムでだけ答える
    asks = @foreign || node.receiver.nil? || node.receiver.is_a?(Prism::SelfNode) || !@growth_source.b.match?(/match|=~|\$~/) || @growth_source.include?("freeze") ? "%frozen?" : "%frozen?md"
    asks = "%frozen?re" if asks == "%frozen?" && !@foreign && code_source.match?(%r{/|%r}) && !@growth_source.b.match?(/Regexp|freeze|dup|clone|marshal/i)
    conv = name == "frozen?" ? asks : (@freeze_quiet ? "%freeze_q" : "%freeze")
    return conv_call("%freeze_class", recv, { t: @freeze_quiet ? "false" : "true" }) if name == "freeze" && class_freeze?

    { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: conv }, recv] }
  end

  # 凍結したクラスを後で変えうる書き方がファイルにないか（変えると FrozenError）。はじめの `freeze` より後にクラス・モジュール・メソッドの
  # 定義がなく、クラスの変数・クラスの `@x`・実行時の定義もない
  def class_freeze?
    return @class_freeze unless @class_freeze.nil?

    src = @growth_source.b
    @class_freeze = !@foreign && class_frozen?(src) && !src.match?(/@|define_|remove_|undef|alias|const_set|_eval|_exec|extend|include|prepend|attr|module_function|private|public|protected|send|refine|autoload|<<\s*self|dup|clone/n) &&
                    !src.match?(/\b(?:Object|Kernel|BasicObject)\b/n) && late_openings_new?(src)
  end

  # クラスかモジュールの `freeze` がありうるか（`K.freeze`・`self.freeze`・`k = K` の後の `k.freeze`）
  def class_frozen?(src)
    src.match?(/(?<![\w:])[A-Z]\w*(?:::\w+)*\.freeze|self\.freeze|class\.freeze/n) ||
      src.scan(/(?<![\w.@$])([a-z_]\w*)\.freeze/n).flatten.uniq.any? { |v| src.match?(/(?<![\w.@$])#{v} = [A-Z]\w*(?:::\w+)*\s*(?:;|$)/n) }
  end

  # はじめの `freeze` より後で開くクラスとモジュールは、どれも初めて書くもの
  def late_openings_new?(src)
    at = src.index(".freeze") || 0
    src[at..].scan(/\b(?:class|module)\s+([\w:]+)/n).flatten.all? { |c| src.scan(/(?<!\w)#{c}(?!\w)/n).size == src[at..].scan(/(?<!\w)#{c}(?!\w)/n).size && !(Object.const_defined?(c) rescue true) }
  end

  # FREEZE_GUARD のブロックつきの呼び出しの受け手を包む（入れ子の深い式でもスタックを使わないように、手で積んで調べる）
  # そのメソッドを持つクラス（Array・Hash・Set の全部、Array だけ、Hash だけ、Array と Set）の印。持たないクラスの受け手では、凍結を調べない
  def freeze_mark(name)
    case name
    when "uniq!", "sort!", "sort_by!" then "%thawed_array"
    when "transform_values!", "transform_keys!", "merge!", "update" then "%thawed_hash"
    when "map!", "collect!" then "%thawed_list"
    else "%thawed"
    end
  end

  def freeze_guard(out)
    stack = [out]
    until stack.empty?
      j = stack.pop
      next stack.concat(j) if j.is_a?(Array)
      next unless j.is_a?(Hash)
      if FREEZE_GUARD.include?(j[:name]) && %w[send_block send_proc].include?(j[:t])
        unless json_tags(j[:args]).all? { %w[int str sym nil true false bool var const range float].include?(_1) }
          raise Unsupported, "#{j[:name]} with a block and computed arguments in a program with freeze"
        end
        # 引数を取らないメソッドに引数を渡すと、CRuby は凍結より先に引数の数の例外を出す（sort_by! などの本体も、同じ例外を出す）
        next stack.concat(j.values) if FREEZE_GUARD_ENUM.include?(j[:name]) && json_tags(j[:args]).any?
        if j[:name] == "transform_keys!" && (j[:args].size > 1 || j[:args].any? { %w[int str sym nil true false bool range float].include?(_1[:t]) })
          next stack.concat(j.values)
        end
        j[:recv] = { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: freeze_mark(j[:name]) }, j[:recv]] }
      elsif FREEZE_GUARD_ENUM.include?(j[:name]) && j[:t] == "send"
        raise Unsupported, "#{j[:name]} without a block in a program with freeze"
      end
      stack.concat(j.values)
    end
  end

  # --- 正規表現の `$~`（docs/decisions/2026-12-13-regexp.md） ---
  #
  # Ruby の `$~`（最後に当たった MatchData）はメソッドの呼び出しごとの値で、ブロックはそれを書いたメソッドのものを共有する。
  # そこで、`$~`・`$1`・`$&` などを読むメソッドの本体（とトップレベル）では、隠れたローカル変数 `$~` に持つ: 本体の最初に
  # `$~ = nil` を置き、`a =~ b` を `($~ = a.%tilde(b)) ? $~.begin(0) : nil`、`a.match(...)` を `$~ = a.%match_md(...)` に読む。
  # `$~` を書く組み込みのメソッドはほかにもある（sub・gsub・scan・split・index など）ので、そのスコープではそれらの名前の
  # 呼び出しを読まない（ユーザーのクラスのメソッドも含めて、名前で断る）。ただしブロックのない sub・gsub・sub!・gsub!・scan は
  # `$~` に残すものを求める形に読む（re_last_call）。Proc の本体はとらえる変数の解析が `$~` を知らないので、
  # そのスコープの Proc の中の `=~`・`match`・`$~` も読まない。`$~` を読まないスコープの `a =~ b` も同じ形に読む（`$~` は使われない）。
  # `~re`（`$_` と照合する）も `$~` を書く（spinelean の Ruby は `$_` を読み書きしないので nil を書く）
  RE_SETTERS = %w[sub gsub sub! gsub! scan split index rindex slice slice! partition rpartition start_with? ===
                  byteindex byterindex grep grep_v slice_before slice_after ~].freeze
  # 引数を `===` で比べるもの（引数のないブロックの形は `$~` を書かない）
  RE_SETTERS_WITH_ARG = %w[any? all? none? one?].freeze

  # node の中（メソッド・クラス・モジュールの定義の中を除く）で `$~`・`$1`・`$&` などを読むか
  def re_reads?(node)
    return false if node.nil?
    return false if node.is_a?(Prism::DefNode) || node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)
    return true if node.is_a?(Prism::NumberedReferenceReadNode) || node.is_a?(Prism::BackReferenceReadNode)
    return true if (node.is_a?(Prism::GlobalVariableReadNode) || node.is_a?(Prism::GlobalVariableWriteNode)) && node.name == :$~

    node.compact_child_nodes.any? { re_reads?(_1) }
  end

  def with_re_scope(v)
    saved = @re_scope
    @re_scope = v
    yield
  ensure
    @re_scope = saved
  end

  def last_match_init(b) = { t: "seq", first: { t: "assign", name: "$~", value: { t: "nil" } }, second: b }

  # トップレベルの最初の文の前に `$~ = nil`（gvar_init と同じ位置）
  def top_last_match_init(out)
    i = out.index { _1[:t] == "expr" }
    return out unless i

    out[i] = { t: "expr", e: last_match_init(out[i][:e]) }
    out
  end

  def last_match_read(node)
    raise Unsupported, "#{node.slice} inside a proc (#{loc(node)})" if @in_proc
    { t: "var", name: "$~" }
  end

  # 引数が Regexp のときだけ `$~` を書くもの。1つ目の引数（start_with? はどの引数も）が Regexp になりえなければ読む（docs/decisions/2026-12-24-last-match.md）
  RE_SETTERS_BY_ARG = %w[split index rindex slice slice! partition rpartition start_with? byteindex byterindex].freeze

  # `$~` を読むスコープでは、`$~` を書くほかの組み込みのメソッドの名前の呼び出しを読まない
  def re_setter_check(node)
    return unless @re_scope && node.receiver
    args = node.arguments&.arguments || []
    return re_index_check(node, args) if %i[[] []=].include?(node.name)
    return if RE_SETTERS_BY_ARG.include?(node.name.to_s) && (node.name == :start_with? ? args : args.first(1)).none? { |a| @re_values.maybe?(a) }
    return if node.name == :=== && !@re_values.maybe?(node.receiver)
    # ブロックのない grep は `$~` を書かない
    return if %i[grep grep_v].include?(node.name) && node.block.nil?
    return unless RE_SETTERS.include?(node.name.to_s) || (RE_SETTERS_WITH_ARG.include?(node.name.to_s) && node.arguments)

    raise Unsupported, "#{node.name} in a method that reads $~ or $1 (it also sets $~) (#{loc(node)})"
  end

  # `s[re]`・`s[re] = v`・`s[re] += v` は `$~` を書く。添字が Regexp かもしれなければ読まない（書き換えは source_rewrite_last_match.rb）
  def re_index_check(node, args)
    return if node.receiver.is_a?(Prism::GlobalVariableReadNode) && node.receiver.name == :$~ # `$~[k]`
    return unless @re_scope && args.any? && @re_values.maybe?(args.first.is_a?(Prism::SplatNode) ? args.first.expression : args.first)

    raise Unsupported, "an index that may be a Regexp in a method that reads $~ or $1 (it also sets $~) (#{loc(node)})"
  end

  # `$~` を読むスコープの、ブロックのない `s.sub(p, t)`・`gsub`・`sub!`・`gsub!`・`s.scan(p)`（docs/decisions/2026-12-13-regexp-lookaround.md）。
  # 受け手と（リテラル・変数でない）引数を一度ずつ隠れた変数に入れ、`$~` に残す MatchData を内部のメソッド（`%sub_md` など）で
  # 求めてから、もとの呼び出しをする:
  #   (%rs<i> = s; %ra<i>_0 = p; %ra<i>_1 = t; $~ = %rs<i>.%sub_md(%ra<i>_0, %ra<i>_1); %rs<i>.sub(%ra<i>_0, %ra<i>_1))
  # 内部のメソッドは、もとの呼び出しが例外になりうるもの（置き換えが String でない・`\k<…>` が例外になる）を意味論の対象外にする
  # `index`・`rindex` は、最初の引数が正規表現のリテラルのものだけ（Array の `index` は `$~` を書かないので、受け手が
  # String とわかるものに絞る。docs/decisions/2026-12-14-regexp-inline-options.md）
  RE_LAST_ARITY = { "sub" => [2], "gsub" => [2], "sub!" => [2], "gsub!" => [2], "scan" => [1],
                    "index" => [1, 2], "rindex" => [1, 2] }.freeze
  RE_LAST_LITERAL_ONLY = %w[index rindex].freeze

  def re_last_call?(node)
    args = node.arguments&.arguments || []
    @re_scope && node.receiver && !node.block && !node.safe_navigation? &&
      RE_LAST_ARITY.fetch(node.name.to_s, []).include?(args.size) &&
      (!RE_LAST_LITERAL_ONLY.include?(node.name.to_s) || RegexpValues.regexp?(args.first))
  end

  def re_last_call(node)
    raise Unsupported, "#{node.name} inside a proc in a method that reads $~ (#{loc(node)})" if @in_proc
    i = @safe_count
    @safe_count += 1
    name = node.name.to_s
    recv = "%rs#{i}"
    # 副作用のない引数（リテラル・変数）はそのまま書く。隠れた変数に入れると、FreshStrings が String のリテラルを
    # 書き換えできる String にしてしまう
    vars = call_args(node).each_with_index.filter_map { |a, k| ["%ra#{i}_#{k}", a] unless re_pure_arg?(a) }
    args = call_args(node).each_with_index.map { |a, k| re_pure_arg?(a) ? a : { t: "var", name: "%ra#{i}_#{k}" } }
    # 文字列のパターンは、`$~` を後で読まなければ書き換える（harness/source_rewrite_last_match.rb）
    @proc_passed ||= :send if SourceRewrite::LastMatchPass.string_pattern?(node)
    md_name = { "sub" => "%sub_md", "sub!" => "%sub_md", "gsub" => "%gsub_md", "gsub!" => "%gsub_md", "scan" => "%scan_md",
                "index" => "%index_md", "rindex" => "%rindex_md" }[name]
    r = expr(node.receiver)
    # 受け手も、変数なら隠れた変数に移さない（書き換えできる String を別の変数に移すと `sub!` などが読めない）
    recv_e = re_pure_arg?(r) ? r : { t: "var", name: recv }
    steps = (re_pure_arg?(r) ? [] : [{ t: "assign", name: recv, value: r }]) +
            vars.map { |v, a| { t: "assign", name: v, value: a } } +
            [{ t: "assign", name: "$~", value: { t: "send", recv: recv_e, name: md_name, args: } },
             { t: "send", recv: recv_e, name:, args: }]
    steps.reverse.reduce { |acc, e| { t: "seq", first: e, second: acc } }
  end

  # `$~` を読むスコープの、ブロックつきの `s.gsub(re) { |x| ... }`・`sub`・`gsub!`・`sub!`・`scan`（docs/decisions/2026-12-22-string-block-more.md）。
  # CRuby はブロックを呼ぶ前にその回の MatchData を `$~` に入れ、終わると最後に当たったところ（当たらなければ nil）を入れる。
  # MatchData を1つ目の引数に渡す内部のメソッド（`%gsub_blk` など）を呼び、ブロックの最初で `$~` に入れる:
  #   (%rs<i> = s; %rm<i> = %rs<i>.%gsub_md(re, ""); %rv<i> = %rs<i>.%gsub_blk(re) { |%bm, x| $~ = %bm; ... }; $~ = %rm<i>; %rv<i>)
  # ブロックの中でほかに `$~` を書くものと、ブロックを抜ける `break` は読まない（終わったあとの `$~` が違う。Spinel は最後の値を入れ直さない）。
  # パターンが Regexp でなければ、`%gsub_md` が意味論の対象外にする
  RE_LAST_BLOCK = { "sub" => "%sub_blk", "gsub" => "%gsub_blk", "sub!" => "%sub_blk!", "gsub!" => "%gsub_blk!", "scan" => "%scan_blk" }.freeze

  def re_last_block?(node)
    @re_scope && node.receiver && node.block.is_a?(Prism::BlockNode) && !node.safe_navigation? && !class_receiver?(node.receiver) &&
      RE_LAST_BLOCK.key?(node.name.to_s) && node.arguments&.arguments&.size == 1 && !@class_methods.include?(node.name.to_s)
  end

  def re_last_block(node)
    name = node.name.to_s
    raise Unsupported, "#{name} inside a proc in a method that reads $~ (#{loc(node)})" if @in_proc
    bad = find_nodes(node.block) { |n| re_sets?(n) || n.is_a?(Prism::BreakNode) }.first
    raise Unsupported, "#{bad.slice} in the block of #{name} in a method that reads $~ (#{loc(bad)})" if bad

    i = @safe_count
    @safe_count += 1
    r = expr(node.receiver)
    a = call_args(node).first
    # `scan` のブロックは受け手を書き換えられるので、`$~` は、終わった後に scan の値（受け手自身）から探し直す。
    # パターンの変数は、ブロックが代入しうるので隠れた変数に移す
    scan = name == "scan"
    recv, pat = [[r, "%rs#{i}"], [a, "%ra#{i}_0"]].map.with_index do |(e, v), k|
      re_pure_arg?(e) && !(scan && k == 1 && e[:t] == "var") ? e : { t: "var", name: v }
    end
    b = block(node.block, discard: scan)
    blk_name = RE_LAST_BLOCK[name]
    # 引数が2つ以上の `scan` のブロックは、組を1つずつ受け取る
    blk_name = "%scan_blks" if scan && b[:params].size > 1
    set = { t: "assign", name: "$~", value: { t: "var", name: "%bm" } }
    md = { t: "assign", name: "%rm#{i}",
           value: { t: "send", recv: scan ? { t: "var", name: "%rv#{i}" } : recv, name: "%#{name.delete("!")}_md", args: scan ? [pat] : [pat, { t: "str", v: "" }] } }
    run = { t: "assign", name: "%rv#{i}",
            value: { t: "send_block", recv:, name: blk_name, args: [pat], params: ["%bm"] + b[:params], locals: ["%bm"] + b[:locals],
                     body: { t: "seq", first: set, second: b[:body] } } }
    steps = [[r, recv], [a, pat]].filter_map { |e, v| { t: "assign", name: v[:name], value: e } unless e.equal?(v) } +
            (scan ? [run, md] : [md, run]) + [{ t: "assign", name: "$~", value: { t: "var", name: "%rm#{i}" } }, { t: "var", name: "%rv#{i}" }]
    steps.reverse.reduce { |acc, e| { t: "seq", first: e, second: acc } }
  end

  # `$~` を書く式か（`=~`・`match`・正規表現の `when` と、RE_SETTERS のメソッド）
  def re_sets?(n)
    return true if n.is_a?(Prism::MatchWriteNode) || n.is_a?(Prism::CaseNode) || n.is_a?(Prism::CaseMatchNode) ||
                   n.is_a?(Prism::MatchPredicateNode) || n.is_a?(Prism::MatchRequiredNode)

    n.is_a?(Prism::CallNode) && (%i[=~ !~ match].include?(n.name) || RE_SETTERS.include?(n.name.to_s) ||
      (RE_SETTERS_WITH_ARG.include?(n.name.to_s) && !n.arguments.nil?))
  end

  def re_pure_arg?(e)
    %w[str int nil sym var].include?(e[:t]) || (e[:t] == "send" && e[:name] == "%regexp" && e[:recv][:t] == "str")
  end

  # Hash リテラル（docs/decisions/2026-12-01-hash.md）。並びの先頭は既定値の nil、その後にキーと値を交互に
  # （`{k => v}` だけ。`**h` と、`{k:}` のような値の省略は読まない。Symbol のキー `{a: 1}` も読む）。
  # 括弧のない `f(x, "k" => v)`（KeywordHashNode）も、Hash を引数にとる組み込みのメソッドではこの形に読む
  def hash_lit(node)
    pairs = node.elements.flat_map do |e|
      raise Unsupported, "hash element #{e.class} (#{loc(e)})" unless e.is_a?(Prism::AssocNode) && !e.value.nil? && !e.value.is_a?(Prism::ImplicitNode)
      [expr(e.key), expr(e.value)]
    end
    # `hash`・`eql?` を定義したクラスのあるプログラムでは、キーがそのオブジェクトかもしれない（リテラルのキーは違う）
    return conv_call("%hash_lit", *pairs) if @own_key && !node.elements.all? { |e| literal_key?(e.key) }
    { t: "hash", elems: [{ t: "nil" }] + pairs }
  end

  def literal_key?(n)
    [Prism::SymbolNode, Prism::StringNode, Prism::IntegerNode, Prism::FloatNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode].any? { n.is_a?(_1) }
  end

  # `/(?<x>…)/ =~ s`（docs/decisions/2026-12-13-regexp-more.md）: `$~ = re.%tilde(s)` のあと、名前ごとに
  # `x = $~ ? $~[:x] : nil`、値は `$~ ? $~.begin(0) : nil`（CRuby は当たらなければ名前の変数を nil にする）
  def match_write(node)
    call = node.call
    raise Unsupported, "=~ inside a proc in a method that reads $~ (#{loc(node)})" if @in_proc && @re_scope
    md = { t: "var", name: "$~" }
    set = { t: "assign", name: "$~", value: { t: "send", recv: expr(call.receiver), name: "%tilde", args: call_args(call) } }
    sets = node.targets.map do |t|
      name = t.name.to_s
      { t: cell?(name, t.depth) ? "cassign" : "assign", name:,
        value: { t: "if", cond: md, then: { t: "send", recv: md, name: "[]", args: [{ t: "sym", v: name }] }, else: { t: "nil" } } }
    end
    pos = { t: "if", cond: md, then: { t: "send", recv: md, name: "begin", args: [{ t: "int", v: "0" }] }, else: { t: "nil" } }
    ([set] + sets + [pos]).reverse.reduce { |acc, e| { t: "seq", first: e, second: acc } }
  end

  # `a =~ b`・`a !~ b`
  def tilde_call(node, args)
    raise Unsupported, "#{node.name} inside a proc in a method that reads $~ (#{loc(node)})" if @in_proc && @re_scope
    raise Unsupported, "#{node.name} with #{args.size} arguments (#{loc(node)})" unless args.size == 1

    recv = expr(node.receiver)
    # `nil =~ x` は `$~` を変えない（NilClass#=~）。`$~` を読むスコープで、受け手がリテラルでなければ、nil かを先に見る
    maybe_nil = @re_scope && !RegexpValues.regexp?(node.receiver) && [Prism::StringNode, Prism::InterpolatedStringNode, Prism::SymbolNode].none? { node.receiver.is_a?(_1) }
    held = recv if maybe_nil && recv[:t] == "var"
    if maybe_nil && held.nil?
      held = { t: "var", name: "%rs#{@safe_count}" }
      set = { t: "assign", name: held[:name], value: recv }
      recv = held
      @safe_count += 1
    end
    md = { t: "assign", name: "$~", value: { t: "send", recv:, name: "%tilde", args: args } }
    pos = { t: "if", cond: md, then: { t: "send", recv: { t: "var", name: "$~" }, name: "begin", args: [{ t: "int", v: "0" }] }, else: { t: "nil" } }
    pos = missing_tilde(md) if @implicit && @all_defs.any? { _1.name == :method_missing }
    if maybe_nil
      none = re_pure_arg?(args[0]) ? { t: "nil" } : { t: "seq", first: args[0], second: { t: "nil" } }
      pos = { t: "if", cond: { t: "is_a", recv: held, class: "NilClass" }, then: none, else: pos }
      pos = { t: "seq", first: set, second: pos } if set
    end
    node.name == :!~ ? { t: "not", arg: pos } : pos
  end

  # 受け手が `method_missing` を持てば、`=~` の値はそれが返した値になる。そのとき `$~` は変わらないので、`$~` を見るファイルでは読まない
  def missing_tilde(md)
    raise Unsupported, "$~ beside method_missing" if @growth_source.b.match?(/\$[~&`'+1-9]|last_match/n)

    v = { t: "var", name: "%tilde" }
    pos = { t: "send", recv: v, name: "begin", args: [{ t: "int", v: "0" }] }
    { t: "seq", first: { t: "assign", name: "%tilde", value: md[:value] }, second: { t: "if", cond: { t: "is_a", recv: v, class: "MatchData" }, then: pos, else: v } }
  end

  # 正規表現のリテラル `/.../imx` は、中身の文字列の内部のメソッド `%regexp(オプション)`。オプションは i・m・x・u。式展開がなければ、
  # 一度だけ作る `o` は付けても同じ
  def regexp_lit(node)
    src = regexp_text(node, node.unescaped)
    regexp_of({ t: "str", v: src }, { t: "int", v: regexp_flag_bits(node).to_s })
  end

  # docs/decisions/2026-12-07-alias-gvar.md: グローバル変数 `$g` は、隠れた定数 `$g`（Ruby の定数の名前にならない）に入れた
  # 要素1つの配列の 0 番目に読み替える（`$g` → `$g[0]`、`$g = v` → `$g[0] = v`）。配列は最初のトップレベルの文の前に
  # `[nil]` で作る（代入の前の `$g` は nil）。定数を最初の文の中で作るのは、トップレベルの文とソースの行の対応を変えないため。
  # トップレベルの文が def・class だけなら、どのメソッドも呼ばれないので作らなくてよい。
  # Ruby があらかじめ定める名前（`$stdout`・`$0`・`$~` など。読むこの Ruby の global_variables）は読まない
  def gvar_init(root, out)
    # `$~` は読み替えない（ローカル変数 `$~`。docs/decisions/2026-12-13-regexp.md）
    names = find_nodes(root) { _1.class.name.start_with?("Prism::GlobalVariable") && !%i[$~ $! $*].include?(_1.name) }.map { _1.name.to_s }.uniq
    names |= ["$!"] if @exc_full
    names |= @class_ivars
    init = names.map { { t: "const_set", name: _1, value: { t: "array", elems: [{ t: "nil" }] } } }
    init << conv_call("%ascii_utf8") if ascii_utf8?
    # CRuby では `[].join`・`nil.to_s` などの空の String は US-ASCII
    init << conv_call("%ascii_any") if @growth_source.include?("append_as_bytes") && @growth_source.b.match?(/\bjoin\b|to_s|inspect|to_sym|\bname\b.*<<|String\(/n)
    init << { t: "const_set", name: "ARGV", value: { t: "array", elems: [] } } if @uses_argv
    init << { t: "const_set", name: "STDIN", value: { t: "array", elems: [] } } if @uses_stdin
    init << { t: "const_set", name: "ENV", value: { t: "hash", elems: [{ t: "nil" }] } } if @uses_env
    init << { t: "const_set", name: "$%zone", value: { t: "int", v: "0" } } if @uses_zone
    init << { t: "const_set", name: "$%random", value: { t: "array", elems: [] } } if @uses_random
    init << { t: "const_set", name: "$%clock", value: { t: "array", elems: [] } } if @uses_clock
    init << { t: "const_set", name: "$%ruby", value: { t: "array", elems: [] } } if @uses_ruby
    init << { t: "const_set", name: "$%address", value: { t: "array", elems: [] } } if @uses_address
    # docs/decisions/2026-12-18-catch-throw-method.md: いま動いている catch のタグの配列
    init << { t: "const_set", name: "$%catch", value: { t: "array", elems: [] } } if @uses_catch
    return out if init.empty?

    i = out.index { _1[:t] == "expr" }
    return out unless i

    out[i] = { t: "expr", e: (init + [out[i][:e]]).reverse.reduce { |acc, e| { t: "seq", first: e, second: acc } } }
    out
  end

  # `ARGV`・`::ARGV`・`Object::ARGV` と、同じ配列の `$*` の参照か
  def argv?(node)
    case node
    when Prism::ConstantReadNode then node.name == :ARGV
    when Prism::ConstantPathNode
      node.name == :ARGV && (node.parent.nil? || (node.parent.is_a?(Prism::ConstantReadNode) && node.parent.name == :Object))
    when Prism::GlobalVariableReadNode then node.name == :$*
    end
  end

  def gvar_name(node)
    name = node.name.to_s
    raise Unsupported, "predefined global variable #{name} (#{loc(node)})" if global_variables.include?(name.to_sym)

    name
  end

  def gvar_read(node) = { t: "send", recv: { t: "const", name: gvar_name(node) }, name: "[]", args: [{ t: "int", v: "0" }] }

  def gvar_write(node, value) = { t: "send", recv: { t: "const", name: gvar_name(node) }, name: "[]=", args: [{ t: "int", v: "0" }, value] }

  # プログラムの中の定数への代入の名前
  # 代入している定数の名前。modules: false なら、モジュールの本体で代入した定数（モジュールの定数。`module_const_names`）を除く。
  # トップレベルの同じ名前の参照は組み込みの定数（RUBY_ENGINE など）を指しうるので、参照を読むときは除いた方を使う（2026-12-05）
  def const_writes(node, modules: true)
    return [] if node.nil?
    # プログラム全体なら、ノードの並びから探す
    return find_nodes(node, Prism::ConstantWriteNode) { _1.is_a?(Prism::ConstantWriteNode) }.map { _1.name.to_s } if node.equal?(@pass_root) && (modules || find_nodes(node, Prism::ModuleNode) { _1.is_a?(Prism::ModuleNode) }.empty?)
    return [] if !modules && node.is_a?(Prism::ModuleNode)
    own = node.is_a?(Prism::ConstantWriteNode) ? [node.name.to_s] : []
    own + node.compact_child_nodes.flat_map { |c| const_writes(c, modules:) }
  end

  # --- Proc にとらえられる変数の解析（docs/decisions/2026-11-30-proc.md） ---
  #
  # スコープ（トップレベル・def・ブロック・lambda）の並び `scopes` をたどり、ローカル変数の参照・代入（Prism の depth で
  # どのスコープの変数かわかる）が、その変数のスコープと参照の間に Proc を作るブロックをはさむなら、その変数を
  # 「とらえられる変数」（@cells）にし、間の Proc のとらえる変数（@captures）に足す。

  def proc_call?(node)
    name = node.name.to_s
    (node.receiver.nil? && PROC_KERNEL.include?(name)) ||
      (node.receiver.is_a?(Prism::ConstantReadNode) && node.receiver.name == :Proc && name == "new") ||
      @blk_methods.include?(name) || chunk_enum?(node) || lazy_block_op?(node) || exec_call?(node) ||
      # このファイルのクラスも同じ名前のメソッドを持つとき。dual_block が、受け手しだいで Proc にして渡す
      (node.receiver && @class_methods.include?(name) && (PASS_LATER.include?(name) || PASS_IGNORED.include?(name)))
  end

  # docs/decisions/2026-12-15-enumerator-lazy.md: Enumerator::Lazy を返す呼び出しか（`x.lazy` と、その段に段を足すもの）。
  # 意味論の Lazy は内部の配列の Enumerator なので、段の並びは、その場で回す呼び出し（LAZY_FORCE）のレシーバのときだけ読む
  def lazy_stage?(node)
    return false unless node.is_a?(Prism::CallNode) && node.receiver && !node.safe_navigation?

    name = node.name.to_s
    if name == "lazy"
      return node.arguments.nil? && node.block.nil? && !class_receiver?(node.receiver) && !@class_methods.include?("lazy")
    end
    return false unless lazy_stage?(unparen(node.receiver))

    if LAZY_BLOCK_OPS.key?(name)
      node.arguments.nil? && (node.block.is_a?(Prism::BlockNode) ||
        (node.block.is_a?(Prism::BlockArgumentNode) && node.block.expression.is_a?(Prism::SymbolNode)))
    elsif LAZY_ARG_OPS.include?(name)
      node.block.nil? && node.arguments && node.arguments.arguments.size == 1 &&
        !node.arguments.arguments[0].is_a?(Prism::SplatNode) && !keyword_args?(node)
    elsif (max = LAZY_OPT_BLOCK_OPS[name])
      n = node.arguments&.arguments&.size || 0
      (node.block.nil? || node.block.is_a?(Prism::BlockNode)) && !keyword_args?(node) &&
        (n == max || (name == "with_index" && n.zero?)) &&
        !(node.arguments&.arguments || []).any? { |a| a.is_a?(Prism::SplatNode) }
    else
      LAZY_PLAIN_OPS.include?(name) && node.arguments.nil? && node.block.nil?
    end
  end

  # ブロックを Proc にして覚える Lazy の段か
  def lazy_block_op?(node)
    lazy_stage?(node) && node.block.is_a?(Prism::BlockNode)
  end

  # Lazy の段を `[前の段, :段の名前, 引数].%lazy_e` に読む（`lazy` そのものは `[x, nil, nil].%lazy_e`）。ブロックは Proc にする。
  # Proc の本体の break と return は読まない（CRuby では LocalJumpError、Spinel はコンパイルを拒む）
  def lazy_stage_call(node)
    name = node.name.to_s
    elems =
      if name == "lazy"
        [expr(node.receiver), { t: "nil" }, { t: "nil" }]
      else
        @lazy_forced[unparen(node.receiver)] = true
        recv = expr(node.receiver)
        if (op = LAZY_BLOCK_OPS[name])
          # `&:sym` は lambda にする（値を2つ受ける段では CRuby が引数の多すぎる呼び出しにするので、意味論が対象外にする）
          sym = node.block.is_a?(Prism::BlockArgumentNode)
          blk = sym ? sym_block(node) : node.block
          [recv, { t: "sym", v: op }, proc_lit(blk, sym, pred: true)]
        elsif LAZY_OPT_BLOCK_OPS.key?(name)
          pr = node.block ? proc_lit(node.block, false, pred: true) : { t: "nil" }
          if name == "uniq"
            [recv, { t: "sym", v: name }, pr]
          else
            arg = name == "each_with_index" ? { t: "int", v: "0" } : (call_args(node)[0] || { t: "nil" })
            op = name == "each_with_index" ? "with_index" : name
            [recv, { t: "sym", v: op }, { t: "array", elems: [arg, pr] }]
          end
        elsif LAZY_ARG_OPS.include?(name)
          [recv, { t: "sym", v: name }, call_args(node)[0]]
        else
          [recv, { t: "sym", v: name }, { t: "nil" }]
        end
      end
    { t: "send", recv: { t: "array", elems: }, name: "%lazy_e", args: [] }
  end

  # Lazy の段をレシーバにした呼び出しを調べる（その場で回すものだけ。`force` は `to_a` と同じ）
  def lazy_force_check(node)
    name = node.name.to_s
    raise Unsupported, "#{name} on an Enumerator::Lazy (#{loc(node)})" unless LAZY_FORCE.include?(name)
    raise Unsupported, "eager with arguments or a block (#{loc(node)})" if name == "eager" && (node.arguments || node.block)
    raise Unsupported, "#{name} on an Enumerator::Lazy without a block (#{loc(node)})" if LAZY_FORCE_BLOCK.include?(name) && node.block.nil?
    raise Unsupported, "find_index on an Enumerator::Lazy without a block or a value (#{loc(node)})" if
      name == "find_index" && node.block.nil? && node.arguments.nil?
    raise Unsupported, "each_with_index or find_index after take(0) (#{loc(node)})" if lazy_take_lost?(node)
  end

  # CRuby 4.0.4 の `take(0)` は、後ろに each_with_index か find_index があると効かず、元の値がそのまま出てくる。
  # 意味論の Lazy は空にするので、その前の take の引数が正の整数リテラルのときだけ読む
  def lazy_take_lost?(node)
    counted = false
    while node.is_a?(Prism::CallNode) && node.name != :lazy
      counted ||= %i[each_with_index find_index].include?(node.name)
      n = node.arguments&.arguments&.first
      return true if counted && node.name == :take && !(n.is_a?(Prism::IntegerNode) && n.value.positive?)

      node = unparen(node.receiver)
    end
    false
  end

  # `x.min_by(n).to_a`・`x.max_by(n).to_a`（docs/decisions/2026-12-15-enumerator-lazy.md）
  def by_n_to_a?(node)
    r = unparen(node.receiver)
    node.name == :to_a && node.arguments.nil? && node.block.nil? && !node.safe_navigation? &&
      r.is_a?(Prism::CallNode) && r.receiver && !r.safe_navigation? && %i[min_by max_by].include?(r.name) &&
      r.block.nil? && r.arguments && r.arguments.arguments.size == 1 && !r.arguments.arguments[0].is_a?(Prism::SplatNode) &&
      !keyword_args?(r) && !class_receiver?(r.receiver) && !@class_methods.include?(r.name.to_s)
  end

  # `x.min_by(n).to_a` を `[x, n, nil].%by_n_to_a`（max_by は `[x, n, :max_by]`）に読む。CRuby の `to_a` は Enumerator を回してブロックの値（nil）を比べた結果を捨てる
  # ので、値は `x` の要素を集めたもの（n の検査は min_by(n) と同じ）。キーの等しい要素の順が決まらない比べ方を意味論でたどらない
  def by_n_to_a_call(node)
    r = unparen(node.receiver)
    tag = r.name == :max_by ? { t: "sym", v: "max_by" } : { t: "nil" }
    { t: "send", recv: { t: "array", elems: [expr(r.receiver), call_args(r)[0], tag] }, name: "%by_n_to_a", args: [] }
  end

  # docs/decisions/2026-12-03-chunk-each.md: `.to_a` をすぐにつけない `x.chunk { |e| ... }`・`chunk_while`・`slice_when`。
  # CRuby はブロックを Proc にして覚えた Enumerator を返すので、ブロックを Proc にして内部のメソッド `x.%chunk_e(pr)` に渡す
  def chunk_enum?(node)
    node.is_a?(Prism::CallNode) && SLICE_WHEN.include?(node.name.to_s) && node.receiver && node.arguments.nil? &&
      node.block.is_a?(Prism::BlockNode) && !node.safe_navigation? && !@slice_to_a.key?(node) &&
      !@class_methods.include?(node.name.to_s)
  end

  def analyze(node, scopes)
    case node
    when nil then nil
    when Prism::DefNode, Prism::ClassNode
      node.compact_child_nodes.each { |c| analyze(c, [[node, false]]) }
    when Prism::LambdaNode
      node.compact_child_nodes.each { |c| analyze(c, scopes + [[node, true]]) }
    when Prism::CallNode
      # `x.chunk { ... }.to_a` の chunk は Proc にしない（読み替え）
      @slice_to_a[unparen(node.receiver)] = true if slice_when_to_a?(node)
      ([node.receiver, node.arguments]).each { |c| analyze(c, scopes) }
      if node.block.is_a?(Prism::BlockNode)
        node.block.compact_child_nodes.each { |c| analyze(c, scopes + [[node.block, proc_call?(node)]]) }
      else
        analyze(node.block, scopes)
      end
    when Prism::BlockNode
      # `super { ... }` のブロック（ほかの呼び出しのブロックは上で読む）。`&blk` を受け取る名前なら super_call が Proc にする
      in_def = scopes[0][0]
      is_proc = in_def.is_a?(Prism::DefNode) && @blk_methods.include?(in_def.name.to_s)
      node.compact_child_nodes.each { |c| analyze(c, scopes + [[node, is_proc]]) }
    when Prism::LocalVariableReadNode, Prism::LocalVariableWriteNode, Prism::LocalVariableTargetNode,
         Prism::LocalVariableOperatorWriteNode, Prism::LocalVariableAndWriteNode, Prism::LocalVariableOrWriteNode
      owner = scopes.size - 1 - node.depth
      raise Unsupported, "variable depth (#{loc(node)})" if owner.negative?
      procs = scopes[(owner + 1)..].select { |_, is_proc| is_proc }.map(&:first)
      unless procs.empty?
        (@cells[scopes[owner][0]] ||= []) << node.name.to_s
        procs.each { |pr| (@captures[pr] ||= []) << node.name.to_s }
      end
      node.compact_child_nodes.each { |c| analyze(c, scopes) }
    else
      node.compact_child_nodes.each { |c| analyze(c, scopes) }
    end
  end

  # いまのスコープから depth だけ外のスコープの変数 name が、とらえられる変数か
  def cell?(name, depth)
    owner = @scopes[@scopes.size - 1 - depth]
    (@cells[owner] || []).include?(name)
  end

  def with_scope(node, reset: false)
    saved = @scopes
    @scopes = reset ? [node] : @scopes + [node]
    yield
  ensure
    @scopes = saved
  end

  def with_flags(in_proc: @in_proc, in_blk_method: @in_blk_method)
    saved = [@in_proc, @in_blk_method]
    @in_proc = in_proc
    @in_blk_method = in_blk_method
    yield
  ensure
    @in_proc, @in_blk_method = saved
  end

  # def の JSON（`&blk` の引数 `block` を足した）
  def def_json(node)
    ps, blk, rest = def_params(node.parameters)
    ret_ok = !@ctx&.dig(:init)
    # 既定引数も本体と同じ `$~` のスコープで読む（`$~` を書く呼び出し・パターンを、本体が `$~` を読むなら断る）
    defaults = with_re_scope(re_reads?(node.body)) { with_scope(node, reset: true) { default_exprs(node.parameters) } }
    b = with_re_scope(re_reads?(node.body)) do
      with_scope(node, reset: true) do
        with_init(!ret_ok) do
          # initialize の本体の値は使わない（new の値は作ったオブジェクト。多重代入を最後に書ける）
          with_flags(in_proc: false, in_blk_method: !blk.nil?) { with_ret(ret_ok) { with_jump(nil) { body(node.body, discard: !ret_ok) } } }
        end
      end
    end
    b = last_match_init(b) if re_reads?(node.body)
    defaults, b = self_defaults(node, ps, defaults, b) unless ret_ok
    b = hash_mix(b) if @calls_hash && json_convs(b).include?("%hash")
    h = { t: "def", name: node.name.to_s, params: ps, body: b }
    h[:block] = blk if blk
    h[:defaults] = defaults unless defaults.empty?
    h[:rest] = rest if rest
    h
  end

  # `initialize(n = base * 2)` のように self を読む既定値。意味論の `new` は、既定値を計算するときにまだオブジェクトを持たない。
  # 引数が省かれたら Ruby に書けない名前の Symbol を渡し、本体の頭で計算する。後の既定値も、順番が変わらないように同じにする
  # （docs/decisions/2026-12-24-value-ops.md）
  def self_defaults(node, ps, defaults, body)
    i = defaults.index { |d| JSON.generate(d, max_nesting: 0).match?(/"t":"(?:self|ivar|ivar_set)"/) }
    names = node.parameters&.optionals.to_a.map { _1.name.to_s }
    return [defaults, body] if i.nil? || names.size != defaults.size || !(names - ps).empty? || names.any? { (@cells[node] || []).include?(_1.to_sym) }

    unset = { t: "sym", v: "%unset" }
    sets = names.zip(defaults).drop(i).map do |name, value|
      v = { t: "var", name: }
      { t: "if", cond: { t: "is_a", recv: v, class: "Symbol" },
        then: { t: "if", cond: { t: "binop", op: "==", lhs: v, rhs: unset }, then: { t: "assign", name:, value: }, else: { t: "nil" } }, else: { t: "nil" } }
    end
    [defaults.take(i) + sets.map { unset }, sets.reverse.reduce(body) { |b, a| { t: "seq", first: a, second: b } }]
  end

  # `x.hash` を書いた本体の計算（`x.hash ^ y.hash`・`31 * h + y.hash` など）。`hash` の値から計算した値も「何から計算したか」で持つので、
  # 二項演算を `%hash_mix` に読む（両辺がふつうの値なら、ふつうの演算と同じ）
  HASH_MIX_OPS = %w[+ - * / % ^ & | >> **].freeze

  def hash_mix(j)
    case j
    when Array then j.map { hash_mix(_1) }
    when Hash
      j = j.transform_values { hash_mix(_1) }
      if %w[binop op_call].include?(j[:t]) && HASH_MIX_OPS.include?(j[:op])
        conv_call("%hash_mix", { t: "str", v: j[:op] }, j[:lhs], j[:rhs])
      elsif j[:t] == "send" && HASH_MIX_OPS.include?(j[:name]) && j[:args].size == 1
        conv_call("%hash_mix", { t: "str", v: j[:name] }, j[:recv], j[:args][0])
      else j
      end
    else j
    end
  end

  # 式の中の `%conv` の種類
  def json_convs(j)
    case j
    when Hash then (j[:name] == "%conv" ? [j[:args][0][:v]] : []) + j.values.flat_map { json_convs(_1) }
    when Array then j.flat_map { json_convs(_1) }
    else []
    end
  end

  # 既定引数の式。必須の引数の後ろに並ぶものだけ（`def f(a = 1, b)` の形は params が断る）
  def default_exprs(node)
    return [] if node.nil?
    node.optionals.map do |o|
      d = with_flags(in_proc: true) { with_ret(false) { with_jump(nil) { expr(o.value) } } }
      bad = json_tags(d) & DEFAULT_FORBIDDEN
      raise Unsupported, "default argument with #{bad.first} (#{loc(o)})" unless bad.empty?
      d
    end
  end

  def json_tags(j)
    case j
    when Hash then [j[:t]].compact + j.values.flat_map { |v| json_tags(v) }
    when Array then j.flat_map { |v| json_tags(v) }
    else []
    end
  end

  # メソッドの引数: 必須の引数と、`&blk`（名前つきだけ）
  # def の引数: 必須と既定引数の名前・`&blk`・可変長引数 `*r`（docs/decisions/2026-12-16-rest-setter.md。名前のない `*` と、
  # `*r` の後ろの必須の引数は読まない）
  def def_params(node)
    return [[], nil, nil] if node.nil?
    blk = node.block
    raise Unsupported, "anonymous block parameter (#{loc(node)})" if blk && blk.name.nil?
    rest = node.rest
    raise Unsupported, "anonymous rest parameter (#{loc(node)})" if rest.is_a?(Prism::RestParameterNode) && rest.name.nil?
    raise Unsupported, "rest parameter #{rest.class} (#{loc(node)})" if rest && !rest.is_a?(Prism::RestParameterNode)
    [params(node, allow_block: true, allow_optional: true, allow_rest: true), blk&.name&.to_s, rest&.name&.to_s]
  end

  def uncalled?(name)
    @named ||= find_nodes(@pass_root, Prism::CallNode, Prism::SymbolNode) { _1.is_a?(Prism::CallNode) || _1.is_a?(Prism::SymbolNode) }.to_h { |n| [n.is_a?(Prism::CallNode) ? n.name : n.unescaped.to_sym, true] }
    !@named.key?(name)
  end

  def top(node)
    case node
    when Prism::DefNode
      raise Unsupported, "def with receiver (#{loc(node)})" if node.receiver
      @in_nonmain_top = @nonmain_tops.include?(top_def_name(node))
      begin
        def_json(node)
      rescue Unsupported
        # 書き換えが足した関数は、だれも呼ばなければ、定義してもしなくても同じ（docs/decisions/2026-12-25-range-walk.md）
        raise unless @rewritten && node.name.start_with?(SourceRewrite::PREFIX) && uncalled?(node.name)
        []
      ensure
        @in_nonmain_top = false
      end
    when Prism::ClassNode then class_node(node)
    when Prism::ModuleNode then module_node(node)
    when Prism::ConstantWriteNode
      return { t: "expr", e: stmt(node, true) } unless record_call?(node.value)
      struct_class(node.name.to_s, node.value, struct_block_body(node.value), node)
    else
      # トップレベルの文の値は使わない（多重代入をこの位置に書ける）
      { t: "expr", e: stmt(node, true) }
    end
  end

  # --- レシーバなしの呼び出しの行き先（docs/decisions/2026-12-04-receiverless-calls.md） ---
  #
  # Ruby は、レシーバなしの呼び出し `f(...)` のメソッドを self のクラスから順に探す。トップレベルの def は Object の private
  # メソッドなので、self のクラス（とその祖先のうち Object より手前のもの）が同じ名前のメソッドを持てばそちらが呼ばれ、
  # トップレベルの def を実行する前なら Kernel のメソッドが呼ばれる。意味論はトップレベルのメソッドをただの関数として扱うので、
  # 食い違う形は読まない。

  # トップレベルの def の名前。Object・Kernel・main がすでに持つ名前（`puts`・`print`・`format`・`raise`・`loop`・`to_s`・
  # `hash`・`is_a?` など）と、Ruby が値に暗黙に問い合わせる名前（TOP_RESERVED）は読まない。そういう名前のメソッドを定義すると、
  # 定義の前の呼び出しが Kernel のメソッドになったり（CRuby は def を実行した時点で定義する）、main の `to_s` のように別のメソッドが
  # 先に見つかったり、組み込みのクラスの値の挙動（`a, b = 5` の `to_ary` など）が変わったりする。
  # 意味論の runTop も同じ名前（Eval.lean の topReservedNames。tables-check が照合する）の def を意味論の対象外にする。
  # ここで断るのは、読むときに場所つきで知らせるため（docs/decisions/2026-12-04-top-def-names.md）
  def top_def_name(node)
    name = node.name.to_s
    raise Unsupported, "method name #{name} (#{loc(node)})" unless METHOD_NAME.match?(name)
    if TOP_RESERVED.include?(name) || CoreMethods::OBJECT.include?(name)
      raise Unsupported, "top-level method name #{name} (#{loc(node)})"
    end
    name
  end

  # クラス・モジュール・Struct の本体と、開いた組み込みのクラスの本体の def の名前。レシーバなしで書くと組み込みとして読む名前
  # （`block_given?`・`proc { }`・`lambda { }`）は、定義しても本体の中の呼び出しがそちらにならないので、定義させない
  # （attr_reader・attr_accessor の名前は class_member、Struct・Data のメンバーは struct_member_list が同じく断る）
  def member_def_name(node, also: [], setter: false)
    name = node.name.to_s
    raise Unsupported, "method name #{name} (#{loc(node)})" unless METHOD_NAME.match?(name) || also.include?(name) || (setter && SETTER_NAME.match?(name))
    raise Unsupported, "method name #{name} (read as the builtin without a receiver) (#{loc(node)})" if SYNTAX_METHOD_NAMES.include?(name)
    name
  end

  # `def ==(o)` をメソッドとして読むとき（read_first）に、名前の並びに `==` を足す
  def own_eq_name(*names) = @read_own_eq ? ["==", *names] : names

  # ノードの下の、レシーバなしの呼び出しの名前
  def fcall_names(nodes)
    nodes.flat_map { |n| find_nodes(n, Prism::CallNode) { |c| c.is_a?(Prism::CallNode) && c.receiver.nil? } }.map { |c| c.name.to_s }.uniq
  end

  # 後に書いたトップレベルの def を、変数のように書いて（`f`）呼ぶところ（CRuby は NameError、意味論は NoMethodError にする）と、
  # ブロックを付けて（`f { … }`）呼ぶところ（意味論の例外の文は、名前が `f&` になる）。EarlyNamePass が例外を起こす式にする（def が動いたかを見る `$__sr_def_f ? f : raise(…)` の中は、もう分かれている）
  def early_names(stmts)
    out = {}.compare_by_identity
    # 名前が `f&` になるのは文だけなので、例外を受け取らないファイルでは変わらない
    caught = nil
    firsts = stmts.each_with_index.filter_map { |s, i| [s.name, i] if s.is_a?(Prism::DefNode) && s.receiver.nil? }.reverse.to_h
    stmts.first(firsts.values.max || 0).each_with_index do |s, i|
      early_calls(s) do |n|
        next unless (firsts[n.name] || 0) > i

        caught = stmts.any? { |x| find_nodes(x) { |c| c.is_a?(Prism::RescueNode) || c.is_a?(Prism::RescueModifierNode) }.any? } if caught.nil? && !n.variable_call?
        out[n] = true if n.variable_call? ? !hidden_early?(n, stmts, firsts) : caught
      end
    end
    # 書き換えた後の文面では、EarlyNamePass が def が動いたかを見る条件を付けている（メソッドの定義を足しただけの文面には、まだない）
    SourceRewrite::EarlyNamePass.inside(stmts).each_key { |n| out[n] = true } unless @rewritten && !@filled
    out
  end

  # `Fiber.new { f }` の f で、起きた例外が NameError か NoMethodError かが見えないか。def より前の resume を全部、例外を変数に
  # 受け取らない `begin … rescue NameError` で囲んでいるとき。`f` の書き方が変わると、Fiber の中の呼び出しとして読めなくなる
  def hidden_early?(n, stmts, firsts)
    before = stmts.first(firsts[n.name]).reject { |s| s.is_a?(Prism::ClassNode) && s.name.start_with?("Fiber") }
    calls = before.flat_map { |s| find_nodes(s) { |c| c.is_a?(Prism::CallNode) && %i[resume transfer].include?(c.name) } }
    guarded = before.flat_map { |s| find_nodes(s) { |c| c.is_a?(Prism::BeginNode) && quiet_rescue?(c.rescue_clause) } }.flat_map { |b| find_nodes(b.statements) { true } }
    fibers = before.flat_map { |s| find_nodes(s) { |c| c.is_a?(Prism::CallNode) && c.name == :new && c.receiver.is_a?(Prism::ConstantReadNode) && c.receiver.name == :Fiber } }
    calls.any? && calls.all? { |c| guarded.any? { _1.equal?(c) } } && fibers.any? { |f| find_nodes(f) { _1.equal?(n) }.any? }
  end

  def quiet_rescue?(r)
    r && r.reference.nil? && r.subsequent.nil? && (r.exceptions.empty? || r.exceptions.map(&:slice) == ["NameError"]) && !find_nodes(r) { |g| g.is_a?(Prism::GlobalVariableReadNode) && g.name == :$! }.any?
  end

  def early_calls(n, &)
    return if [Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::DefinedNode].any? { n.is_a?(_1) }
    return if n.is_a?(Prism::IfNode) && n.predicate.is_a?(Prism::GlobalVariableReadNode) && n.predicate.name.start_with?("$__sr_def_")

    yield n if n.is_a?(Prism::CallNode) && (n.variable_call? || n.receiver.nil? && n.block)
    n.compact_child_nodes.each { early_calls(_1, &) }
  end

  # self が main でないところから（直接か、ほかのトップレベルのメソッドを通して）レシーバなしで呼ばれうるトップレベルのメソッド。
  # self が main でないところは、クラス・モジュールの本体と、Struct.new・Data.define のブロックの中の def
  # （ブロックと Proc の self は書いた場所の self なので、書いた場所で数える）
  def nonmain_top_methods(stmts)
    inner = stmts.flat_map do |n|
      case n
      when Prism::DefNode then []
      when Prism::ClassNode, Prism::ModuleNode then [n]
      else find_nodes(n, Prism::DefNode) { |d| d.is_a?(Prism::DefNode) }
      end
    end
    # `instance_exec` で self が替わりうるブロックは、トップレベルとトップレベルのメソッドにも書ける
    inner += stmts.flat_map { |n| find_nodes(n, Prism::BlockNode, Prism::LambdaNode) { _1.is_a?(Prism::BlockNode) || _1.is_a?(Prism::LambdaNode) } } if @exec_used
    reach = fcall_names(inner) & @top_methods
    loop do
      more = (fcall_names(stmts.grep(Prism::DefNode).select { |d| reach.include?(d.name.to_s) }) & @top_methods) - reach
      return reach if more.empty?
      reach |= more
    end
  end

  # このファイルで self になりうる組み込みのクラス・モジュール（CoreMethods::SELF_CLASSES のキー）: 開いた Integer・Float・String、
  # Struct・Data のクラス（本体の def の中の self）、Enumerable・Comparable を include したクラス、モジュール自身（モジュールの関数と
  # 本体の定数の式の self は Module のインスタンス）
  def builtin_self_classes(stmts)
    names = stmts.grep(Prism::ClassNode).filter_map { |c| c.constant_path.name.to_s rescue nil } & OPEN_CLASSES.keys
    names << "Struct" if @struct_defs.values.any? { |call, _| struct_new_call?(call) }
    names << "Data" if @struct_defs.values.any? { |call, _| data_define_call?(call) }
    bodies = stmts.grep(Prism::ClassNode).map { |c| c.body.is_a?(Prism::StatementsNode) ? c.body.body : [] } +
             @struct_defs.values.map { |_, body| body }
    incs = bodies.flat_map { |b| body_includes(b) }
    names << "Enumerable" if incs.include?("Enumerable")
    names << "Comparable" if incs.include?("Comparable")
    names << "Module" unless @module_defs.empty?
    names
  end

  # self が main でないかもしれないところ（クラス・モジュールの本体の中と、そこから呼ばれうるトップレベルのメソッドの中）で、
  # self のクラスが `name` という自前のメソッドを持ちうるなら、その持ち主（知らせる文面に使う）。持ち主になりうるのは、
  # このファイルのクラス・モジュール・Struct のメンバーとモジュールの関数、このファイルで self になりうる組み込みのクラスのメソッド
  # （どのクラスのオブジェクトが self になるかは追わない。広めに断る）
  def nonmain_owner(name)
    return nil unless @ctx || @in_nonmain_top
    if @class_methods.include?(name) then "a class or a module in this file"
    elsif @module_defs.keys.any? { |m| module_function_names(m).include?(name) } then "a module in this file"
    elsif @exec_used && @in_nonmain_top && @top_methods.include?(name) && SourceRewrite::BUILTIN[name.to_sym] then "a builtin object that instance_exec makes self"
    elsif (k = @self_classes.find { |c| CoreMethods::SELF_CLASSES.fetch(c).include?(name) }) then k
    # クラスの関数と本体の文、そこから呼ばれうるトップレベルのメソッドの self は、クラス
    elsif (@ctx ? @ctx[:mod] : @class_selves) && CoreMethods::SELF_CLASSES.fetch("Module").include?(name) then "Module"
    end
  end

  # レシーバなしの呼び出し `name(...)` を、トップレベルのメソッド `name` の呼び出しとして読んでよいかを確かめる
  def top_call_check(name, node)
    return if @exec_top.key?(node)
    owner = nonmain_owner(name) or return
    raise Unsupported, "call of the top-level method #{name} where self may have its own #{name} (#{owner}) (#{loc(node)})"
  end

  # レシーバなしの呼び出し `name(...)` を、Kernel の組み込み（`puts`・`format`・`loop`・`proc` など。意味論では構文か内部の
  # メソッド）として読んでよいかを確かめる。クラスの中でそのクラス（と祖先）のメンバーをレシーバなしで呼ぶ形は、これより前に
  # `self.name(...)` として読んでいるので、ここで断るのは、ほかのクラス（self がそのインスタンスかもしれない子のクラスなど）が
  # 同じ名前のメンバーを持つ場合
  def kernel_call_check(name, node)
    owner = nonmain_owner(name) or return
    raise Unsupported, "call of the builtin #{name} where self may have its own #{name} (#{owner}) (#{loc(node)})"
  end

  # クラス・モジュールの本体の文の並び（何を書けるかは class_member・module_node などが決める）
  def class_body(node)
    case node.body
    when nil then []
    when Prism::StatementsNode then class_statements(node, node.body.body)
    else raise Unsupported, "class body #{node.body.class} (#{loc(node)})"
    end
  end

  # `default=` を定義する形（def・attr_accessor・Struct のメンバー・`:default=` を渡す define_method や alias_method）か
  def default_setter?(node)
    case node
    when Prism::DefNode then node.name == :default=
    when Prism::SymbolNode then node.unescaped == "default="
    when Prism::CallNode
      %i[attr attr_writer attr_accessor new].include?(node.name) &&
        (node.arguments&.arguments || []).any? { (_1.is_a?(Prism::SymbolNode) || _1.is_a?(Prism::StringNode)) && _1.unescaped == "default" }
    else false
    end
  end

  def class_member_names(node)
    class_body(node).flat_map do |n|
      case n
      # `def self.f` はクラスの関数で、インスタンスのメソッドではない
      when Prism::DefNode then n.receiver ? [] : [n.name.to_s]
      # include したモジュールのメソッド
      when Prism::CallNode
        next body_includes([n]).flat_map { |m| module_method_names(m) } if n.name == :include
        names = ATTRS.include?(n.name) ? reader_names(n) : []
        case n.name
        when :attr_reader then names
        when :attr_writer then names.map { |x| "#{x}=" }
        when :attr_accessor then names + names.map { |x| "#{x}=" }
        else []
        end
      else []
      end
    end
  end

  def reader_names(node)
    (node.arguments&.arguments || []).map do |a|
      raise Unsupported, "attr_reader argument #{a.class} (#{loc(a)})" unless a.is_a?(Prism::SymbolNode)
      a.unescaped
    end
  end

  # class C ... end（docs/decisions/2026-11-30-value-object.md）。入れ子と、同じクラスを開き直す形は入れない
  def class_node(node)
    raise Unsupported, "class path #{node.constant_path.class} (#{loc(node)})" unless node.constant_path.is_a?(Prism::ConstantReadNode)
    name = node.constant_path.name.to_s
    if OPEN_CLASSES.key?(name)
      raise Unsupported, "superclass of a reopened #{name} (#{loc(node)})" if node.superclass
      return open_class_node(node, name)
    end
    # 組み込みのクラスや定数を開き直さない（意味論の reservedClassNames より広く、実行中の Ruby の定数で見る）
    raise Unsupported, "class #{name} reopens a builtin constant (#{loc(node)})" if CoreMethods::CONSTANTS.include?(name) && !library_class?(node)
    return reopened_class(name, node) if @stages[name]&.reopened?(node) && @defined_classes.include?(name)
    raise Unsupported, "class #{name} defined twice (#{loc(node)})" if @defined_classes.include?(name)
    # 継承。すぐ上のクラスは、このファイルで前に定義したクラスか、例外クラス（組み込みか、このファイルで定義したもの）
    parent = nil
    raise Unsupported, "class #{name} has the name of a module (#{loc(node)})" if @module_defs.key?(name)
    # `class C < Struct.new(:a, ...)`（`class C < Data.define(:a, ...)`）
    return struct_class(name, node.superclass, class_body(node), node) if record_call?(node.superclass)
    if node.superclass
      raise Unsupported, "superclass #{node.superclass.class} (#{loc(node)})" unless node.superclass.is_a?(Prism::ConstantReadNode)
      parent = node.superclass.name.to_s
      raise Unsupported, "superclass #{parent} made by Struct.new (#{loc(node)})" if @struct_defs.key?(parent)
      if exc_class_name?(parent)
        raise Unsupported, "body of the exception class #{name} (only an empty body) (#{loc(node)})" unless class_body(node).empty?
        @defined_classes << name
        return { t: "class", name:, members: [], parent: }
      end
      unless @defined_classes.include?(parent)
        raise Unsupported, "superclass #{parent} (only a class defined earlier in this file, or an exception class) (#{loc(node)})"
      end
    end
    @defined_classes << name
    names = inherited_member_names(name)
    # 開き直すクラス（ast_class_body.rb の stages_init）は、この `class` の文に書いた分だけを読む
    body_nodes = @stages[name] ? @stages[name].bodies[0] : class_body(node)
    incs = own_includes(name, parent, guard_list { read_includes(body_nodes) })
    # docs/decisions/2026-12-13-class-consts-functions.md: 本体の定数 `K = e`（クラスの定義の後に `C::K = e` として読む）と、
    # クラスの関数 `def self.f`（`C.f`）。引数のない `private` は、この後の def を self 以外のレシーバで呼ばないことだけを確かめる
    funcs = class_function_names(name)
    # 継承・extend した関数を含めて、関数を読むのは fn_jsons、本体の途中で動くコードのあるクラスを区切って読むのは split_class
    # （ast_class_body.rb。docs/decisions/2026-12-23-class-hooks.md）
    consts = []
    defined_funcs = []
    split = class_runs_code?(name, body_nodes) || staged?(name)
    @mod = name
    begin
      body_nodes.each { |n| guard { class_function_check(n, name, defined_funcs) } if n.is_a?(Prism::DefNode) && n.receiver }
      read_member = lambda do |n|
        # 意味論の Enumerator は、受け手の each を、yield だけを受け取る形で呼ぶ。`&b` のままだと、b が nil の呼び出しになる
        if @rewritten && name.start_with?("Enumerator#{SourceRewrite::PREFIX}") && n.is_a?(Prism::DefNode) && n.name == :each && n.parameters&.block
          next { t: "def", name: "each", params: [], body: { t: "send", recv: { t: "nil" }, name: "%oom:an Enumerator of a method that keeps its block", args: [] } }
        end
        @mod = @node_lex[n] || name
        guard { class_member(n, names, parent, incs) }
      ensure
        @mod = name
      end
      if split
        done = []
        read_const = ->(n) { class_const(n, name, done.dup) }
        body_nodes.each { |n| done << n.name.to_s if n.is_a?(Prism::DefNode) && n.receiver }
        out = split_class(name, node, parent, body_nodes, read_member, read_const)
      else
        members = body_nodes.map do |n|
          next [] if include_call?(n) || extend_call?(n)

          guard do
            if n.is_a?(Prism::ConstantWriteNode)
              consts << class_const(n, name, defined_funcs_before(body_nodes, n))
              next []
            end
            if quiet_statement?(n)
              consts << { t: "expr", e: body_statement_json(name, n, funcs) }
              next []
            end
            next [] if (n.is_a?(Prism::DefNode) && n.receiver) || bare_private?(n)

            read_member.(n)
          end
        end.flatten
        smethods = guard_list { fn_jsons(name, body_nodes) }
      end
    ensure
      @mod = nil
    end
    extends = body_nodes.select { extend_call?(_1) }
    guard { extends.each { |n| extend_check(n) } }
    if incs.include?("Comparable")
      # Comparable を include するクラスは、本体か、include したモジュールか、上のクラスで <=> を定義する
      has_cmp = body_nodes.any? { |n| n.is_a?(Prism::DefNode) && n.name == :<=> } || !inherited_def(parent, :<=>).nil? ||
                incs.any? { |m| module_method_names(m).include?("<=>") }
      raise Unsupported, "include Comparable without def <=> (#{loc(node)})" unless has_cmp
    end
    own_eachs = body_nodes.select { |n| n.is_a?(Prism::DefNode) && n.name == :each && n.receiver.nil? }
    if incs.include?("Enumerable")
      # Enumerable を include するクラスは、本体か、include したモジュールか、上のクラスで引数のない each を定義する
      defs = own_eachs.empty? ? included_eachs(incs) + [inherited_def(parent, :each)].compact : own_eachs
      raise Unsupported, "include Enumerable without def each (#{loc(node)})" if defs.empty?
      defs.each { |d| enum_each_check(d) }
    elsif inherits_enumerable?(parent)
      (own_eachs + included_eachs(incs)).each { |d| enum_each_check(d) }
    end
    return out if split

    members.concat(private_mark)
    members << { t: "writer", name: "%frozen" } if @freeze_heap || @heap_classes.include?(name)
    h = { t: "class", name:, members: }
    h[:parent] = parent if parent
    h[:includes] = incs unless incs.empty?
    h[:smethods] = smethods unless smethods.empty?
    consts.empty? ? h : [h] + consts
  end

  # クラスの本体の定数 `K = e`。e の中で呼べるのは、本体でそれより前に定義したクラスの関数と組み込みのメソッドだけ
  # （Ruby では本体の残りの def がまだないので、このファイルのクラスのオブジェクトを作ったりメソッドを呼んだりしない）
  def class_const(n, name, defined_funcs)
    kname = n.name.to_s
    raise Unsupported, "#{record_label(n.value)} in a class body (#{loc(n)})" if record_call?(n.value)
    if class_body(@class_nodes[name]).grep(Prism::ConstantWriteNode).count { |k| k.name.to_s == kname } > 1
      raise Unsupported, "constant #{kname} assigned twice in class #{name} (#{loc(n)})"
    end
    refuse_shadowing(n)
    check_later_functions(n, @class_nodes[name], defined_funcs)
    @ctx = { members: [], init: false, parent: nil, mname: nil, node: n, sfuncs: defined_funcs.dup, mod: name,
             const_init: true, class_const: true }
    begin
      v = with_flags(in_proc: true) { with_ret(false) { with_jump(nil) { expr(n.value) } } }
    ensure
      @ctx = nil
    end
    user = json_sends(v) & @class_methods
    raise Unsupported, "call of #{user.first} in a constant of a class body (#{loc(n)})" unless user.empty?
    { t: "expr", e: { t: "const_set", name: "#{name}::#{kname}", value: v } }
  end

  # クラスの本体の定数 n が、クラスやモジュールと同じ名前で、本体の中（継承や include で見えるところも）の `M.new`・`M.f`・`rescue M`・`M::K`・
  # `class X < M` が、外側のクラスではなく n の値を指すか。読む側は、これらを名前だけで外側のクラスと読むので断る
  def refuse_shadowing(n)
    kname = n.name.to_s
    core = CoreMethods::CONSTANTS.include?(kname)
    return unless core || @class_nodes.key?(kname) || @module_defs.key?(kname)

    @shadow_reads ||= shadow_reads(@pass_root)
    r = @shadow_reads.fetch(kname, []).find { |use| !(core && use == :path) } or return
    raise Unsupported, "constant #{kname} of a class body that hides a class or module of the same name, read as a class (#{r}, #{loc(n)})"
  end

  # クラスやモジュールの本体の中で、定数をクラスの名前として読むところ。名前ごとの、読み方の並び
  def shadow_reads(root)
    out = Hash.new { |h, k| h[k] = [] }
    own = find_nodes(root, Prism::DefNode) { _1.is_a?(Prism::DefNode) }.to_set(&:name)
    note = ->(e, use) { out[e.name.to_s] |= [use] if e.is_a?(Prism::ConstantReadNode) }
    walk = lambda do |n, inside|
      if inside
        case n
        when Prism::CallNode then note.(n.receiver, :call) if n.name == :new || !Class.method_defined?(n.name) || own.include?(n.name)
        when Prism::RescueNode then n.exceptions.each { |e| note.(e, :rescue) }
        when Prism::ConstantPathNode then note.(n.parent, :path)
        when Prism::ClassNode then note.(n.superclass, :superclass)
        end
      end
      inside ||= n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)
      n.compact_child_nodes.each { |c| walk.(c, inside) }
    end
    walk.(root, false)
    out
  end

  # 式の中の、レシーバつきの呼び出しの名前
  def json_sends(j)
    case j
    when Hash then (j[:t] == "send" ? [j[:name]] : []) + j.values.flat_map { |v| json_sends(v) }
    when Array then j.flat_map { |v| json_sends(v) }
    else []
    end
  end

  # クラスの関数 `def self.f` の形（読むのは ast_class_body.rb の fn_json）
  def class_function_check(n, name, defined_funcs)
    mname = member_def_name(n)
    raise Unsupported, "def with receiver #{n.receiver.class} (#{loc(n)})" unless n.receiver.is_a?(Prism::SelfNode)
    raise Unsupported, "class function #{name}.#{mname} defined twice (#{loc(n)})" if defined_funcs.include?(mname)
    defined_funcs << mname
  end

  # 本体の文 n より前に定義したクラスの関数の名前
  def defined_funcs_before(nodes, n)
    nodes.take_while { !_1.equal?(n) }.select { |d| d.is_a?(Prism::DefNode) && d.receiver }.map { |d| d.name.to_s }
  end

  # `extend M` は、このファイルで前に定義したモジュール1つだけ
  def extend_check(n)
    m = mixin_name(n)
    raise Unsupported, "extend without a single module name (#{loc(n)})" unless m
    raise Unsupported, "extend #{m} (only a module defined earlier in this file) (#{loc(n)})" unless @defined_modules.include?(m)
  end

  # --- module と include（docs/decisions/2026-12-02-data-module.md） ---

  # クラス c か、その上のクラスと、include したモジュールの `def name`（近いほうから）
  def inherited_def(c, name)
    while c && @class_nodes[c]
      body = class_body(@class_nodes[c])
      nodes = [body] + body_includes(body).reverse.filter_map { |m| @module_defs[m] && class_body(@module_defs[m]) }
      found = nodes.filter_map { |ns| ns.reverse.find { |d| d.is_a?(Prism::DefNode) && d.name == name && d.receiver.nil? } }.first
      return found if found

      c = @class_parents[c]
    end
  end

  def included_eachs(incs)
    incs.filter_map { |m| @module_defs[m] && class_body(@module_defs[m]).reverse.find { |d| d.is_a?(Prism::DefNode) && d.name == :each && d.receiver.nil? } }
  end

  # クラス c か、その上のクラスが Enumerable を include しているか
  def inherits_enumerable?(c)
    while c && @class_nodes[c]
      return true if body_includes(class_body(@class_nodes[c])).include?("Enumerable")

      c = @class_parents[c]
    end
    false
  end

  # Enumerable が呼ぶ each は、引数と &blk をとらず、yield に値を2つ以上渡さない
  # （CRuby の Enumerable は、each が yield に渡した値の並びを、メソッドごとに配列にまとめたりまとめなかったりする）
  def enum_each_check(d)
    unless d.parameters.nil?
      raise Unsupported, "each with parameters in a class that includes Enumerable (#{loc(d)})"
    end
    multi = find_nodes(d.body, Prism::YieldNode) { |n| n.is_a?(Prism::YieldNode) && (n.arguments&.arguments || []).size > 1 }
    unless multi.empty?
      raise Unsupported, "yield with two or more values in each of a class that includes Enumerable (yield one array instead) (#{loc(multi.first)})"
    end
  end

  # ノード以下で条件に合うものを集める
  def lambda_node?(n) = n.is_a?(Prism::LambdaNode) || n.is_a?(Prism::CallNode) && n.name == :lambda && n.receiver.nil?

  # メソッドにも lambda にも入っていない、ブロックの中の return。なければ nil
  def top_return(n, block = false)
    return if n.is_a?(Prism::DefNode) || lambda_node?(n) || n.is_a?(Prism::CallNode) && n.name == :define_method
    return n if block && n.is_a?(Prism::ReturnNode)

    n.compact_child_nodes.each { |c| (r = top_return(c, block || n.is_a?(Prism::BlockNode))) and return r }
    nil
  end

  # kinds を渡すときは、ブロックが真を返しうるノードのクラスを全部渡す（渡さなければ、ノードを全部見る）
  def find_nodes(node, *kinds, &)
    return nodes_of(node).select(&) unless node.equal?(@pass_root)

    @all_nodes ||= SourceRewrite::Nodes.new(nodes_of(node))
    (kinds.empty? ? @all_nodes : @all_nodes.of(*kinds)).select(&)
  end

  # node とその下のノード（上から、左から）
  def nodes_of(node)
    out = []
    stack = [node].compact
    while (n = stack.pop)
      out << n
      stack.concat(n.compact_child_nodes.reverse)
    end
    out
  end

  # Range のリテラルしか代入されない変数を読むノード。変数は def ごとに分ける。引数・多重代入・`r += 1` などでも値が入る変数は除く。
  # 代入の前に読めば nil なので、`r % s` のレシーバの種類が Range だと決まるのは、その代入が先に走るときだけ
  # （nil なら `NilClass#%range_mod` がなく意味論の対象外になる）
  def range_only_reads(root)
    scopes = Hash.new { |h, k| h[k] = [] }
    stack = [[root, root]]
    while (n, scope = stack.pop)
      scope = n if n.is_a?(Prism::DefNode)
      scopes[scope] << n if n.respond_to?(:name) && n.class.name.match?(/LocalVariable|Parameter/)
      n.compact_child_nodes.each { stack << [_1, scope] }
    end
    scopes.values.each_with_object(Set.new.compare_by_identity) do |vars, out|
      reads, sets = vars.partition { _1.is_a?(Prism::LocalVariableReadNode) }
      writes, others = sets.partition { |n| n.is_a?(Prism::LocalVariableWriteNode) && (n.value.is_a?(Prism::RangeNode) || range_literal?(n.value)) }
      names = writes.map(&:name) - others.map(&:name)
      out.merge(reads.select { names.include?(_1.name) })
    end
  end

  # `include M` の文か（レシーバなし）
  def include_call?(n)
    n.is_a?(Prism::CallNode) && n.name == :include && n.receiver.nil?
  end

  # 下のクラスが混ぜたモジュールを、上のクラスが後から混ぜると、CRuby では両方に入る。意味論は上のクラスにあれば下のものを数えないので、読まない
  def check_include_order(stmts)
    spaces = stmts.select { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.constant_path.is_a?(Prism::ConstantReadNode) }
    rows = spaces.flat_map do |n|
      calls = n.body.is_a?(Prism::StatementsNode) ? n.body.body.select { include_call?(_1) } : []
      calls.flat_map { |c| (c.arguments&.arguments || []).grep(Prism::ConstantReadNode).map { |m| [n.name, m.name, c] } }
    end
    return if rows.size < 2

    parents = spaces.grep(Prism::ClassNode).filter_map { |c| [c.name, c.superclass.name] if c.superclass.is_a?(Prism::ConstantReadNode) }.to_h
    mixed = Hash.new do |h, m|
      reached = [m]
      reached.each { |x| rows.each { |r| reached << r[1] if r[0] == x && !reached.include?(r[1]) } }
      h[m] = reached
    end
    rows.each do |name, mod, call|
      line = []
      while (name = parents[name]) && !line.include?(name)
        line << name
      end
      before, after = rows.select { line.include?(_1[0]) }.partition { _1[2].location.start_offset < call.location.start_offset }
      late = mixed[mod] - before.flat_map { mixed[_1[1]] }
      again = after.find { |r| mixed[r[1]].intersect?(late) }
      raise Unsupported, "include #{again[1]} into #{again[0]} after its subclass (#{loc(again[2])})" if again
    end
  end

  # 文の並びの中の `include M` のモジュールの名前（読めない形は飛ばす。読むときに知らせる）
  def body_includes(nodes)
    nodes.select { |n| include_call?(n) }.flat_map do |n|
      args = n.arguments&.arguments || []
      args.size == 1 && args[0].is_a?(Prism::ConstantReadNode) ? [args[0].name.to_s] : []
    end
  end

  # モジュール `m` の本体の def の名前
  def module_method_names(m)
    return COMPARABLE_METHODS if m == "Comparable"
    return ENUMERABLE_METHODS if m == "Enumerable"
    node = @module_defs[m]
    return [] unless node
    class_body(node).grep(Prism::DefNode).reject(&:receiver).map { |d| d.name.to_s }
  end

  # モジュール `m` の関数 `def self.f` の名前
  def module_function_names(m)
    node = @module_defs[m]
    return [] unless node
    class_body(node).grep(Prism::DefNode).select { |d| d.receiver.is_a?(Prism::SelfNode) }.map { |d| d.name.to_s }
  end

  # モジュール `m` の本体で代入する定数の名前
  def module_const_names(m)
    node = @module_defs[m]
    return [] unless node
    class_body(node).grep(Prism::ConstantWriteNode).map { |c| c.name.to_s }
  end

  # docs/decisions/2026-12-13-class-consts-functions.md: クラス `c` の本体で代入する定数の名前
  def class_const_names(c)
    node = @class_nodes[c]
    return [] unless node
    class_body(node).grep(Prism::ConstantWriteNode).map { |k| k.name.to_s }
  rescue Unsupported
    []
  end

  # モジュールかクラスの本体で代入する定数の名前
  def scope_const_names(name) = @module_defs.key?(name) ? module_const_names(name) : class_const_names(name)

  # クラス `c` が include したモジュールのうち、定数 name を持つもの（なければ nil）
  def included_const_module(c, name)
    node = @class_nodes[c]
    node && body_includes(class_body(node)).find { |m| module_const_names(m).include?(name) }
  rescue Unsupported
    nil
  end

  # メソッドや本体の文の中の name が、同じ本体の代入より先に動いて、外側の同じ名前の定数を読みうるか
  def outer_const_first?(name, node)
    return false unless @top_const_names.include?(name) || @class_nodes.key?(name) || @module_defs.key?(name) || Object.const_defined?(name)

    nodes = class_body(@module_defs[@mod] || @class_nodes[@mod])
    pos = node.location.start_offset
    here = nodes.index { |n| n.location.start_offset <= pos && pos < n.location.end_offset }
    set = nodes.index { |n| n.is_a?(Prism::ConstantWriteNode) && n.name.to_s == name }
    return false if here.nil? || set.nil? || set <= here
    # 開き直した本体の間で動く、トップレベルの文。外側に同じ名前がなければ、意味論も NameError にする
    between = nodes[here].location.end_offset..nodes[set].location.start_offset
    outside = @class_nodes.key?(name) || @module_defs.key?(name) || Object.const_defined?(name) || find_nodes(@pass_root, Prism::ConstantWriteNode).any? { |n| n.name.to_s == name && nodes.none? { _1.equal?(n) } }
    return true if outside && @pass_root.is_a?(Prism::ProgramNode) && @pass_root.statements.body.any? { |s| between.cover?(s.location.start_offset) && ![Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode].include?(s.class) }

    # 本体の文の中のブロックや lambda は、代入の前にも動きうる
    return true unless nodes[here].is_a?(Prism::DefNode) || nodes[here].is_a?(Prism::ConstantWriteNode)

    nodes[here..set].any? { |n| !n.is_a?(Prism::DefNode) && !find_nodes(n, Prism::CallNode) { |c| c.is_a?(Prism::CallNode) && !(c.receiver.nil? && DECLARATIONS.include?(c.name)) }.empty? }
  end

  # いま読んでいる本体の定数の式の中で、同じ本体の定数 name を代入する前に読むか（Ruby は外側の定数を探す）。
  # メソッドの中は、本体が動き終わってから呼ばれるものとして読む
  def const_read_early?(name, node)
    pos = node.location.start_offset
    nodes = class_body(@module_defs[@mod] || @class_nodes[@mod])
    here = nodes.find { |n| n.location.start_offset <= pos && pos < n.location.end_offset }
    return false unless here.is_a?(Prism::ConstantWriteNode)
    nodes.none? { |n| n.is_a?(Prism::ConstantWriteNode) && n.name.to_s == name && n.location.end_offset <= pos }
  end

  # クラス `c` の関数 `def self.f` の名前
  def class_function_names(c)
    node = @class_nodes[c]
    return [] unless node
    fn_chains(c).keys
  rescue Unsupported
    []
  end

  # クラスの本体の、引数のない `private`（この後の def を private にする）
  def bare_private?(n)
    n.is_a?(Prism::CallNode) && n.name == :private && n.receiver.nil? && n.arguments.nil? && n.block.nil?
  end

  # ファイルの中のクラスで、引数のない `private` の後に定義したインスタンスメソッドの名前
  def private_method_names(stmts)
    stmts.grep(Prism::ClassNode).flat_map do |c|
      body = begin
        class_body(c)
      rescue Unsupported
        []
      end
      priv = false
      body.flat_map do |n|
        priv = true if bare_private?(n)
        next [] unless priv
        next(n.receiver.nil? ? [n.name.to_s] : []) if n.is_a?(Prism::DefNode)
        private_attr_names(n)
      end
    end.uniq
  end

  # 書かなくても private になるメソッド（`initialize` は reinit_send が読む）
  ALWAYS_PRIVATE = %w[initialize_copy initialize_dup initialize_clone respond_to_missing?].freeze

  def private_name?(name) = @private_names.include?(name) || (ALWAYS_PRIVATE.include?(name) && @class_methods.include?(name))

  # `private` の後の `attr_reader :x`・`attr_writer :x`・`attr_accessor :x` が定義する名前（`x`・`x=`。Ruby ではどれも private）
  def private_attr_names(n)
    return [] unless n.is_a?(Prism::CallNode) && n.receiver.nil? && %i[attr_reader attr_writer attr_accessor].include?(n.name)
    syms = (n.arguments&.arguments || []).grep(Prism::SymbolNode).map { |a| a.unescaped }
    syms.flat_map do |x|
      case n.name
      when :attr_reader then [x]
      when :attr_writer then ["#{x}="]
      else [x, "#{x}="]
      end
    end
  end

  # 本体の `include M` を読む。M はこのファイルで前に定義したモジュールで、重ならない。引数は1つ、ブロックなし
  def read_includes(nodes)
    incs = nodes.select { |n| include_call?(n) }.map do |n|
      args = n.arguments&.arguments || []
      unless args.size == 1 && args[0].is_a?(Prism::ConstantReadNode) && n.block.nil?
        raise Unsupported, "include without a single module name (#{loc(n)})"
      end
      m = args[0].name.to_s
      unless @defined_modules.include?(m) || m == "Comparable" || m == "Enumerable"
        raise Unsupported, "include #{m} (only Comparable, Enumerable, or a module defined earlier in this file) (#{loc(n)})"
      end
      m
    end
    raise Unsupported, "including the same module twice (#{loc(nodes.find { |n| include_call?(n) })})" unless incs.uniq.size == incs.size
    incs
  end

  # include するモジュールのうち、上のクラスがまだ include していないもの。上のクラスが持つモジュールを include しても何も変わらない
  # （そのクラスで初めて読んだときに決める。後で上のクラスに足しても、下のクラスのものは残る）
  def own_includes(name, parent, incs)
    kept = (@own_includes[name] ||= {})
    incs.select { |m| kept.fetch(m) { kept[m] = !inherited_include?(parent, m) } }
  end

  def inherited_include?(name, mod)
    return false if name.nil?

    @own_includes.dig(name, mod) || inherited_include?(@class_parents[name], mod)
  end

  # guard のように、読めなければ知らせて空の並びにする
  def guard_list
    return yield unless @problems
    begin
      yield
    rescue Unsupported => e
      @problems << e.message
      []
    end
  end

  # モジュール `name` のメソッドの中で、レシーバなしで呼べる名前: モジュール自身のメソッドと、このモジュールを include した
  # クラス（とその祖先）のメンバーの名前。どのクラスのオブジェクトが self になるかはわからないので、self の名前として広く読む
  # （持たないクラスで呼べば、意味論ではメソッドが見つからず意味論の対象外になる）
  def module_self_names(name) = module_method_names(name) | module_includer_names(name).flatten

  # module_self_names のうち、include したクラスのどれかが持たないもの
  def module_lacked_names(name)
    sets = module_includer_names(name)
    sets.flatten.uniq - (sets.reduce(:&) || []) - module_method_names(name)
  end

  # モジュール `name` を include したクラスごとの、メンバーの名前
  def module_includer_names(name)
    classes = @class_nodes.filter_map { |cname, cnode| inherited_member_names(cname) if body_includes(class_body(cnode)).include?(name) }
    structs = @struct_defs.values.filter_map do |call, body|
      next unless body_includes(body).include?(name)
      xs = begin
        struct_member_list(call)
      rescue Unsupported
        []
      end
      xs + (data_define_call?(call) ? [] : xs.map { |x| "#{x}=" }) + GEN_NAMES + class_member_names_of(body)
    end
    classes + structs
  end

  # 文の並び（Struct.new・Data.define のブロックの本体）の def と include したモジュールのメソッドの名前
  # 組み込みのクラス c を開いて足したメソッドの名前。何度開いても、全部の本体を見る（@class_nodes は最初の本体だけ）
  def opened_names(c) = (@opened[c] || []).flat_map { class_member_names(_1) }

  def class_member_names_of(nodes)
    nodes.grep(Prism::DefNode).map { |d| d.name.to_s } + body_includes(nodes).flat_map { |m| module_method_names(m) }
  end

  # `module M ... end`: 本体には def だけを書ける（`def self.f`・initialize・&blk・インスタンス変数への代入・`==`・
  # Struct や Data が作るメソッドの名前は書かない）。インスタンスを作らないので、`M.new` は読まない
  def module_node(node)
    raise Unsupported, "module path #{node.constant_path.class} (#{loc(node)})" unless node.constant_path.is_a?(Prism::ConstantReadNode)
    name = node.constant_path.name.to_s
    raise Unsupported, "module #{name} reopens a builtin constant (#{loc(node)})" if CoreMethods::CONSTANTS.include?(name) && !library_class?(node)
    if @defined_modules.include?(name) || @defined_classes.include?(name) || !@module_defs[name].equal?(node)
      raise Unsupported, "module #{name} defined twice (#{loc(node)})"
    end
    raise Unsupported, "module #{name} has the name of a class (#{loc(node)})" if @class_names.include?(name)
    # 同じ名前の定数があれば、その値を開き直すか、TypeError になる
    raise Unsupported, "module #{name} has the name of a constant (#{loc(node)})" if @top_stmts.any? { |s| s.is_a?(Prism::ConstantWriteNode) && s.name.to_s == name }
    @defined_modules << name
    names = module_self_names(name)
    lacked = @rescues ? module_lacked_names(name) : []
    funcs = module_function_names(name)
    members = []
    smethods = []
    consts = []
    defined_funcs = []
    @mod = name
    begin
      class_body(node).each do |n|
        guard do
          raise Unsupported, "include inside a module (#{loc(n)})" if include_call?(n)
          # 定数の代入 `K = e`（モジュールの定義の後に `M::K = e` として読む。e の中で呼べるのは、前に定義した関数だけ）
          if n.is_a?(Prism::ConstantWriteNode)
            kname = n.name.to_s
            raise Unsupported, "#{record_label(n.value)} in a module (#{loc(n)})" if record_call?(n.value)
            raise Unsupported, "constant #{kname} assigned twice in module #{name} (#{loc(n)})" if consts.any? { |c| c[:e][:t] == "const_set" && c[:e][:name] == "#{name}::#{kname}" }
            refuse_shadowing(n)
            check_later_functions(n, node, defined_funcs)
            @ctx = { members: [], init: false, parent: nil, mname: nil, node: n, sfuncs: defined_funcs.dup, mod: name, const_init: true }
            begin
              v = with_flags(in_proc: true) { with_ret(false) { with_jump(nil) { expr(n.value) } } }
            ensure
              @ctx = nil
            end
            consts << { t: "expr", e: { t: "const_set", name: "#{name}::#{kname}", value: v } }
            next
          end
          # 本体で動く文を入れた関数の呼び出し（harness/source_rewrite_bodies.rb）。定数の代入と同じく、書いた順に動かす
          next consts << { t: "expr", e: { t: "call", name: "#{name}.#{n.name}", args: [] } } if body_run?(n, defined_funcs)
          raise Unsupported, "only def and constant assignments in a module body (#{loc(n)})" unless n.is_a?(Prism::DefNode)
          mname = member_def_name(n, also: n.receiver ? [] : ["<=>"], setter: n.receiver.nil?)
          raise Unsupported, "&block parameter in a module (#{loc(n)})" if n.parameters&.block
          if n.receiver
            # モジュールの関数 `def self.f`。本体の中でレシーバなしに呼ぶ名前は、モジュールの関数を先に探す
            raise Unsupported, "def with receiver #{n.receiver.class} (#{loc(n)})" unless n.receiver.is_a?(Prism::SelfNode)
            raise Unsupported, "defining self.#{mname} in a module (#{loc(n)})" if %w[initialize new].include?(mname) || (HOOK_METHOD_NAMES - MODULE_HOOKS).include?(mname)
            raise Unsupported, "module function #{name}.#{mname} defined twice (#{loc(n)})" if defined_funcs.include?(mname)
            defined_funcs << mname
            @ctx = { members: [], init: false, parent: nil, mname:, node: n, sfuncs: funcs, mod: name, fn_super: [mname, 0, 1] }
            begin
              # フックが `base.extend(K)` などを含むなら、その前後の文だけの関数に分ける（hook_pieces）
              pieces = MODULE_HOOKS.include?(mname) ? hook_pieces(name, mname) : [[:call, mname]]
              pieces.select { _1[0] == :call }.each do |_, fn, run|
                smethods << def_json(run ? hook_run_def(n, run) : n).merge(name: fn)
              end
            ensure
              @ctx = nil
            end
            next
          end
          # extend だけされるモジュールの def は、extend したクラスの関数として読む（fn_jsons）
          next if extended_only?(name)
          if mname == "initialize" || GEN_NAMES.include?(mname) || %w[== !=].include?(mname)
            raise Unsupported, "defining #{mname} in a module (#{loc(n)})"
          end
          @ctx = { members: names, init: false, parent: nil, mname:, node: n, mod: name, lacked: }
          begin
            members << def_json(n)
          ensure
            @ctx = nil
          end
        end
      end
    ensure
      @mod = nil
    end
    h = { t: "class", name:, members:, module: true }
    h[:smethods] = smethods unless smethods.empty?
    [h] + consts
  end

  def body_run?(n, funcs)
    @rewritten && n.is_a?(Prism::CallNode) && n.receiver.nil? && n.block.nil? && n.name.start_with?(SourceRewrite::PREFIX) && funcs.include?(n.name.to_s)
  end

  # インスタンス変数を読み書きする式を含むか（開いた組み込みのクラス、Struct の本体、モジュールの関数の本体）
  def ivar_inside?(node)
    return false if node.nil?
    return true if node.class.name.start_with?("Prism::InstanceVariable")
    node.compact_child_nodes.any? { |c| ivar_inside?(c) }
  end

  def ivar_write_inside?(node)
    return false if node.nil?
    return true if node.class.name.start_with?("Prism::InstanceVariable") && !node.is_a?(Prism::InstanceVariableReadNode)
    node.compact_child_nodes.any? { |c| ivar_write_inside?(c) }
  end

  # `Struct.new(...)` の呼び出しか（レシーバが定数 Struct）
  def struct_new_call?(node)
    node.is_a?(Prism::CallNode) && node.name == :new && node.receiver.is_a?(Prism::ConstantReadNode) &&
      node.receiver.name == :Struct
  end

  # `Data.define(...)` の呼び出しか
  def data_define_call?(node)
    node.is_a?(Prism::CallNode) && node.name == :define && node.receiver.is_a?(Prism::ConstantReadNode) &&
      node.receiver.name == :Data
  end

  def record_call?(node) = struct_new_call?(node) || data_define_call?(node)

  def record_label(call) = data_define_call?(call) ? "Data.define" : "Struct.new"

  # Struct.new の引数（Symbol だけ。1つ以上、重なりなし。keyword_init などは読まない）
  def struct_member_list(call)
    args = call.arguments&.arguments || []
    label = record_label(call)
    kind = data_define_call?(call) ? "Data" : "Struct"
    reserved = data_define_call?(call) ? DATA_RESERVED : STRUCT_RESERVED
    raise Unsupported, "#{label} without members (#{loc(call)})" if args.empty?
    names = args.map do |a|
      raise Unsupported, "#{label} argument #{a.class} (only symbols) (#{loc(call)})" unless a.is_a?(Prism::SymbolNode)
      x = a.unescaped
      raise Unsupported, "#{kind} member :#{x} (#{loc(call)})" unless STRUCT_MEMBER.match?(x) && !reserved.include?(x)
      raise Unsupported, "method name #{x} (read as the builtin without a receiver) (#{loc(call)})" if SYNTAX_METHOD_NAMES.include?(x)
      x
    end
    raise Unsupported, "#{label} with a repeated member (#{loc(call)})" unless names.uniq.size == names.size
    names
  end

  # `Struct.new(...) do ... end` のブロックの本体の文（引数のないブロックだけ）
  def struct_block_body(call)
    blk = call.block
    return [] if blk.nil?
    raise Unsupported, "block argument on #{record_label(call)} (#{loc(call)})" unless blk.is_a?(Prism::BlockNode)
    raise Unsupported, "block parameters on #{record_label(call)} (#{loc(call)})" if blk.parameters
    case blk.body
    when nil then []
    when Prism::StatementsNode then blk.body.body
    else raise Unsupported, "#{record_label(call)} block body #{blk.body.class} (#{loc(call)})"
    end
  end

  # Struct のクラス。本体には def だけを書ける（initialize・インスタンス変数・&blk・メンバーと同じ名前・
  # Struct が作るメソッド（to_a・to_s・inspect）は書かない。メンバーはインスタンス変数ではないので、本体で @x は読まない）
  def struct_class(name, call, defs, node)
    raise Unsupported, "class #{name} reopens a builtin constant (#{loc(node)})" if CoreMethods::CONSTANTS.include?(name)
    raise Unsupported, "class #{name} defined twice (#{loc(node)})" if @defined_classes.include?(name)
    raise Unsupported, "class #{name} has the name of a module (#{loc(node)})" if @module_defs.key?(name)
    kind = data_define_call?(call) ? "Data" : "Struct"
    raise Unsupported, "#{name} is both a #{kind} and another class (#{loc(node)})" unless @struct_defs[name]&.first.equal?(call)
    xs = struct_member_list(call)
    @defined_classes << name
    # 本体の `include M`。モジュールのメソッドはメンバーの読み書きと同じ名前を持たない
    incs = guard_list { read_includes(defs) }
    # Struct・Data の本体は区切って読まない（split_class）
    if (m = incs.find { module_hook(_1, "included") })
      raise Unsupported, "hook self.included of #{m} in a Struct or Data body (#{loc(node)})"
    end
    raise Unsupported, "include Comparable in #{record_label(call)} (#{loc(node)})" if incs.include?("Comparable")
    raise Unsupported, "include Enumerable in #{record_label(call)} (#{loc(node)})" if incs.include?("Enumerable")
    incs.each do |m|
      clash = module_method_names(m) & (xs + xs.map { |x| "#{x}=" })
      raise Unsupported, "module #{m} defines #{clash.first}, a member of #{kind} #{name} (#{loc(node)})" unless clash.empty?
      # インスタンス変数に代入するモジュール（意味論の ClassDef.includesOk。メンバーはインスタンス変数でなく、Data は凍結している）
      if class_body(@module_defs[m]).any? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? && ivar_write_inside?(d) }
        raise Unsupported, "include #{m}, which assigns instance variables, in #{kind} #{name} (#{loc(node)})"
      end
    end
    defs = defs.reject { |n| include_call?(n) }
    all_names = xs + (kind == "Data" ? [] : xs.map { |x| "#{x}=" }) + GEN_NAMES + defs.grep(Prism::DefNode).map { |d| d.name.to_s } +
                incs.flat_map { |m| module_method_names(m) }
    members = defs.map do |n|
      guard do
        raise Unsupported, "only def in a #{kind} body (#{loc(n)})" unless n.is_a?(Prism::DefNode)
        raise Unsupported, "def with receiver (#{loc(n)})" if n.receiver
        mname = member_def_name(n, also: own_eq_name)
        if mname == "initialize" || GEN_NAMES.include?(mname) || xs.include?(mname) || xs.include?(mname.chomp("="))
          raise Unsupported, "redefining #{mname} in a #{kind} (#{loc(n)})"
        end
        raise Unsupported, "&block parameter in a #{kind} (#{loc(n)})" if n.parameters&.block
        raise Unsupported, "instance variable in a #{kind} (members are not instance variables) (#{loc(n)})" if ivar_inside?(n)
        @ctx = { members: all_names, init: false, parent: nil, mname:, node: n }
        begin
          def_json(n)
        ensure
          @ctx = nil
        end
      end
    end
    h = { t: "class", name:, members:, struct: xs }
    h[:data] = true if kind == "Data"
    h[:includes] = incs unless incs.empty?
    h
  end

  # クラス `name` とその祖先（このファイルで定義したもの）のメンバーの名前
  def inherited_member_names(name)
    names = []
    seen = []
    while name && @class_nodes[name] && !seen.include?(name)
      seen << name
      names |= class_member_names(@class_nodes[name])
      name = @class_parents[name]
    end
    names
  end

  # `raise k, msg` の k が例外クラスとわかるか。書き換えの関数 `__sr_raised(k)` が確かめたものと、引数をそのまま返す関数に渡した例外クラス
  def raised_exception?(k)
    return exc_class_name?(k.name.to_s) if k.is_a?(Prism::ConstantReadNode)
    return false unless k.is_a?(Prism::CallNode) && k.receiver.nil?

    k.name == :"__sr_raised" || (%i[__sr_cv_none __sr_cv_none_in].include?(k.name) && raised_exception?(k.arguments&.arguments&.first))
  end

  # 例外クラスの名前か（組み込みの例外クラスか、それを継承してこのファイルで定義したクラス）
  def exc_class_name?(name)
    seen = []
    while name && !seen.include?(name)
      return true if EXC_CLASSES.include?(name)
      seen << name
      name = @class_parents[name]
    end
    false
  end

  # 組み込みのクラス（Integer・Float・String）を開いてメソッドを足す形。def だけで、initialize・意味論の組み込みの
  # メソッドの名前・&blk・インスタンス変数は書かない。中では、足したメソッドと組み込みのメソッドをレシーバなしで呼べる（self.m）
  def open_class_node(node, name)
    members = class_body(node).map do |n|
      guard do
        raise Unsupported, "only def in a reopened #{name} (#{loc(n)})" unless n.is_a?(Prism::DefNode)
        raise Unsupported, "def with receiver (#{loc(n)})" if n.receiver
        mname = member_def_name(n)
        if OPEN_CLASSES[name].include?(mname)
          raise Unsupported, "redefining the builtin method #{name}##{mname} (#{loc(n)})"
        end
        # `to_a` などは、`Array(x)` のような組み込みが中で呼ぶ
        raise Unsupported, "method #{mname} that builtins call in a reopened #{name} (#{loc(n)})" if SourceRewrite::IMPLICIT_CALLERS.key?(mname)
        # ほかのクラスの値に呼んだときの message が `private method '…' called for` になる。意味論は `undefined method` にする
        raise Unsupported, "method #{mname} in a reopened #{name} and at the top level (#{loc(n)})" if @rescues && @top_defs.include?(n.name)
        raise Unsupported, "&block parameter in a reopened #{name} (#{loc(n)})" if n.parameters&.block
        raise Unsupported, "instance variable in a reopened #{name} (#{loc(n)})" if ivar_inside?(n)
        @ctx = { members: class_member_names(node), init: false, builtin: name }
        begin
          def_json(n)
        ensure
          @ctx = nil
        end
      end
    end
    { t: "class", name:, members: }
  end

  def class_member(n, names, parent = nil, incs = [])
    case n
    when Prism::CallNode
      raise Unsupported, "class body call #{n.name} (#{loc(n)})" unless ATTRS.include?(n.name) && n.receiver.nil? && n.block.nil?
      reader_names(n).flat_map do |x|
        if n.name != :attr_writer && SYNTAX_METHOD_NAMES.include?(x)
          raise Unsupported, "method name #{x} (read as the builtin without a receiver) (#{loc(n)})"
        end
        case n.name
        when :attr_reader then [{ t: "reader", name: x }]
        when :attr_writer then [{ t: "writer", name: x }]
        else [{ t: "reader", name: x }, { t: "writer", name: x }]
        end
      end
    when Prism::DefNode
      raise Unsupported, "def with receiver (#{loc(n)})" if n.receiver
      # `def <=>(other)`（Comparable が呼ぶ）
      # 代入のメソッド `def x=(v)`（docs/decisions/2026-12-16-rest-setter.md）。呼び出しの `o.x = e` の値は e（attribute_write）
      mname = member_def_name(n, also: own_eq_name("<=>"), setter: true)
      @ctx = { members: names, init: mname == "initialize", parent:, incs:, mname:, node: n }
      begin
        def_json(n)
      ensure
        @ctx = nil
      end
    # 値を作るだけの文
    when Prism::SymbolNode, Prism::IntegerNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode then []
    else
      # 空の `class << self; end`
      return [] if n.is_a?(Prism::SingletonClassNode) && n.expression.is_a?(Prism::SelfNode) && n.body.nil?

      raise Unsupported, "class body #{n.class} (#{loc(n)})"
    end
  end

  # 必須の引数（メソッドの引数では、その後ろに既定引数 `b = e` も）
  def params(node, allow_block: false, allow_optional: false, allow_rest: false, destructure: nil)
    return [] if node.nil?
    others = %i[optionals rest posts keywords keyword_rest block].reject do |k|
      next true if k == :rest && allow_rest
      next true if k == :block && allow_block
      next true if k == :optionals && allow_optional
      v = node.public_send(k)
      v.nil? || (v.respond_to?(:empty?) && v.empty?)
    end
    raise Unsupported, "parameters other than required: #{others.join(', ')} (#{loc(node)})" unless others.empty?
    node.requireds.each_with_index.map do |p, i|
      next destructure.call(p, i) if destructure && p.is_a?(Prism::MultiTargetNode)
      raise Unsupported, "destructuring parameter (#{loc(p)})" unless p.is_a?(Prism::RequiredParameterNode)
      p.name.to_s
    end + (allow_optional ? node.optionals.map { |o| o.name.to_s } : [])
  end

  # 空の本体は nil、複数の文は seq で右に畳む。discard は、並びの値（最後の文の値）を使わない位置か
  def body(node, discard: false)
    case node
    when nil then { t: "nil" }
    when Prism::StatementsNode then stmts(node.body, discard:)
    # メソッドの本体とブロックの本体に書いた rescue / ensure
    when Prism::BeginNode then begin_node(node, discard:)
    else raise Unsupported, "method body #{node.class} (#{loc(node)})"
    end
  end

  def stmts(nodes, discard: false)
    return { t: "nil" } if nodes.empty?
    nodes[0..-2].reverse.reduce(guard { stmt(nodes.last, discard) }) { |acc, n| { t: "seq", first: guard { stmt(n, true) }, second: acc } }
  end

  # 文。discard なら値を使わない位置で、多重代入を読む。値を使わない位置は、文の並びの最後でない文・トップレベルの文・
  # while / until の本体と、そういう位置にある if / unless / case の枝（その枝の値も使われない）
  def stmt(node, discard)
    return expr(node) unless discard
    case node
    when Prism::MultiWriteNode then multi_write(node)
    when Prism::IfNode then if_node(node, discard: true)
    when Prism::UnlessNode
      { t: "if", cond: expr(node.predicate), then: else_branch(node.else_clause, discard: true),
        else: body(node.statements, discard: true) }
    when Prism::CaseNode then case_node(node, discard: true)
    when Prism::CaseMatchNode then case_match_node(node, discard: true)
    when Prism::BeginNode then begin_node(node, discard: true)
    when Prism::SuperNode, Prism::ForwardingSuperNode then super_node(node, discard: true)
    # `(…; super(…))`（キーワードの書き換えが作る形）
    when Prism::ParenthesesNode
      last = node.body.is_a?(Prism::StatementsNode) ? node.body.body.last : nil
      last.is_a?(Prism::SuperNode) || last.is_a?(Prism::ForwardingSuperNode) ? stmts(node.body.body, discard: true) : expr(node)
    when Prism::CallNode then loop_call?(node) ? loop_call(node, discard: true) : expr(node)
    else expr(node)
    end
  end

  # docs/decisions/2026-12-03-enumerator-next.md: レシーバなしのブロックつきの `loop`。クラスのメンバーかモジュールの関数に
  # 同じ名前のメソッドがあれば、Ruby と同じくそちらを呼ぶ（トップレベルには `loop` を定義できない。top_def_name）
  def loop_call?(node)
    node.name == :loop && node.receiver.nil? && node.block.is_a?(Prism::BlockNode) && node.arguments.nil? &&
      !(@ctx && (@ctx[:members].include?("loop") || @ctx[:sfuncs]&.include?("loop")))
  end

  # `loop { ... }` を意味論の内部のトップレベルのメソッド `%loop`（値を使わない位置）・`%loop_v`（値を使う位置）にブロックを
  # 渡す呼び出しに読む。ブロックなので、ブロックの中で初めて代入した変数は回るたびに新しくなる（while と違う）。
  # 値を使う位置の `%loop_v` は、StopIteration で終わるとその result を返す（docs/decisions/2026-12-03-stop-iteration-result.md）
  def loop_call(node, discard: false)
    kernel_call_check("loop", node)
    b = block(node.block, discard: true)
    exc_loop({ t: "call_block", name: discard ? "%loop" : "%loop_v", args: [], params: b[:params], locals: b[:locals], body: b[:body] })
  end

  # docs/decisions/2026-12-18-catch-throw-method.md: レシーバなしのブロックつきの `catch(tag)`。クラスのメンバーかモジュールの
  # 関数に同じ名前のメソッドがあれば、Ruby と同じくそちらを呼ぶ（トップレベルには `catch` を定義できない。top_def_name）
  def catch_call?(node)
    node.name == :catch && node.receiver.nil? && node.block.is_a?(Prism::BlockNode) &&
      !(@ctx && (@ctx[:members].include?("catch") || @ctx[:sfuncs]&.include?("catch")))
  end

  # `catch(tag) { |x| ... }` を意味論の内部のトップレベルのメソッド `%catch`（catchM）にブロックを渡す呼び出しに、
  # `throw(tag[, v])` を `%throw`（throwM）の呼び出しに読む。どちらかを読んだら、いま動いている catch のタグを積む隠れた定数
  # `$%catch` をプログラムの最初の文で作る（gvar_init）。タグを渡さない `catch { |tag| ... }`（新しい Object がタグ）は読まない
  def catch_call(node)
    kernel_call_check("catch", node)
    n = node.arguments&.arguments&.size || 0
    raise Unsupported, "catch without a tag (#{loc(node)})" if n.zero?
    raise Unsupported, "catch with #{n} arguments (#{loc(node)})" if n > 1

    @uses_catch = true
    args = tag_arg(node, call_args(node))
    b = block(node.block)
    { t: "call_block", name: "%catch", args:, params: b[:params], locals: b[:locals], body: b[:body] }
  end

  def throw_call(node, args)
    kernel_call_check("throw", node)
    raise Unsupported, "throw with #{args.size} arguments (#{loc(node)})" unless [1, 2].include?(args.size)
    raise Unsupported, "throw with a block (#{loc(node)})" if node.block

    @uses_catch = true
    { t: "call", name: "%throw", args: tag_arg(node, args) }
  end

  # 同一性を比べる必要のあるタグに、`equal?` の引数と同じ印をつける
  def tag_arg(node, args) = identity_tag?(node) ? [conv_call("%tag", args[0]), *args[1..]] : args

  # `catch`・`throw` のタグが、String か、文面からは決まらない値になりうるか。タグが Symbol などのリテラルの catch が渡す変数を除く
  def identity_tag?(node)
    tag = node.arguments&.arguments&.first
    case tag
    when nil, Prism::SymbolNode, Prism::IntegerNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode then false
    when Prism::LocalVariableReadNode then !plain_tag_names.include?(tag.name)
    else true
    end
  end

  # いつも、リテラルのタグの catch が渡すタグを持つ変数の名前
  def plain_tag_names
    @plain_tag_names ||= begin
      catches = find_nodes(@pass_root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && _1.name == :catch && _1.receiver.nil? && _1.block.is_a?(Prism::BlockNode) }
      named, rest = catches.partition { |c| !c.arguments.nil? && !c.arguments.arguments[0].is_a?(Prism::LocalVariableReadNode) && !identity_tag?(c) }
      of = ->(cs) { cs.flat_map { |c| c.block.parameters.is_a?(Prism::BlockParametersNode) ? c.block.parameters.parameters&.requireds.to_a.grep(Prism::RequiredParameterNode) : [] } }
      params = of.(named)
      writes = find_nodes(@pass_root) { |n| (n.class.name.match?(/LocalVariable(?!Read)/) || n.class.name.include?("ParameterNode")) && n.respond_to?(:name) && params.none? { _1.equal?(n) } }.map(&:name)
      params.map(&:name) - writes
    end
  end

  # `method(:f)`（f はこのファイルで def したメソッド）を、f と同じ引数の lambda（本体は f の呼び出し）と名前から
  # 意味論の組み込みのクラス Method の値を作る形 `Method.new(->(x) { f(x) }, :f)` に読む（意味論の methodObjMethods）。
  # f は、いまのクラスのメンバーなら `self.f(...)`、そうでなければトップレベルのメソッドの呼び出し。同じ名前の def が
  # いくつかあるときは、引数がどれも同じで必須の引数だけのときに読む
  def method_obj(node)
    kernel_call_check("method", node)
    a = node.arguments&.arguments || []
    unless a.size == 1 && a[0].is_a?(Prism::SymbolNode) && node.block.nil?
      raise Unsupported, "method with an argument other than a Symbol literal (#{loc(node)})"
    end

    f = symbol_name(a[0])
    defs = @all_defs.select { _1.name.to_s == f }
    raise Unsupported, "method(:#{f}) of a method not defined with def in this file (#{loc(node)})" if defs.empty?

    ps = defs.map { |d| params(d.parameters) }.uniq
    raise Unsupported, "method(:#{f}) of methods with different parameters (#{loc(node)})" unless ps.size == 1

    # 値にしている lambda は、呼び出しに渡したブロックを f に渡さない
    raise Unsupported, "method(:#{f}) of a method that uses its block (#{loc(node)})" if defs.any? { |d| d.body && (uses_block_node?(d.body) || contains_super?(d.body)) }

    vars = ps[0].map { { t: "var", name: _1 } }
    call =
      if @ctx && @ctx[:members].include?(f)
        # instance_exec に渡すと、lambda の本体の self が替わり、もとのオブジェクトのメソッドを呼ばなくなる
        raise Unsupported, "method(:#{f}) in a class where instance_exec may take it (#{loc(node)})" if @exec_open

        { t: "send", recv: { t: "self" }, name: f, args: vars }
      elsif @top_methods.include?(f) && !(@ctx && @ctx[:sfuncs]&.include?(f))
        top_call_check(f, node)
        { t: "call", name: f, args: vars }
      else
        raise Unsupported, "method(:#{f}) where #{f} is not a top-level method or a member of this class (#{loc(node)})"
      end
    { t: "new", class: "Method", args: [{ t: "proc", lambda: true, params: ps[0], captures: [], body: call }, { t: "sym", v: f }] }
  end

  # そのクラスが include したモジュールに同じ名前のメソッドがあれば、Ruby はそちらを呼ぶので読まない（SuperPass が書き換えた文面を読む）。
  # `super(args)`・`super`（引数をそのまま渡す）。すぐ上のクラスのメソッド `P#m` を、レシーバを1つ目の引数にした
  # 呼び出し（`P#m(self, args)`）として読む。initialize の中では、値を使わない文として `%ctor = P#initialize(%ctor, args)`
  # （作りかけのオブジェクトを渡して受け取り直す）。書いたブロックは渡す。`&b` を渡す形と、ブロック・Proc の中の super は読まない。
  # Ruby の super は、いまのメソッドが受け取ったブロックも上のクラスのメソッドに渡すが、意味論の呼び出しはブロックを渡さない。
  # そこで、上のクラスのメソッドがブロックを使う（yield・block_given?・&blk。その先の super も）ときは読まない（2026-12-05）
  def super_node(node, discard: false)
    return fn_super_node(node) if @ctx && @ctx[:fn_super]
    raise Unsupported, "super outside an instance method of a subclass (#{loc(node)})" unless @ctx && @ctx[:parent]
    mixed = @ctx[:incs].find { |m| (CORE_MIXINS[m] || module_method_names(m)).include?(@ctx[:mname]) }
    raise Unsupported, "super to a method of the included module #{mixed} (#{loc(node)})" if mixed
    raise Unsupported, "super with a block (#{loc(node)})" if node.is_a?(Prism::SuperNode) && node.block.is_a?(Prism::BlockArgumentNode)
    raise Unsupported, "super inside a block or a proc (#{loc(node)})" if @jump == :block || @in_proc
    if node.block.nil? && super_uses_block?(@ctx[:parent], @ctx[:mname])
      raise Unsupported, "super to a method that uses the block (yield, block_given? or &blk; super does not pass the block yet) (#{loc(node)})"
    end
    args =
      if node.is_a?(Prism::ForwardingSuperNode)
        ps, _, rest = def_params(@ctx[:node].parameters)
        raise Unsupported, "super without arguments in a method with a rest parameter (#{loc(node)})" if rest
        ps.map { |x| { t: "var", name: x } }
      else
        call_args(node)
      end
    key = "#{@ctx[:parent]}##{@ctx[:mname]}"
    if @ctx[:init]
      raise Unsupported, "value of super in initialize (#{loc(node)})" unless discard
      { t: "assign", name: "%ctor", value: super_call(key, [{ t: "var", name: "%ctor" }] + args, node.block) }
    else
      super_call(key, [{ t: "self" }] + args, node.block)
    end
  end

  # `super` が、上のクラスより先に見つけるメソッドを持つ組み込みのモジュール
  CORE_MIXINS = { "Comparable" => Comparable, "Enumerable" => Enumerable }.transform_values { |m| m.instance_methods.map(&:to_s).freeze }.freeze

  # 上のクラスのメソッド key の呼び出し。書いたブロックは、key が `&blk` を受け取る名前なら Proc にして渡す（block_call と同じ）
  def super_call(key, args, blk)
    return { t: "call", name: key, args: } if blk.nil?
    return { t: "call_proc", name: key, args:, block: proc_lit(blk, false, block_lit: true) } if @blk_methods.include?(@ctx[:mname])

    b = block(blk)
    { t: "call_block", name: key, args:, params: b[:params], locals: b[:locals], body: b[:body] }
  end

  # クラス `cls`（とその上のクラス）で見つかるメソッド `mname` が、呼び出しで受け取ったブロックを使うか。
  # このファイルにないクラス（例外クラスなど）や、見つからないメソッドは使わないとみなす
  def super_uses_block?(cls, mname, seen = [])
    while cls && !seen.include?(cls)
      seen += [cls]
      c = @class_nodes[cls] or return false
      # 後で定義し直していれば、置き換わる前のものも呼ばれうる
      ds = class_body(c).grep(Prism::DefNode).select { |x| x.name.to_s == mname.to_s && x.receiver.nil? }
      if ds.any?
        return true if ds.any? { |d| d.parameters&.block || uses_block_node?(d.body) }
        return ds.any? { |d| d.body && contains_super?(d.body) } && super_uses_block?(@class_parents[cls], mname, seen)
      end
      cls = @class_parents[cls]
    end
    false
  end

  def uses_block_node?(n)
    return false if n.nil?
    return true if n.is_a?(Prism::YieldNode)
    return true if n.is_a?(Prism::CallNode) && n.receiver.nil? && n.name == :block_given?
    n.compact_child_nodes.any? { |c| uses_block_node?(c) }
  end

  def contains_super?(n)
    n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode) || n.compact_child_nodes.any? { |c| contains_super?(c) }
  end

  # --- 例外（docs/decisions/2026-12-02-raise-rescue-defaults.md） ---
  #
  # `begin body rescue C => e; h ... ensure e2 end`。rescue の節は捕まえるクラス（組み込みの例外クラスだけ。書かなければ
  # StandardError）と、例外を受ける変数（ローカル変数かインスタンス変数）。ensure は rescue の節も囲む。
  # docs/decisions/2026-12-02-struct-retry.md: else の節と、rescue の節の中の retry。どちらかがあれば rescue_ex の形にする
  # （どちらもなければ前と同じ rescue の形）
  def begin_node(node, discard: false)
    raise Unsupported, "begin with else but without rescue (#{loc(node)})" if node.else_clause && !node.rescue_clause
    saved = exc_saved_name if node.rescue_clause
    b = body(node.statements, discard: discard || !node.else_clause.nil?)
    if node.rescue_clause
      arms = []
      handlers = []
      retried = false
      rc = node.rescue_clause
      while rc
        r = nil
        arm, h = exc_handler(rescue_arm(rc), rc.statements, saved) do
          h, r = rescue_handler(rc.statements, discard:)
          h
        end
        arms << arm
        handlers << h
        retried ||= r
        rc = rc.subsequent
      end
      if node.else_clause || retried
        els = node.else_clause ? body(node.else_clause.statements, discard:) : nil
        b = { t: "rescue_ex", body: b, arms:, handlers:, else: els }
      else
        b = { t: "rescue", body: b, arms:, handlers: }
      end
      b = exc_save(saved, b)
    end
    if node.ensure_clause
      before = exc_saved_name
      b = { t: "ensure", body: exc_track(b), ensure: exc_ensure(body(node.ensure_clause.statements, discard: true), before) }
      b = exc_save(before, b)
    end
    b
  end

  # --- `$!` と cause（docs/decisions/2026-12-22-exception-cause.md） ---
  #
  # `$!`（いま扱っている例外）と引数のない `raise` は、`rescue` の節（`x rescue y` の y を含む）の中に直接書いてあれば、その節が捕まえた
  # 例外なので、節の変数に読む。トップレベルの、どの節・ブロック・ensure の中でもないところでは nil。
  # それ以外（メソッド・ブロック・ensure の中）は呼ばれ方で決まる。そのときと `cause` などを使うプログラム（@exc_full）では、
  # プログラム全体で `$!` を隠れたグローバル変数に持つ:
  #   begin B rescue C => e; H end   →  %es = $!
  #                                     begin B
  #                                     rescue C => %ex
  #                                       $! = nil.%exc("catch", %ex, $!); e = $!; %ej = true
  #                                       begin
  #                                         begin H rescue Exception => %ey; %ej = false; raise %ey end
  #                                       ensure
  #                                         $! = %es if %ej
  #                                       end
  #                                     end
  # 節が正常に、または break・next・return・throw・retry で終われば `$!` を戻し、例外で終われば戻さない。戻さないので、外側で捕まえたときの
  # `$!` は `raise` したときの `$!` のままで、それを `cause` にできる（組み込みのメソッドが起こす例外も同じ）。
  #   begin B ensure E end           →  %es = $!
  #                                     begin
  #                                       begin B rescue Exception => %ey; $! = nil.%exc("catch", %ey, $!); raise $! end
  #                                     ensure
  #                                       E    （break・return・throw などで終わったら、B の例外は捨てられるので `$!` を戻す）
  #                                     end
  EXC_CAUSE_NAMES = %w[cause backtrace backtrace_locations].freeze
  EXC_BT_NAMES = %w[backtrace backtrace_locations].freeze

  # 名前 names のメソッドの呼び出しか、その名前の Symbol（`map(&:cause)`）か
  def exc_name?(node, names)
    (node.is_a?(Prism::CallNode) && names.include?(node.name.to_s)) || (node.is_a?(Prism::SymbolNode) && names.include?(node.unescaped))
  end

  def bare_raise?(node)
    node.is_a?(Prism::CallNode) && node.name == :raise && node.receiver.nil? && node.arguments.nil? && node.block.nil?
  end

  # raise の `cause:` の値のノード。`cause:` だけのキーワード引数でなければ nil
  def raise_cause(node)
    last = node.arguments&.arguments&.last
    return nil unless last.is_a?(Prism::KeywordHashNode) && last.elements.size == 1

    e = last.elements.first
    e.value if e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && e.key.unescaped == "cause" && !e.value.is_a?(Prism::ImplicitNode)
  end

  # `$!` をグローバル変数に持つ必要があるか。where は :top（トップレベル）・:handler（rescue の節の中）・:any（どちらとも決まらない）
  def exc_dynamic?(node, where)
    return false if node.nil?
    return true if exc_name?(node, EXC_CAUSE_NAMES)
    return true if where == :any && (bare_raise?(node) || (node.is_a?(Prism::GlobalVariableReadNode) && node.name == :$!))

    case node
    when Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode, Prism::LambdaNode, Prism::EnsureNode
      node.compact_child_nodes.any? { exc_dynamic?(_1, :any) }
    when Prism::RescueNode
      exc_dynamic?(node.statements, :handler) || exc_dynamic?(node.subsequent, where)
    when Prism::RescueModifierNode
      exc_dynamic?(node.expression, where) || exc_dynamic?(node.rescue_expression, :handler)
    else node.compact_child_nodes.any? { exc_dynamic?(_1, where) }
    end
  end

  def exc_op(name, *args) = { t: "send", recv: { t: "nil" }, name: "%exc", args: [{ t: "str", v: name }, *args] }

  def exc_seq(*steps) = steps.reverse.reduce { |acc, e| { t: "seq", first: e, second: acc } }

  def err_gvar = { t: "send", recv: { t: "const", name: "$!" }, name: "[]", args: [{ t: "int", v: "0" }] }

  def err_set(value) = err_gvar.merge(name: "[]=", args: [{ t: "int", v: "0" }, value])

  # `$!` の値
  def err_read
    return err_gvar if @exc_full
    return { t: "nil" } if @exc_stack.empty?

    @exc_stack.last[:used] = true
    { t: "var", name: @exc_stack.last[:name] }
  end

  def exc_tmp(prefix)
    @exc_id += 1
    "#{prefix}#{@exc_id}"
  end

  # rescue の節のクラス。ProcJumpPass が書き換えたファイルでは、戻る先のある proc の `return`・`break` だけが伝わるので、そのまま通す
  def jump_classes(classes) = @live_jumps ? [*(classes.empty? ? ["StandardError"] : classes), "%pass_jump"] : classes

  # rescue のついた begin の前の `$!` を入れておく変数（@exc_full のときだけ）
  def exc_saved_name = @exc_full ? exc_tmp("%es") : nil

  def exc_save(saved, b) = saved ? exc_seq({ t: "assign", name: saved, value: err_gvar }, b) : b

  EXC_ANY = ["Exception"].freeze

  # 例外だけを受け、proc の break・return は通す節（意味論の passJumpClass）
  EXC_ANY_PASS = ["Exception", "%pass_jump"].freeze

  # この節の本体で `raise e`（e は節の変数）と書いた raise のうち、e がいまの `$!` と同じオブジェクトのもの。
  # ブロック・ensure・内側の rescue の節の中では `$!` が違うことがあるので数えない
  def exc_mark_same(arm, stmts)
    user = arm[:var]
    return unless user && %w[var cvar].include?(user[:t])

    exc_same_raises(stmts, user[:name]) unless exc_assigned?(stmts, user[:name]) || @exc_closure_writes.include?(user[:name])
  end

  def exc_same_raises(node, name)
    case node
    when nil, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode, Prism::LambdaNode,
         Prism::EnsureNode, Prism::RescueNode
      return
    when Prism::RescueModifierNode then return exc_same_raises(node.expression, name)
    when Prism::CallNode
      args = node.arguments&.arguments
      @exc_same[node] = true if node.name == :raise && node.receiver.nil? && args&.size == 1 &&
                                args[0].is_a?(Prism::LocalVariableReadNode) && args[0].name.to_s == name
    end
    node.compact_child_nodes.each { exc_same_raises(_1, name) }
  end

  # node の中で、ローカル変数 name に代入するか
  def exc_assigned?(node, name)
    !find_nodes(node) { exc_local_write?(_1) && _1.name.to_s == name }.empty?
  end

  def exc_local_write?(node) = node.class.name.match?(/::LocalVariable\w*(Write|Target)Node\z/)

  # rescue の節（変数 arm[:var]、本体のノード stmts、本体を読むブロック）を読み、節と本体を返す
  def exc_handler(arm, stmts, saved)
    if @exc_full
      exc_mark_same(arm, stmts)
      return exc_handler_full(arm, stmts, yield, saved)
    end

    # 節の変数がふつうのローカル変数で、節の中で代入しなければ、それが `$!`
    user = arm[:var]
    own = user && user[:t] == "var" && !exc_assigned?(stmts, user[:name])
    @exc_stack.push({ name: own ? user[:name] : exc_tmp("%ex"), used: false })
    h = yield
    top = @exc_stack.last
    return [arm, exc_private(arm, stmts, h)] if own || !top[:used]

    x = { t: "var", name: top[:name] }
    arm = arm.merge(var: x)
    [arm, exc_private(arm, stmts, user ? exc_seq(exc_assign(user, x), h) : h)]
  ensure
    @exc_stack.pop unless @exc_full
  end

  def exc_assign(target, value)
    { t: { "var" => "assign", "cvar" => "cassign", "ivar" => "ivar_set" }.fetch(target[:t]), name: target[:name], value: }
  end

  def exc_handler_full(arm, stmts, h, saved)
    x = exc_tmp("%ex")
    steps = [err_set(exc_op("catch", { t: "var", name: x }, err_gvar))]
    steps << exc_assign(arm[:var], err_gvar) if arm[:var]
    arm = arm.merge(var: { t: "var", name: x })
    [arm, exc_private(arm, stmts, exc_seq(*steps, exc_restore(h, saved)))]
  end

  # h を評価し、例外で抜けたのでなければ `$!` を saved に戻す。jump_only なら、正常に終わったときも戻さない
  def exc_restore(h, saved, jump_only: false)
    y, j = exc_tmp("%ey"), exc_tmp("%ej")
    off = { t: "assign", name: j, value: { t: "false" } }
    guarded = { t: "rescue", body: jump_only ? exc_seq(h, off) : h, arms: [{ classes: EXC_ANY_PASS, var: { t: "var", name: y } }],
                handlers: [exc_seq(off, { t: "raise_v", value: { t: "var", name: y } })] }
    restore = { t: "if", cond: { t: "var", name: j }, then: err_set({ t: "var", name: saved }), else: { t: "nil" } }
    exc_seq({ t: "assign", name: j, value: { t: "true" } }, { t: "ensure", body: guarded, ensure: restore })
  end

  def exc_ensure(e, saved) = saved ? exc_restore(e, saved, jump_only: true) : e

  # ensure の節の前の本体: 例外で抜けるとき、ensure の節の中の `$!` をその例外にする
  def exc_track(b)
    return b unless @exc_full

    y = exc_tmp("%ey")
    { t: "rescue", body: b, arms: [{ classes: jump_classes(EXC_ANY), var: { t: "var", name: y } }],
      handlers: [exc_seq(err_set(exc_op("catch", { t: "var", name: y }, err_gvar)), { t: "raise_v", value: err_gvar })] }
  end

  # `loop` は StopIteration を捕まえて正常に終わるので、`$!` を戻す。StopIteration の result から印も外す
  def exc_loop(call)
    return call unless @exc_full

    s, v = exc_tmp("%es"), exc_tmp("%ev")
    exc_seq({ t: "assign", name: s, value: err_gvar }, { t: "assign", name: v, value: exc_op("result", call) },
            err_set({ t: "var", name: s }), { t: "var", name: v })
  end

  # `raise`・`rescue` に書ける `A::B` の形の組み込みの例外クラス（いまは `Math::DomainError` だけ）の名前。ほかは nil
  def exc_const_path(node)
    return nil unless node.is_a?(Prism::ConstantPathNode) && node.parent.is_a?(Prism::ConstantReadNode)
    outer = node.parent.name.to_s
    return nil if @module_defs.key?(outer) || @class_names.include?(outer) || @const_names.include?(outer)
    name = "#{outer}::#{node.name}"
    EXC_CLASSES.include?(name) ? name : nil
  end

  def rescue_arm(rc)
    classes = rc.exceptions.map do |c|
      if (path = exc_const_path(c))
        next path
      end
      unless c.is_a?(Prism::ConstantReadNode) && exc_class_name?(c.name.to_s)
        raise Unsupported, "rescue class #{c.is_a?(Prism::ConstantReadNode) ? c.name : c.class} (only builtin exception classes) (#{loc(c)})"
      end
      raise Unsupported, "rescue #{c.name} before its definition (#{loc(c)})" if late_class?(c.name.to_s, c)
      c.name.to_s
    end
    var =
      case rc.reference
      when nil then nil
      when Prism::LocalVariableTargetNode
        { t: cell?(rc.reference.name.to_s, rc.reference.depth) ? "cvar" : "var", name: rc.reference.name.to_s }
      when Prism::InstanceVariableTargetNode
        raise Unsupported, "class instance variable in #{rc.reference.class} (#{loc(rc.reference)})" if singleton_self?
        raise Unsupported, "instance variable assignment outside an instance method (#{loc(rc)})" unless @ctx
        { t: "ivar", name: rc.reference.name.to_s }
      else raise Unsupported, "rescue reference #{rc.reference.class} (#{loc(rc)})"
      end
    { classes: jump_classes(classes), var: }
  end

  # `raise`: `raise "m"`・`raise e`（式の値）、`raise C`・`raise C, m`・`raise C.new`・`raise C.new(m)`（組み込みの例外クラス）
  def raise_node(node)
    kernel_call_check("raise", node)
    raw = node.arguments&.arguments || []
    if raw.empty?
      return exc_op("again", err_gvar) if @exc_full
      return { t: "raise_c", class: "RuntimeError", msg: { t: "str", v: "" } } if @exc_stack.empty?
      return { t: "raise_v", value: err_read }
    end
    cause = raise_cause(node) if raw.size > 1
    raw = raw[0..-2] if cause
    raw.each do |a|
      raise Unsupported, "raise argument #{a.class} (#{loc(a)})" if a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::BlockArgumentNode)
    end
    first = raw[0]
    exc_class = lambda do |c|
      raise Unsupported, "raise #{c.name} (only exception classes) (#{loc(c)})" unless exc_class_name?(c.name.to_s)
      c.name.to_s
    end
    path = exc_const_path(first)
    if path || (first.is_a?(Prism::ConstantReadNode) && class_receiver?(first))
      raise Unsupported, "raise with #{raw.size} arguments (#{loc(node)})" if raw.size > 2
      c = path || exc_class.call(first)
      msg = raw.size == 2 ? expr(raw[1]) : { t: "str", v: c }
      return exc_op("raise_cause", { t: "str", v: c }, msg, expr(cause)) if cause
      return { t: "raise_c", class: c, msg: }
    end
    if first.is_a?(Prism::CallNode) && first.name == :new && first.receiver.is_a?(Prism::ConstantReadNode) &&
       class_receiver?(first.receiver) && first.block.nil?
      raise Unsupported, "raise with #{raw.size} arguments (#{loc(node)})" if raw.size > 1
      c = exc_class.call(first.receiver)
      args = call_args(first)
      return { t: "raise_v", value: expr(first) } if args.size == 2 && ExceptionNames::FAMILY.include?(c) && !cause && !@exc_full
      raise Unsupported, "#{c}.new with #{args.size} arguments (#{loc(first)})" if args.size > 1
      return exc_op("raise_cause", { t: "str", v: c }, args[0] || { t: "nil" }, expr(cause)) if cause
      return { t: "raise_c", class: c, msg: args[0] || { t: "str", v: c } }
    end
    # クラスの値の `raise k, msg` は `raise k.new(msg)`（docs/decisions/2026-12-23-class-hooks.md）
    if !cause && !@exc_full && (raw.size == 2 || (raw.size == 1 && class_like?(first)))
      @raised_values << loc(node) unless raised_exception?(first)
      return { t: "raise_v", value: { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: "%class_new" }] + raw.map { expr(_1) } } }
    end
    raise Unsupported, "raise with #{raw.size} arguments (#{loc(node)})" if raw.size > 1
    return exc_op("raise_cause", { t: "nil" }, expr(first), expr(cause)) if cause
    same = @exc_same.key?(node) || (first.is_a?(Prism::GlobalVariableReadNode) && first.name == :$!)
    return { t: "raise_v", value: err_gvar } if @exc_full && same
    return { t: "raise_v", value: exc_op("raise", expr(first), err_gvar, { t: @exc_bt ? "true" : "false" }) } if @exc_full && !first.is_a?(Prism::StringNode)
    { t: "raise_v", value: expr(first) }
  end

  # `C.is_a?(x)`・`C.nil?` などが、このファイルが C に定義したクラスの関数の呼び出しか。受け手がどのクラスの値か文面から決まらなければ読まない
  def own_class_function?(node)
    name = node.name.to_s
    return false unless @class_fn_names.include?(name)

    r = node.receiver
    return class_function_names(r.name.to_s).include?(name) if r.is_a?(Prism::ConstantReadNode) && @class_names.include?(r.name.to_s)
    raise Unsupported, "#{name} in a program that defines self.#{name} (#{loc(node)})" unless constant_literal?(r)

    false
  end

  # クラスの値にはならないリテラルか
  def constant_literal?(node)
    [Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::SymbolNode, Prism::ArrayNode, Prism::HashNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode].any? { _1 === node }
  end

  # `Enumerator::Chain` などか（このファイルが Enumerator を変えていないとき）
  def enumerator_const?(node)
    node.is_a?(Prism::ConstantPathNode) && node.parent.is_a?(Prism::ConstantReadNode) && node.parent.name == :Enumerator && ENUMERATOR_CLASSES.include?(node.name.to_s) &&
      !@class_names.include?("Enumerator") && !@const_names.include?("Enumerator")
  end

  # `x.is_a?(C)`・`x.kind_of?(C)`。C は組み込みのクラス・モジュール・例外クラスか、このファイルで定義したクラス
  def is_a_node(node)
    raw = node.arguments&.arguments || []
    c = raw[0]
    return { t: "send", recv: expr(c), name: "===", args: [expr(node.receiver)] } if raw.size == 1 && enumerator_const?(c)
    unless raw.size == 1 && c.is_a?(Prism::ConstantReadNode)
      raise Unsupported, "#{node.name} without a single class argument (#{loc(node)})"
    end
    name = c.name.to_s
    if VALUE_KINDS.include?(name) && class_value_name?(name)
      # `x.is_a?(Regexp)` は `Regexp === x`。定数を読んでも何も起きないので、x と順を入れ替えてよい
      class_value_check(c)
      return { t: "send", recv: { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: "%class_const" }, { t: "str", v: name }] }, name: "===", args: [expr(node.receiver)] }
    end
    unless IS_A_CLASSES.include?(name) || EXC_CLASSES.include?(name) || @class_names.include?(name) || @module_defs.key?(name)
      raise Unsupported, "#{node.name}(#{name}) (#{loc(c)})"
    end
    is_a_of(expr(node.receiver), name, c)
  end

  # `v.is_a?(name)`。定数 name の参照 node が、クラスの定義より前に動くかもしれなければ、v の後に定数を読んで NameError を写す
  def is_a_of(v, name, node)
    is_a = { t: "is_a", recv: v, class: name }
    return is_a unless late_class?(name, node)

    read = ->(b) { { t: "seq", first: late_const(name, node), second: { t: b } } }
    { t: "if", cond: is_a, then: read.("true"), else: read.("false") }
  end

  # --- 多重代入（docs/decisions/2026-12-02-symbol-const-masgn.md） ---
  #
  # `a, b = e1, e2` と `a, b = e`。左辺はローカル変数とインスタンス変数だけ（`a[i], b.x`・`*rest`・入れ子の `(a, b)` は読まない）。
  # 意味論の masgn は値を nil にするので、値を使わない位置（stmt の discard）でだけ読む
  def multi_write(node)
    raise Unsupported, "splat in multiple assignment (#{loc(node)})" if node.rest || !node.rights.empty?
    targets = node.lefts.map do |t|
      case t
      when Prism::LocalVariableTargetNode
        { t: cell?(t.name.to_s, t.depth) ? "cvar" : "var", name: t.name.to_s }
      when Prism::InstanceVariableTargetNode
        raise Unsupported, "class instance variable in #{t.class} (#{loc(t)})" if singleton_self?
        raise Unsupported, "instance variable assignment outside an instance method (#{loc(t)})" unless @ctx
        { t: "ivar", name: t.name.to_s }
      else raise Unsupported, "multiple assignment target #{t.class} (#{loc(t)})"
      end
    end
    v = node.value
    values =
      if v.is_a?(Prism::ArrayNode) && v.opening_loc.nil?
        v.elements.map do |e|
          raise Unsupported, "splat in multiple assignment (#{loc(e)})" if e.is_a?(Prism::SplatNode) || e.is_a?(Prism::KeywordHashNode)
          expr(e)
        end
      else
        [expr(v)]
      end
    { t: "masgn", targets:, values: }
  end

  # 値を使う位置の多重代入。右辺が2つ以上で左辺と同じ数、左辺の名前がすべて違う形（`lo, hi = a, b`）だけ読む。
  # Ruby ではその値は右辺を並べた新しい配列で、代入のあとの左辺を並べた配列と同じなので、`a, b = x, y; [a, b]` に読む。
  # 右辺が1つの形（`a, b = e` の値は e そのもの）と、名前が重なる形・数が違う形は読まない
  def multi_write_value(node)
    m = multi_write(node)
    names = m[:targets].map { _1[:name] }
    unless m[:values].size >= 2 && m[:values].size == names.size && names.uniq.size == names.size
      raise Unsupported, "multiple assignment whose value is used (#{loc(node)})"
    end
    { t: "seq", first: m, second: { t: "array", elems: m[:targets].map(&:dup) } }
  end

  def num_lit(node)
    case node
    when Prism::IntegerNode then { t: "int", v: node.value.to_s }
    when Prism::RationalNode
      { t: "new", class: "Rational", args: [{ t: "int", v: node.value.numerator.to_s }, { t: "int", v: node.value.denominator.to_s }] }
    when Prism::ImaginaryNode then { t: "new", class: "Complex", args: [{ t: "int", v: "0" }, num_lit(node.numeric)] }
    else raise Unsupported, "imaginary literal #{node.slice} with a Float part (#{loc(node)})"
    end
  end

  def expr(node)
    # docs/decisions/2026-12-25-int-overflow.md: Spinel が Bignum の型にする計算
    if @exact&.key?(node) && !@marking.equal?(node)
      outer, @marking = @marking, node
      begin
        return GrowthMarks.mark(expr(node))
      ensure
        @marking = outer
      end
    end
    return @safe_recv[node] if @safe_recv.key?(node)
    if @ctx&.dig(:rebind) == :class && (node.class.name.start_with?("Prism::InstanceVariable") || node.is_a?(Prism::DefinedNode))
      return exec_by_self { expr(node) }
    end
    return class_ivar(node) if singleton_self? && node.class.name.start_with?("Prism::InstanceVariable")
    case node
    when Prism::IntegerNode then { t: "int", v: node.value.to_s }
    when Prism::FloatNode then float_lit(node)
    # docs/decisions/2026-12-15-rational-complex.md: `3r`・`2i`・`3ri` は Rational・Complex の new（Float の `1.5r` は読まない）
    when Prism::RationalNode, Prism::ImaginaryNode then num_lit(node)
    when Prism::TrueNode then { t: "true" }
    when Prism::FalseNode then { t: "false" }
    when Prism::NilNode then { t: "nil" }
    # docs/decisions/2026-12-02-symbol-const-masgn.md: Symbol・定数・多重代入
    when Prism::SymbolNode then { t: "sym", v: symbol_name(node) }
    when Prism::ConstantReadNode
      name = node.name.to_s
      # モジュール・クラスの本体の中では、その本体の定数を先に探す（字句のスコープ）
      if @mod && scope_const_names(@mod).include?(name)
        raise Unsupported, "constant #{name} before its assignment in the body (#{loc(node)})" if const_read_early?(name, node) || outer_const_first?(name, node)
        return { t: "const", name: "#{@mod}::#{name}" }
      end
      # クラスの本体の中で、すぐ上のクラスたちの定数を指しうる名前は読まない（Ruby は継承した定数を探す）
      if @mod && @class_nodes.key?(@mod)
        up = @class_parents[@mod]
        seen = [@mod]
        if (m = included_const_module(@mod, name))
          raise Unsupported, "constant #{name} of the included module #{m} (#{loc(node)})"
        end
        while up && !seen.include?(up)
          raise Unsupported, "constant #{name} of the superclass #{up} (#{loc(node)})" if class_const_names(up).include?(name)
          if (m = included_const_module(up, name))
            raise Unsupported, "constant #{name} of the included module #{m} (#{loc(node)})"
          end
          seen << up
          up = @class_parents[up]
        end
      end
      return class_const_value(node) if class_value_name?(name)
      return { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: "%class_const" }, { t: "str", v: name.delete_suffix("__sr_v") }] } if module_value?(name)
      raise Unsupported, "constant #{name} that is not assigned in this file (#{loc(node)})" unless @top_const_names.include?(name)
      { t: "const", name: late_top_const(name, node) }
    # モジュールの定数 `M::K`
    when Prism::ConstantPathNode
      return { t: "const", name: "ARGV" } if argv?(node)

      par = node.parent
      return conv_call("%class_const", { t: "str", v: node.slice }) if enumerator_const?(node)
      if (option = regexp_const(node))
        return option
      end
      return conv_call("%encoding", { t: "str", v: ENCODINGS[node.name.to_s] }) if encoding_const?(node)
      # `Math::PI`・`Math::E` は CRuby の値（M_PI・M_E を double にしたもの）の Float のリテラル
      if math_module?(par) && MATH_CONSTS.key?(node.name.to_s)
        return float_lit_json(MATH_CONSTS[node.name.to_s])
      end
      if float_class?(par)
        name = node.name.to_s
        return float_lit_json(FLOAT_CONSTS[name]) if FLOAT_CONSTS.key?(name)
        return { t: "binop", op: "/", lhs: float_lit_json("0.0"), rhs: float_lit_json("0.0") } if name == "NAN"
        return { t: "int", v: FLOAT_INT_CONSTS[name].to_s } if FLOAT_INT_CONSTS.key?(name)
      end
      unless par.is_a?(Prism::ConstantReadNode) && (@module_defs.key?(par.name.to_s) || @class_nodes.key?(par.name.to_s)) &&
             scope_const_names(par.name.to_s).include?(node.name.to_s)
        raise Unsupported, "constant path #{node.slice} (only M::K for a constant K assigned in the body of module or class M) (#{loc(node)})"
      end
      { t: "const", name: "#{par.name}::#{node.name}" }
    when Prism::ConstantWriteNode
      name = node.name.to_s
      raise Unsupported, "#{record_label(node.value)} outside a top-level constant assignment (#{loc(node)})" if record_call?(node.value)
      if @class_names.include?(name) || (CoreMethods::CONSTANTS.include?(name) && !(@uses_ruby && SourceRewrite::RubyConstantPass::NAMES.include?(node.name)))
        raise Unsupported, "constant #{name} that names a class or a builtin constant (#{loc(node)})"
      end
      { t: "const_set", name:, value: expr(node.value) }
    when Prism::MultiWriteNode then multi_write_value(node)
    when Prism::GlobalVariableReadNode
      case node.name
      when :$~ then last_match_read(node)
      when :$! then err_read
      when :$* then { t: "const", name: "ARGV" }
      else gvar_read(node)
      end
    # docs/decisions/2026-12-13-regexp.md: 正規表現のリテラルと、`$1`・`$&`・`` $` ``・`$'`
    when Prism::RegularExpressionNode then regexp_lit(node)
    when Prism::InterpolatedRegularExpressionNode then regexp_interp(node)
    when Prism::NumberedReferenceReadNode
      last_match_read(node)
      { t: "if", cond: { t: "var", name: "$~" }, then: { t: "send", recv: { t: "var", name: "$~" }, name: "[]", args: [{ t: "int", v: node.number.to_s }] },
        else: { t: "nil" } }
    when Prism::BackReferenceReadNode
      last_match_read(node)
      m = { "$&" => "to_s", "$`" => "pre_match", "$'" => "post_match" }[node.name.to_s]
      raise Unsupported, "back reference #{node.name} (#{loc(node)})" unless m
      { t: "if", cond: { t: "var", name: "$~" }, then: { t: "send", recv: { t: "var", name: "$~" }, name: m, args: [] }, else: { t: "nil" } }
    when Prism::GlobalVariableWriteNode
      # `$~ = v`。v が nil か MatchData であることは、source_rewrite_regexp.rb が置く式が確かめる
      next_match = node.name == :$~
      last_match_read(node) if next_match
      next_match ? { t: "assign", name: "$~", value: expr(node.value) } : gvar_write(node, expr(node.value))
    when Prism::GlobalVariableOperatorWriteNode
      gvar_write(node, op_apply(op_assign_name(node), gvar_read(node), expr(node.value)))
    when Prism::GlobalVariableOrWriteNode then { t: "or", lhs: gvar_read(node), rhs: gvar_write(node, expr(node.value)) }
    when Prism::GlobalVariableAndWriteNode then { t: "and", lhs: gvar_read(node), rhs: gvar_write(node, expr(node.value)) }
    when Prism::LocalVariableReadNode
      cell?(node.name.to_s, node.depth) ? { t: "cvar", name: node.name.to_s } : { t: "var", name: node.name.to_s }
    when Prism::LocalVariableWriteNode
      tag = cell?(node.name.to_s, node.depth) ? "cassign" : "assign"
      { t: tag, name: node.name.to_s, value: expr(node.value) }
    when Prism::LambdaNode then proc_lit(node, true)
    # docs/decisions/2026-12-01-logic-case.md: `&&`・`||`（`and`・`or`）と、複合代入
    when Prism::AndNode then { t: "and", lhs: expr(node.left), rhs: expr(node.right) }
    when Prism::OrNode then { t: "or", lhs: expr(node.left), rhs: expr(node.right) }
    when Prism::LocalVariableOperatorWriteNode, Prism::LocalVariableOrWriteNode, Prism::LocalVariableAndWriteNode,
         Prism::InstanceVariableOperatorWriteNode, Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableAndWriteNode
      var_op_write(node)
    when Prism::IndexOperatorWriteNode, Prism::CallOperatorWriteNode then re_index_check(node, node.is_a?(Prism::IndexOperatorWriteNode) ? node.arguments&.arguments || [] : []) || call_op_write(node)
    when Prism::IndexOrWriteNode, Prism::IndexAndWriteNode then re_index_check(node, node.arguments&.arguments || []) || index_logic_write(node)
    when Prism::CaseNode then case_node(node)
    when Prism::CaseMatchNode then case_match_node(node)
    when Prism::MatchRequiredNode then match_required_node(node)
    when Prism::MatchPredicateNode then match_predicate_node(node)
    when Prism::ParenthesesNode then node.body.nil? ? { t: "nil" } : guarded_arm(node) || body(node.body)
    # rescue / else / ensure のない `begin ... end` は文の並びをまとめるだけ（括弧と同じ）
    # rescue / ensure のついた begin
    when Prism::BeginNode
      if node.rescue_clause || node.else_clause || node.ensure_clause
        begin_node(node)
      else
        body(node.statements)
      end
    # `x rescue y`: StandardError を捕まえる
    when Prism::RescueModifierNode
      saved = exc_saved_name
      b = expr(node.expression)
      arm, h = exc_handler({ classes: jump_classes([]), var: nil }, node.rescue_expression, saved) { expr(node.rescue_expression) }
      exc_save(saved, { t: "rescue", body: b, arms: [arm], handlers: [h] })
    when Prism::StatementsNode then stmts(node.body)
    when Prism::IfNode then if_node(node)
    when Prism::UnlessNode
      { t: "if", cond: expr(node.predicate), then: else_branch(node.else_clause), else: body(node.statements) }
    when Prism::CallNode then late_stop(node) { call(node) }
    when Prism::WhileNode
      # docs/decisions/2026-12-01-do-while-round15.md: `begin ... end while c` は本体を先に1回実行する形（do_while）
      return do_while(node, with_jump(nil) { expr(node.predicate) }) if node.begin_modifier?
      # 条件の中の next / break は入れない。本体の値は使わない
      { t: "while", cond: with_jump(nil) { expr(node.predicate) }, body: with_jump(:while) { body(node.statements, discard: true) } }
    when Prism::UntilNode
      # docs/decisions/2026-12-01-range-until.md: `until c ... end`（修飾子の `b until c` も）は `while !c ... end`。
      # `!` は BasicObject#! で再定義できないので、Ruby の until と同じ意味になる。`begin ... end until c` も同じ
      cond = { t: "not", arg: with_jump(nil) { expr(node.predicate) } }
      return do_while(node, cond) if node.begin_modifier?
      { t: "while", cond:, body: with_jump(:while) { body(node.statements, discard: true) } }
    when Prism::RangeNode
      # `a..b`・`a...b`。端のない Range（`1..`・`..5`）は書かれていない端を nil にして読む
      # （Ruby の `1..` は `1..nil` と同じ Range を作る）。両端のない `(..)` は読まない
      raise Unsupported, "range without both ends (#{loc(node)})" if node.left.nil? && node.right.nil?
      { t: "range", lo: node.left ? expr(node.left) : { t: "nil" }, hi: node.right ? expr(node.right) : { t: "nil" },
        excl: node.exclude_end? }
    when Prism::NextNode then jump_node(node, "next")
    when Prism::RetryNode then retry_node(node)
    when Prism::BreakNode then jump_node(node, "break")
    when Prism::ReturnNode then return_node(node)
    when Prism::StringNode then string_literal(node)
    when Prism::SourceFileNode then { t: "str", v: program_file(node) }
    when Prism::InterpolatedStringNode
      # 並べたリテラル `"a" "b"` は、1つのリテラル
      return { t: "str", v: node.parts.map { string_value(_1) }.join } if node.parts.all?(Prism::StringNode)
      return bare_interp(node) if bare_interp?(node)
      { t: "interp", parts: node.parts.map { |part| interp_part(part) } }
    when Prism::SuperNode, Prism::ForwardingSuperNode then super_node(node)
    when Prism::SelfNode
      raise Unsupported, "self outside an instance method (#{loc(node)})" unless @ctx
      return exec_by_self { expr(node) } if @ctx[:rebind] == :class
      return class_self(node) if class_self?
      raise Unsupported, "a module as a value (#{loc(node)})" if singleton_self?
      { t: "self" }
    when Prism::InstanceVariableReadNode
      raise Unsupported, "instance variable outside an instance method (#{loc(node)})" unless @ctx
      read = { t: "ivar", name: node.name.to_s }
      # クラスの `@x` は定数に読んでいるので、self がクラスに替わったブロックからは読めない
      @ctx[:rebind] && @self_ivars.include?(node.name) ? exec_if(%w[Class], exec_oom("#{node.name} of a class in a block given to instance_eval"), read) : read
    when Prism::DefinedNode
      # `defined?(@x)` だけ。いまのオブジェクトに @x を代入していれば "instance-variable"、なければ nil。
      # 意味論の内部のメソッド `self.%ivar_defined("@x")`（objIntrospectO。docs/decisions/2026-12-16-object-introspect.md）
      v = node.value
      v = v.body.body[0] while v.is_a?(Prism::ParenthesesNode) && v.body.is_a?(Prism::StatementsNode) && v.body.body.size == 1
      raise Unsupported, "defined? of #{v.class} (only an instance variable) (#{loc(node)})" unless v.is_a?(Prism::InstanceVariableReadNode)
      raise Unsupported, "instance variable outside an instance method (#{loc(node)})" unless @ctx
      raise Unsupported, "defined? of a class instance variable (#{loc(node)})" if singleton_self?
      { t: "send", recv: { t: "self" }, name: "%ivar_defined", args: [{ t: "str", v: v.name.to_s }] }
    when Prism::InstanceVariableWriteNode
      # インスタンスメソッドの中だけ。initialize の外で書くクラスはヒープに置く（意味論の ClassDef.mutable）
      raise Unsupported, "instance variable assignment outside an instance method (#{loc(node)})" unless @ctx
      { t: "ivar_set", name: node.name.to_s, value: expr(node.value) }
    when Prism::YieldNode
      # ブロックを渡されたメソッドの中の yield。トップレベルの yield は Prism が構文エラーにする
      # Proc の本体と `&blk` を受け取るメソッドの中では読まない
      raise Unsupported, "yield inside a proc (#{loc(node)})" if @in_proc
      raise Unsupported, "yield in a method with a &block parameter (#{loc(node)})" if @in_blk_method
      { t: "yield", args: (node.arguments&.arguments || []).map { |a|
        raise Unsupported, "yield argument #{a.class} (#{loc(a)})" if a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::BlockArgumentNode)
        expr(a)
      } }
    when Prism::ArrayNode
      { t: "array", elems: node.elements.map { |e|
        raise Unsupported, "array element #{e.class} (#{loc(e)})" if e.is_a?(Prism::SplatNode) || e.is_a?(Prism::KeywordHashNode)
        expr(e)
      } }
    when Prism::HashNode then hash_lit(node)
    # docs/decisions/2026-12-13-regexp-more.md: `/(?<x>…)/ =~ s` は名前つきの組をローカル変数に入れる
    when Prism::MatchWriteNode then match_write(node)
    when Prism::ForNode then for_node(node)
    else raise Unsupported, "#{node.class} (#{loc(node)})"
    end
  end

  # docs/decisions/2026-12-07-safe-nav-for.md: `for x in c ... end` は `c.each { |%for| x = %for; ... }` に読む（信頼する基盤）。
  # for は新しいスコープを作らないので、x と本体で代入した変数は外の変数のまま（ブロックの中だけの変数は `%for` だけ）。
  # 一度も回らなかったときに x を読むと nil になるのは、意味論の「代入されていない変数は nil」と同じ。
  # `for a, b in c` は引数2つのブロック `|%for0, %for1|` の値を a・b に代入する（ブロックと同じく配列を分解する）
  def for_node(node)
    # `def each(&k)` は Proc を待つ（書き換えの ForPass が、ブロックを書いた呼び出しに直す）
    if @blk_methods.include?("each") && !(node.collection.is_a?(Prism::RangeNode) || node.collection.is_a?(Prism::ArrayNode) || (node.collection.is_a?(Prism::ParenthesesNode) && node.collection.body&.body&.last.is_a?(Prism::RangeNode)))
      raise Unsupported, "for over a value whose each may take &blk (#{loc(node)})"
    end
    recv = expr(node.collection)
    targets =
      case node.index
      when Prism::LocalVariableTargetNode then [node.index]
      when Prism::MultiTargetNode
        raise Unsupported, "splat in a for variable (#{loc(node.index)})" if node.index.rest || !node.index.rights.empty?
        node.index.lefts
      else raise Unsupported, "for variable #{node.index.class} (#{loc(node.index)})"
      end
    targets.each do |t|
      raise Unsupported, "for variable #{t.class} (#{loc(t)})" unless t.is_a?(Prism::LocalVariableTargetNode)
    end
    ps = targets.size == 1 ? ["%for"] : targets.each_index.map { |i| "%for#{i}" }
    user = @class_methods.include?("each")
    main = with_jump(:block) { body(node.statements, discard: !user) }
    b = targets.zip(ps).reverse.reduce(main) do |acc, (t, p)|
      tag = cell?(t.name.to_s, t.depth) ? "cassign" : "assign"
      { t: "seq", first: { t: tag, name: t.name.to_s, value: { t: "var", name: p } }, second: acc }
    end
    { t: "send_block", recv:, name: "each", args: [], params: ps, locals: ps + @repeated_procs.within[node], body: b }
  end

  # docs/decisions/2026-12-23-string-encoding.md: `Encoding::UTF_8` などの定数と、その Encoding の名前
  ENCODINGS = { "UTF_8" => "UTF-8", "US_ASCII" => "US-ASCII", "ASCII" => "US-ASCII", "ASCII_8BIT" => "ASCII-8BIT",
                "BINARY" => "ASCII-8BIT" }.freeze

  def encoding_const?(node)
    node.parent.is_a?(Prism::ConstantReadNode) && node.parent.name == :Encoding && ENCODINGS.key?(node.name.to_s) &&
      !@module_defs.key?("Encoding") && !@class_nodes.key?("Encoding")
  end

  def conv_call(kind, *args) = { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: kind }, *args] }

  # `x.force_encoding(Encoding::UTF_8)`・`x.encode(Encoding::UTF_8)` の引数を、その Encoding の名前の String に置き換える
  def encoding_name_args(node)
    as = node.arguments&.arguments || []
    return unless %i[force_encoding encode].include?(node.name) && node.receiver && as.size == 1 && as[0].is_a?(Prism::ConstantPathNode) &&
                  encoding_const?(as[0]) && !@class_methods.include?(node.name.to_s)
    { t: "send", recv: expr(node.receiver), name: node.name.to_s, args: [{ t: "str", v: ENCODINGS[as[0].name.to_s] }] }
  end

  # `x.encoding`・`x.external_encoding`。x の String の種類が文面から言い切れるときだけ、種類を添えた `%string_encoding` に読む
  # （ASCII だけの中身のときに答える名前。実行時の中身が ASCII だけでなければ、中身から決まる）。言い切れなければ nil で、
  # ふつうの呼び出しに読む（ASCII だけの中身なら意味論の対象外）。x が String でない値のときは、いつもふつうの呼び出し
  def encoding_call(node)
    return if @enc_root.nil? || node.safe_navigation? || @safe_recv.key?(node.receiver)
    @enc_info ||= StringEncoding.new(@enc_root)
    kind = @enc_info.of(node.receiver) or return
    # `["ab"].pack("m")` などは、CRuby では US-ASCII、Spinel では ASCII-8BIT
    return if kind == :a && binary_text?
    if node.name == :external_encoding
      return unless kind == :u && @required.include?("stringio")
      return encoding_guard(node, "StringIO") { |_| conv_call("%string_encoding", { t: "str", v: "UTF-8" }, { t: "str", v: "" }) }
    end
    # `r.to_s.encoding`: r が String か、`to_s` が US-ASCII になる組み込みの値のとき
    return conv_call("%to_s_encoding", expr(node.receiver.receiver)) if kind == :to_s
    # `xs.join.encoding`: 空なら（配列が空かもしれないので）ふつうの呼び出し
    if kind == :join
      x = { t: "var", name: "%enc#{@enc_tmp += 1}" }
      return { t: "if", cond: { t: "send", recv: { t: "assign", name: x[:name], value: expr(node.receiver) }, name: "empty?", args: [] },
               then: { t: "send", recv: x, name: "encoding", args: [] }, else: conv_call("%string_encoding", { t: "str", v: "UTF-8" }, x) }
    end
    name = { t: "str", v: { u: "UTF-8", a: "US-ASCII", b: "ASCII-8BIT", chr: "US-ASCII" }.fetch(kind) }
    return conv_call("%string_encoding", name, expr(node.receiver)) if @enc_info.string?(node.receiver)
    encoding_guard(node, "String") { |x| conv_call("%string_encoding", name, x) }
  end

  # `s.append_as_bytes(...)`・`s.setbyte(i, b)`・`s << 233`: s が UTF-8 の String だと作り方から言い切れるときは、そのことを添えた
  # `s.%utf8("append_as_bytes", ...)` に読む。ASCII だけの中身では、UTF-8 と、US-ASCII（`1.to_s`）・ASCII-8BIT（`String.new`）の
  # どれかで結果が変わるのに、意味論の String はそれを区別しないため（docs/decisions/2026-12-24-byte-literals.md）
  def utf8_write(node)
    return if @enc_root.nil? || node.safe_navigation? || @safe_recv.key?(node.receiver) || @class_methods.include?(node.name.to_s)
    args = node.arguments&.arguments || []
    return if args.empty? || args.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) } || node.block
    @enc_info ||= StringEncoding.new(@enc_root)
    return unless @enc_info.of(node.receiver) == :u && @enc_info.string?(node.receiver)
    # 128 未満の Integer のリテラルと String を足す `<<` は、ふつうに読んでも同じ
    return if node.name == :<< && !(args[0].is_a?(Prism::IntegerNode) ? args[0].value >= 128 : @enc_info.number?(args[0]))
    { t: "send", recv: expr(node.receiver), name: "%utf8", args: [{ t: "str", v: node.name.to_s }, *args.map { expr(_1) }] }
  end

  CASE_OPTIONS = %i[upcase downcase capitalize swapcase upcase! downcase! capitalize! swapcase!].to_set.freeze

  # `s.upcase(:turkic)`: CRuby の `:turkic` は US-ASCII の String（`1.0.to_s` など）には効かない。s が UTF-8 の String だと作り方から
  # 言い切れなければ、引数を `%case_opt` に通す（CRuby モードで、ASCII だけの中身の結果が決まらないときに対象外にする）
  def case_option_call(node)
    return if @enc_root.nil? || node.receiver.nil? || node.safe_navigation? || @safe_recv.key?(node.receiver)
    args = node.arguments&.arguments || []
    return if args.empty? || node.block || node.receiver.is_a?(Prism::SymbolNode)
    own = @class_methods.include?(node.name.to_s)
    # String が持つことになる自作の定義と、自作のクラスの self には、引数をそのまま渡す
    return if own && node.receiver.is_a?(Prism::SelfNode)
    return if own && %w[String Comparable Object Kernel BasicObject].any? { |c| @class_nodes.key?(c) || @module_defs.key?(c) }
    return if args.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) } || args.all? { |a| a.is_a?(Prism::SymbolNode) && a.unescaped != "turkic" }
    @enc_info ||= StringEncoding.new(@enc_root)
    return if @enc_info.of(node.receiver) == :u && @enc_info.string?(node.receiver)
    return if own_class_function?(node)
    guarded = { t: "send", recv: expr(node.receiver), name: node.name.to_s, args: args.map { conv_call("%case_opt", expr(_1)) } }
    return guarded if !own || @enc_info.string?(node.receiver)
    # 同じ名前のメソッドを持つ自作のクラスの値かもしれなければ、String のときだけ通す
    raise Unsupported, "#{node.name}(:turkic) of a value that may be a String (#{loc(node)})" unless [Prism::LocalVariableReadNode, Prism::InstanceVariableReadNode].any? { node.receiver.is_a?(_1) }

    { t: "if", cond: { t: "is_a", recv: expr(node.receiver), class: "String" }, then: guarded, else: guarded.merge(args: args.map { expr(_1) }) }
  end

  # 値がいつも同じオブジェクトになる2つの式か。同じ変数を2回読む式と、その `string`（MatchData と StringIO。どちらも自分の String を返す）
  def same_object?(a, b)
    return same_variable?(a, b) unless a.is_a?(Prism::CallNode) && a.name == :string && b.is_a?(Prism::CallNode) && b.name == :string

    [a, b].none? { _1.arguments || _1.block || _1.safe_navigation? } && !@class_methods.include?("string") && !@singleton_names.include?("string") && same_variable?(a.receiver, b.receiver)
  end

  # Integer なら自分を返すメソッド
  INTEGER_SELF = %i[numerator ord to_i to_int itself floor ceil round truncate +@].freeze

  # `x.numerator.equal?(x)` か `x.equal?(x.numerator)` の x
  def integer_self(a, b)
    [[a, b], [b, a]].each do |call, x|
      return x if call.is_a?(Prism::CallNode) && INTEGER_SELF.include?(call.name) && call.arguments.nil? && call.block.nil? && call.receiver &&
                  !call.safe_navigation? && same_variable?(call.receiver, x) &&
                  !(@class_methods.include?(call.name.to_s) && %w[Integer Numeric Comparable Object Kernel].any? { |c| @class_nodes.key?(c) || @module_defs.key?(c) })
    end
    nil
  end

  # 同じ変数（か self）を2回読む式か。間に何も動かないので、同じオブジェクト
  def same_variable?(a, b)
    case a
    when Prism::SelfNode then b.is_a?(Prism::SelfNode)
    when Prism::LocalVariableReadNode, Prism::InstanceVariableReadNode, Prism::ConstantReadNode then a.class == b.class && a.name == b.name
    else false
    end
  end

  # ASCII-8BIT の String を、意味論がバイト列でなく書き換えのない値 `.str` にしうる呼び出しがあるか。ASCII だけの中身でも encoding が
  # ASCII-8BIT なので、Spinel モードの `encoding` が UTF-8 と答えてはいけない（docs/decisions/2026-12-27-object-identity.md）
  def binary_text?
    return @binary_text unless @binary_text.nil?

    # 書き換えは `pack` などの名前を変えるので、書き換えの前の文面を見る
    calls = nodes_of(Prism.parse(@growth_source).value).grep(Prism::CallNode)
    names = calls.map { _1.name.to_s }.to_set
    args = ->(c) { c.arguments&.arguments || [] }
    # バイト列の String を作るもの。`format`・`%` は、それを入れると ASCII-8BIT になる
    bytes = names.intersect?(%w[b force_encoding pack read binread setbyte].to_set) || @growth_source.b.match?(/BINARY|ASCII.8BIT/i)
    @binary_text = calls.any? { |c| %i[unpack unpack1].include?(c.name) && !(args.(c)[0].is_a?(Prism::StringNode) && args.(c)[0].unescaped.match?(/\A[CcSsLlQqJjNnVvEeFfDdGgwx@X\d*<>!_ ]+\z/)) } ||
                   names.intersect?(%w[readpartial read_nonblock sysread random_bytes].to_set) ||
                   (names.include?("load") && @growth_source.include?("Marshal")) ||
                   calls.any? do |c|
                     (c.name == :pack && !(args.(c)[0].is_a?(Prism::StringNode) && args.(c)[0].unescaped.match?(/\A[^mMu]+\z/))) ||
                       (c.name == :read && !args.(c).empty?) ||
                       (!byte_new? && c.name == :new && c.receiver.is_a?(Prism::ConstantReadNode) && c.receiver.name == :String && args.(c).none? { !_1.is_a?(Prism::KeywordHashNode) }) ||
                       (bytes && (%i[format sprintf].include?(c.name) || (c.name == :% && !text_free_mod?(c, args.(c)[0]))))
                   end
  end

  # 引数のない `String.new` を、バイト列の String に読むか
  def byte_new? = @growth_source.b.match?(/encoding|append_as_bytes|setbyte/) && !@class_methods.include?("force_encoding")

  # ASCII だけの文字列がいつも UTF-8 だと、Spinel モードの意味論に伝えるか（docs/decisions/2027-01-01-string-sharing.md の `%ascii_utf8`）。
  # ASCII でない文字かバイトを足しうるファイルだけ
  def ascii_utf8? = code_source.match?(/append_as_bytes|setbyte|<<|concat|insert|replace|prepend/) && code_source.match?(/append_as_bytes|setbyte|encod|\b(?:1[3-9]\d|12[89]|[2-9]\d\d|\d{4,}|0x\h{2,})\b/i) && !@foreign && !binary_text?

  # 行末までのコメントを除いた文面
  def code_source = @growth_source.b.gsub(/(?:^|\s)#(?![{$@]).*/n, "")

  # 引数の String を値に入れない `a % b`（数の剰余と、`%s` などのない書式）
  def text_free_mod?(call, arg)
    return !call.receiver.unescaped.match?(/%[^a-zA-Z%]*[scp<{]/) if call.receiver.is_a?(Prism::StringNode)

    [call.receiver, arg].any? { |n| n.is_a?(Prism::IntegerNode) || n.is_a?(Prism::FloatNode) }
  end

  # `x.is_a?(cls) ? (ブロックの値) : x.encoding`。x は1回だけ評価する
  def encoding_guard(node, cls)
    recv = expr(node.receiver)
    x = first = recv
    unless recv[:t] == "var"
      x = { t: "var", name: "%enc#{@enc_tmp += 1}" }
      first = { t: "assign", name: x[:name], value: recv }
    end
    { t: "if", cond: { t: "is_a", recv: first, class: cls }, then: yield(x), else: { t: "send", recv: x, name: node.name.to_s, args: [] } }
  end

  # docs/decisions/2026-12-07-safe-nav-for.md: `r&.m(args)` は `(%sn = r).is_a?(NilClass) ? nil : %sn.m(args)` に読む
  # （信頼する基盤）。引数とブロックは r が nil でないときだけ評価する。`false&.m` は m を呼ぶ（nil だけを調べる）。
  # 呼び出しの読み方は `&.` のない形と同じで、レシーバの式だけを変数 `%sn<i>` に置き換える。
  # 読んだ形のレシーバがその変数でないもの（定数のレシーバ、chunk などレシーバの形を見て読む呼び出し）は読まない
  def safe_nav_call(node)
    var = { t: "var", name: "%sn#{@safe_count}" }
    @safe_count += 1
    recv = expr(node.receiver)
    @safe_recv[node.receiver] = var
    inner = call(node)
    raise Unsupported, "safe navigation (#{loc(node)})" unless inner.is_a?(Hash) && inner[:recv] == var
    { t: "if", cond: { t: "is_a", recv: { t: "assign", name: var[:name], value: recv }, class: "NilClass" },
      then: { t: "nil" }, else: inner }
  ensure
    @safe_recv.delete(node.receiver)
  end

  # --- 複合代入（docs/decisions/2026-12-01-logic-case.md） ---
  #
  # Ruby の定義どおりに読み替える（意味論に新しい形は足さない）:
  #   x op= e  → x = x op e      x ||= e → x || (x = e)      x &&= e → x && (x = e)
  # （ローカル変数とインスタンス変数。`x` の読み出しは1回で、副作用がない）
  # ビット演算の複合代入 `x &= e` などは、二項演算ではなく左辺へのメソッドの呼び出し `x = x.&(e)` に読む
  # （`&` などは BINOPS にない。docs/decisions/2026-12-11-int-bits.md）
  OP_ASSIGN = %w[+ - * / %].freeze
  SEND_OP_ASSIGN = %w[& | ^ << >> **].freeze

  def op_assign_name(node)
    op = node.binary_operator.to_s
    raise Unsupported, "compound assignment #{op}= (#{loc(node)})" unless OP_ASSIGN.include?(op) || SEND_OP_ASSIGN.include?(op)
    op
  end

  # 複合代入の右辺の `lhs op rhs`
  # 複合代入 `x op= e` の `x op e` も、二項演算の `x op e` と同じ形に読む（Rational・Time などを使うプログラムでは op_call）
  def op_apply(op, lhs, rhs)
    SEND_OP_ASSIGN.include?(op) ? { t: "send", recv: lhs, name: op, args: [rhs] } : binop_node(op, lhs, rhs)
  end

  # `e + f` の e か f が、ブロックなしの呼び出しか、それを入れた変数か（`Enumerator#+`）
  def adds_enumerators?
    return @adds_enumerators unless @adds_enumerators.nil?

    held = []
    made = lambda do |n|
      n = n.is_a?(Prism::ParenthesesNode) ? n.body : n.body.last while n.is_a?(Prism::ParenthesesNode) || n.is_a?(Prism::StatementsNode)
      n.is_a?(Prism::LocalVariableReadNode) && held.include?(n.name) ||
        n.is_a?(Prism::CallNode) && n.block.nil? && !n.receiver.nil? && (SourceRewrite::EnumForPass::ENUMERABLES.include?(n.name) || %i[to_enum enum_for chain with_index].include?(n.name)) ||
        n.is_a?(Prism::CallNode) && n.receiver.nil? && %i[__sr_new_chain __sr_new_product].include?(n.name)
    end
    writes = find_nodes(@pass_root, Prism::LocalVariableWriteNode) { |n| n.is_a?(Prism::LocalVariableWriteNode) }
    while (more = writes.select { |n| !held.include?(n.name) && made.(n.value) }).any?
      held |= more.map(&:name)
    end
    @adds_enumerators = find_nodes(@pass_root, Prism::CallNode) { |n|
      n.is_a?(Prism::CallNode) && n.name == :+ && [n.receiver, *n.arguments&.arguments].any?(&made)
    }.any?
  end

  # 二項演算子の呼び出し。Comparable を include するクラスがあるプログラムでは比較の演算子を、Set・Time・Rational・Complex を
  # 使うプログラムではそれぞれの演算子を、左辺のメソッドの呼び出し（op_call）に読む
  def binop_node(op, lhs, rhs)
    # `==` を定義したクラスのあるプログラムでは、`!=` は `==` を呼んで否定する（`BasicObject#!=`）
    return { t: "op_call", op:, lhs:, rhs: } if @own_eq && op == "=="
    return { t: "not", arg: { t: "op_call", op: "==", lhs:, rhs: } } if @own_eq && op == "!="
    lhs = format_receiver(lhs, rhs) if op == "%"
    call = (@comparable && CMP_OPS.include?(op)) || ((@uses_set || @uses_time) && SET_OPS.include?(op)) ||
           (@uses_num && NUM_OPS.include?(op))
    node = ->(l, r) { { t: call ? "op_call" : "binop", op:, lhs: l, rhs: r } }
    # `Range#%` は `step` と同じ数の列を作る。二項演算はヒープを持たないので、左辺が Range かもしれなければ動かして分ける
    if op == "%" && held_ranges? && !%w[int float str interp array hash binop neg].include?(lhs[:t])
      split = ->(l, r) { { t: "if", cond: { t: "is_a", recv: l, class: "Range" }, then: { t: "send", recv: l, name: "%range_mod", args: [r] }, else: node.(l, r) } }
      # 変数 % 整数のリテラルは、何度読んでも同じなので、そのまま書く
      return lhs[:t] == "var" && rhs[:t] == "int" ? split.(lhs, rhs) : with_held(lhs, rhs, &split)
    end
    # クラスの値の `k < A` は `Class#<` を呼ぶ。二項演算はクラスを比べないので、左辺がクラスかを動かして分ける
    if %w[< <= > >=].include?(op) && [lhs, rhs].any? { class_value_json?(_1) }
      return with_held(lhs, rhs) { |l, r| { t: "if", cond: { t: "is_a", recv: l, class: "Class" }, then: { t: "send", recv: l, name: op, args: [r] }, else: node.(l, r) } }
    end
    return node.(lhs, rhs) unless op == "+" && adds_enumerators?

    # `Enumerator#+` は受け手のメソッドを呼ぶ。ほかの受け手は、ふつうの `+`
    with_held(lhs, rhs) do |l, r|
      { t: "if", cond: { t: "is_a", recv: l, class: "Enumerator" }, then: { t: "send", recv: l, name: "+", args: [r] }, else: node.(l, r) }
    end
  end

  # 値がクラスの定数になる形か（かっこの中の文の並びと代入は、最後の値を見る）
  def class_value_json?(e)
    case e[:t]
    when "assign" then class_value_json?(e[:value])
    when "seq" then class_value_json?(e[:second])
    when "send" then e[:name] == "%conv" && e[:args].size == 2 && e[:args][0] == { t: "str", v: "%class_const" }
    else false
    end
  end

  # その場で使い切らない Range の値を作る書き方があるか。呼び出しの受け手・`[]` の引数・`when` の模様・`for` の列に書いた Range は、
  # `%` の左辺に届かない。`%` を持つクラスか、Range を継承したクラスがあれば、これまでどおり二項演算に読む
  def held_ranges?
    return @held_ranges unless @held_ranges.nil?

    used = Set.new.compare_by_identity
    bare = ->(n) { n = n.body.body.last while n.is_a?(Prism::ParenthesesNode) && n.body.is_a?(Prism::StatementsNode) && n.body.body.any?; n }
    nodes = nodes_of(@pass_root)
    nodes.each do |n|
      case n
      when Prism::CallNode
        used << bare.(n.receiver) if n.receiver && !%i[tap then yield_self itself dup clone freeze].include?(n.name)
        n.arguments&.arguments&.each { used << bare.(_1) } if n.name == :[]
      when Prism::WhenNode then n.conditions.each { |c| used << bare.(c) }
      when Prism::InNode then nodes_of(n.pattern).each { used << _1 }
      when Prism::ForNode then used << bare.(n.collection)
      end
    end
    own = nodes.any? { |n| n.is_a?(Prism::ClassNode) && n.superclass&.slice&.delete_prefix("::") == "Range" }
    made = ->(n) { n.is_a?(Prism::RangeNode) || n.is_a?(Prism::CallNode) && n.name == :new && n.receiver&.slice&.delete_prefix("::") == "Range" }
    @held_ranges = !own && !@class_methods.include?("%") && nodes.any? { made.(_1) && !used.include?(_1) }
  end

  # 式を順に1度だけ評価して内部の変数に入れ、その変数を読む式を渡す
  def with_held(*exprs)
    names = exprs.map { "%held_#{@held_count = @held_count.to_i + 1}" }
    names.zip(exprs).reverse.inject(yield(*names.map { |name| { t: "var", name: } })) do |rest, (name, value)|
      { t: "seq", first: { t: "assign", name:, value: }, second: rest }
    end
  end

  # 数の列（ArithmeticSequence）を作る書き方があるか
  def makes_sequences?
    @makes_sequences = find_nodes(@pass_root, Prism::CallNode) { |n| n.is_a?(Prism::CallNode) && n.block.nil? && (n.name == :step || n.name == :% && literal_receiver(n.receiver).is_a?(Prism::RangeNode)) }.any? if @makes_sequences.nil?
    @makes_sequences
  end

  # 引数もブロックもない `xs.rindex`・`h.transform_keys` は、受け手が組み込みの cls なら Enumerator
  BARE_ENUMERATORS = { "rindex" => "Array", "transform_keys" => "Hash" }.freeze

  # 配列を渡す `fmt % ary` の左辺。`%` の二項演算が配列の中身を読むのは、左辺がヒープの String のときだけなので、右辺が
  # 配列かもしれず、左辺が文字列かもしれないなら、左辺を `dup` する（数なら同じ値で、ほかの値は `%` の NoMethodError が同じ）。右辺を評価する間に左辺の文字列を書き換えられる形は、`dup` だと
  # 違う値になるので対象にしない。docs/decisions/2026-12-24-binary-keys-symbols.md
  def format_receiver(lhs, rhs)
    literal = %w[str interp].include?(lhs[:t])
    array = rhs[:t] == "array" || (rhs[:t] == "var" && @array_vars.include?(rhs[:name]))
    return lhs if !array || %w[int float].include?(lhs[:t]) || %w[% dup initialize_copy].any? { @class_methods.include?(_1) }
    return { t: "send", recv: lhs, name: "%str_new", args: [] } if literal
    quiet?(rhs) ? { t: "send", recv: lhs, name: "dup", args: [] } : lhs
  end

  QUIET = %w[array int float str sym nil true false var ivar self].freeze

  # 評価しても、メソッドを呼ばず、何も書き換えない式か
  def quiet?(e) = QUIET.include?(e[:t]) && (e[:elems] || []).all? { quiet?(_1) }

  # `case v` の `when 2` は、v が Comparable を include したか `==` を定義したクラスのオブジェクトなら `v == 2` を呼ぶ。意味論の case は
  # メソッドを呼ばない（docs/decisions/2026-12-24-case-when-equality.md）
  def number_asks?(pattern) = (@comparable || @own_eq) && (pattern.is_a?(Prism::IntegerNode) || pattern.is_a?(Prism::FloatNode))

  def var_op_write(node)
    name = node.name.to_s
    if node.class.name.include?("InstanceVariable")
      raise Unsupported, "instance variable assignment outside an instance method (#{loc(node)})" unless @ctx
      read = { t: "ivar", name: }
      write = ->(v) { { t: "ivar_set", name:, value: v } }
    else
      cell = cell?(name, node.depth)
      read = { t: cell ? "cvar" : "var", name: }
      write = ->(v) { { t: cell ? "cassign" : "assign", name:, value: v } }
    end
    case node
    when Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode
      write.(op_apply(op_assign_name(node), read, expr(node.value)))
    when Prism::LocalVariableOrWriteNode, Prism::InstanceVariableOrWriteNode
      { t: "or", lhs: read, rhs: write.(expr(node.value)) }
    else
      { t: "and", lhs: read, rhs: write.(expr(node.value)) }
    end
  end

  # `r[k] ||= v`・`r[k] &&= v`（docs/decisions/2026-12-15-enumerable-defs.md）: CRuby と同じく r と k を1回だけ評価し、
  # `r[k]` が偽（`&&=` は真）なら v を評価して `r[k] = v`。値は `r[k]` か v（`[]=` の値）。副作用のありうる r・k は
  # 隠れた変数 `%ir<i>`・`%ik<i>` に入れる
  def index_logic_write(node)
    raise Unsupported, "safe navigation (#{loc(node)})" if node.safe_navigation?
    args = node.arguments&.arguments || []
    raise Unsupported, "index logical assignment with #{args.size} indices (#{loc(node)})" unless args.size == 1
    raise Unsupported, "index logical assignment with a block (#{loc(node)})" if node.block
    i = @safe_count
    @safe_count += 1
    steps = []
    hold = lambda do |n, name|
      e = expr(n)
      next e if pure_operand?(n)
      steps << { t: "assign", name:, value: e }
      { t: "var", name: }
    end
    r = hold.(node.receiver, "%ir#{i}")
    k = hold.(args[0], "%ik#{i}")
    cur = { t: "send", recv: r, name: "[]", args: [k] }
    set = { t: "send", recv: r, name: "[]=", args: [k, expr(node.value)] }
    main = { t: node.is_a?(Prism::IndexOrWriteNode) ? "or" : "and", lhs: cur, rhs: set }
    (steps + [main]).reverse.reduce { |acc, e| { t: "seq", first: e, second: acc } }
  end

  # 何度評価しても同じで、副作用も例外もない式（変数・定数の読み出しと self、Integer・Symbol のリテラル、
  # 式展開のない String のリテラル。`h["a"] += 1` のため。String は不変で同一性を見る操作もないので、2回作っても違いは見えない）
  def pure_operand?(node)
    node.is_a?(Prism::LocalVariableReadNode) || node.is_a?(Prism::SelfNode) || node.is_a?(Prism::InstanceVariableReadNode) ||
      node.is_a?(Prism::GlobalVariableReadNode) || node.is_a?(Prism::ConstantReadNode) || node.is_a?(Prism::SymbolNode) ||
      (node.is_a?(Prism::IntegerNode) && node.value.between?(-(2**63), 2**63 - 1)) ||
      (node.is_a?(Prism::StringNode) && node.unescaped.ascii_only?)
  end

  # `a[i] op= e` → `a[i] = a[i] op e`、`o.x op= e` → `o.x = o.x op e`。レシーバと添字が pure_operand? のときだけ
  # （読み替えでレシーバと添字を2回評価しても、観測できる違いがないように）。値は代入した値（`[]=`・`x=` の値と同じ）
  def call_op_write(node)
    raise Unsupported, "safe navigation (#{loc(node)})" if node.safe_navigation?
    raise Unsupported, "compound assignment with a receiver that is not a variable (#{loc(node)})" unless pure_operand?(node.receiver)
    op = op_assign_name(node)
    if node.is_a?(Prism::IndexOperatorWriteNode)
      args = node.arguments&.arguments || []
      raise Unsupported, "index compound assignment with #{args.size} indices (#{loc(node)})" unless args.size == 1
      raise Unsupported, "index compound assignment with a block (#{loc(node)})" if node.block
      raise Unsupported, "index compound assignment with an index that is not a variable (#{loc(node)})" unless pure_operand?(args[0])
      cur = { t: "send", recv: expr(node.receiver), name: "[]", args: [expr(args[0])] }
      { t: "send", recv: expr(node.receiver), name: "[]=", args: [expr(args[0]), op_apply(op, cur, expr(node.value))] }
    else
      reader = node.read_name.to_s
      writer = node.write_name.to_s
      raise Unsupported, "compound assignment to #{reader} (#{loc(node)})" unless @class_methods.include?(reader) && @class_methods.include?(writer)
      # def で書いた代入のメソッドは値が e と違いうる（docs/decisions/2026-12-16-rest-setter.md）
      raise Unsupported, "compound assignment through the method #{writer} defined with def (#{loc(node)})" if @def_setters.include?(writer)
      unless node.receiver.is_a?(Prism::SelfNode)
        priv = [reader, writer].find { |m| @private_names.include?(m) }
        raise Unsupported, "call of the private method #{priv} with a receiver (#{loc(node)})" if priv
      end
      recv = expr(node.receiver)
      { t: "send", recv:, name: writer, args: [op_apply(op, { t: "send", recv:, name: reader, args: [] }, expr(node.value))] }
    end
  end

  # --- case/when ---
  #
  # `case s when p, ... then b ... else e end`。パターンは Integer と String のリテラル（`pat === v` が `pat == v` と同じもの）と、
  # Integer のリテラルを両端にした範囲。
  # bodies は when ごとの本体のあとに else の本体（なければ nil）を足した並び
  def case_node(node, discard: false)
    raise Unsupported, "case without a subject (#{loc(node)})" if node.predicate.nil?
    arms = node.conditions.map do |w|
      raise Unsupported, "case/in (#{loc(w)})" unless w.is_a?(Prism::WhenNode)
      # 数のパターンは、相手が数でなければ `obj == 2` を呼ぶ。意味論の case は呼ばないので、読む前に if に書き換える（source_rewrite_splat.rb の CasePass）
      if (c = w.conditions.find { |c| number_asks?(c) })
        raise Unsupported, "Integer when pattern in a program that includes Comparable or defines == (#{loc(c)})"
      end
      w.conditions.map { |c| case_pat(c) }
    end
    bodies = node.conditions.map { |w| w.statements.nil? ? { t: "nil" } : body(w.statements, discard:) }
    bodies << (node.else_clause.nil? ? { t: "nil" } : else_branch(node.else_clause, discard:))
    { t: "case", subject: expr(node.predicate), arms:, bodies: }
  end

  def case_pat(node)
    case node
    when Prism::SymbolNode then { t: "sym", v: symbol_name(node) }
    when Prism::IntegerNode then { t: "int", v: node.value.to_s }
    when Prism::StringNode then { t: "str", v: string_value(node) }
    when Prism::RangeNode
      # Integer のリテラルを両端にした範囲（`1..5`・`-5...0`）。`pat === v` は Range#===（cover?）
      # 端の一方か両方が Float のリテラルの範囲（`0.0...0.5`・`1..2.5`）は Float の Range
      # 端の一方を書かない範囲（`80..`・`..59`）も Float の Range と同じ形（書かれていない端は nil）
      # 端が String のリテラルの範囲（`"a".."m"`・`"n"..`）は String の Range（両端とも String か、一方を書かない）
      ends = [node.left, node.right]
      str_ends = ends.compact.size >= 1 && ends.compact.all? { |e| e.is_a?(Prism::StringNode) }
      unless str_ends || (ends.compact.size >= 1 && ends.compact.all? { |e| e.is_a?(Prism::IntegerNode) || e.is_a?(Prism::FloatNode) })
        raise Unsupported, "when range pattern whose ends are not Integer, Float or String literals (#{loc(node)})"
      end
      if ends.all? { |e| e.is_a?(Prism::IntegerNode) }
        { t: "range", lo: node.left.value.to_s, hi: node.right.value.to_s, excl: node.exclude_end? }
      else
        lit = ->(e) do
          if e.nil? then { t: "nil" }
          elsif e.is_a?(Prism::IntegerNode) then { t: "int", v: e.value.to_s }
          elsif e.is_a?(Prism::StringNode) then { t: "str", v: string_value(e) }
          else float_lit(e)
          end
        end
        { t: "frange", lo: lit.(node.left), hi: lit.(node.right), excl: node.exclude_end? }
      end
    else raise Unsupported, "when pattern #{node.class} (#{loc(node)})"
    end
  end

  # Float のリテラル。ソースの10進表記を仮数 m と指数 e（値は m × 10^e）にそのまま写す。
  # 倍精度への丸めは意味論（floatLit）が行う。負のリテラル `-1.5` は単項マイナスにする
  FLOAT_LIT = /\A([+-]?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?\z/

  def float_lit(node)
    lit = float_lit_json(node.slice) or raise Unsupported, "float literal #{node.slice} (#{loc(node)})"
    # 読み方の自己検査: 仮数と指数から CRuby が読んだ値が、Prism の値（符号を含む）と同じか
    pos = lit[:t] == "neg" ? lit[:arg] : lit
    v = Float("#{pos[:m]}e#{pos[:e]}")
    raise Unsupported, "float literal #{node.slice} misread (#{loc(node)})" unless (lit[:t] == "neg" ? -v : v).eql?(node.value)
    lit
  end

  # Float のリテラルのソース（`1.5`・`-2e3`・`1_000.5` など）を JSON にする。読めなければ nil（harness/fuzz.rb も使う）
  def float_lit_json(text)
    m = FLOAT_LIT.match(text.delete("_")) or return nil
    int, frac, exp = m[2], m[3] || "", (m[4] || "0").to_i
    lit = { t: "float", m: (int + frac).to_i.to_s, e: (exp - frac.size).to_s }
    m[1] == "-" ? { t: "neg", arg: lit } : lit
  end

  # 文字列のリテラル。UTF-8 として正しくないバイト列（`"\xff"` など）は、バイトを並べた `nil.%conv("%bytes", 255)` に読む
  # （新しいバイト列の String を作る。docs/decisions/2026-12-24-byte-literals.md）
  def string_literal(node)
    str = node.unescaped.b.force_encoding(Encoding::UTF_8)
    return { t: "str", v: str } if str.valid_encoding?
    raise Unsupported, "string literal in a source whose encoding is not UTF-8 (#{loc(node)})" unless node.unescaped.encoding == Encoding::UTF_8
    conv_call("%bytes", *str.bytes.map { { t: "int", v: _1.to_s } })
  end

  # 意味論が扱う文字列は正しい UTF-8 の文字列だけ（docs/decisions/2026-12-17-utf8-strings.md）。
  # エスケープを展開した後のバイト列で確かめる（`"\xff"` のような正しくないバイト列は読まない）
  def string_value(node)
    str = node.unescaped.b.force_encoding(Encoding::UTF_8)
    raise Unsupported, "string that is not valid UTF-8 (#{loc(node)})" unless str.valid_encoding?
    str
  end

  # 埋め込み1つと、空の部分だけの文字列（`"#{s}\` と改行で終わるもの）か。CRuby は、値が String なら新しい String を作らず、そのまま返す
  def bare_interp?(node)
    node.parts.size > 1 && node.parts[0].is_a?(Prism::EmbeddedStatementsNode) &&
      node.parts.drop(1).all? { _1.is_a?(Prism::StringNode) && _1.unescaped.empty? }
  end

  def bare_interp(node)
    x = { t: "var", name: "%bare#{@bare_count = (@bare_count || 0) + 1}" }
    { t: "seq", first: { t: "assign", name: x[:name], value: interp_part(node.parts[0]) },
      second: { t: "if", cond: { t: "is_a", recv: x, class: "String" }, then: x, else: { t: "interp", parts: [x] } } }
  end

  def interp_part(part)
    case part
    when Prism::StringNode then { t: "str", v: string_value(part) }
    when Prism::InterpolatedStringNode then expr(part) # 隣り合うリテラルの連結 "a" "#{b}"
    when Prism::EmbeddedVariableNode then guard { expr(part.variable) } # "#@x"・"#$x"
    when Prism::EmbeddedStatementsNode
      if part.statements.nil? then { t: "nil" }
      elsif module_self_shown?(part.statements.body) then { t: "str", v: module_self_name }
      elsif part.statements.body.size == 1
        v = guard { expr(part.statements.body[0]) }
        if @uses_address then SHOWN_PLAIN.include?(v[:t]) ? v : conv_call("%to_s", v)
        else @own_inspect && !part.statements.body[0].is_a?(Prism::SelfNode) ? shown_twin(v, nil) : v
        end
      else body(part.statements)
      end
    else raise Unsupported, "interpolation part #{part.class} (#{loc(part)})"
    end
  end

  # --- クラスの値（docs/decisions/2026-12-22-class-values.md） ---
  # 値として書ける組み込みのクラス（モジュールは入れない。意味論のクラスの値は `Class` のオブジェクトだけ）
  CLASS_VALUES = (IS_A_CLASSES - %w[Comparable Enumerable Kernel] + %w[Regexp MatchData Time Class Encoding] +
                  EXC_CLASSES.reject { |c| c.include?("::") }).freeze
  # 書き換えが値として書いた組み込みのモジュール（harness/source_rewrite_module_values.rb。モジュールだと見えないところだけ）
  MODULE_VALUES = %w[Comparable Enumerable Kernel Module BasicObject].to_h { |m| ["#{m}__sr_v", m] }.freeze
  # `M__sr_v` が、組み込みのモジュールか、このファイルのトップレベルのモジュール M の値か
  def module_value?(name)
    return false if !name.end_with?("__sr_v") || @top_const_names.include?(name)

    MODULE_VALUES.key?(name) || (@rewritten && @module_defs.key?(name.delete_suffix("__sr_v")))
  end
  # クラスの値に呼べるメソッド（クラスの関数 `def self.name` などで定義し直したプログラムではクラスの値を読まない）
  CLASS_VALUE_SENDS = %w[name to_s inspect === == != equal? class].freeze
  # 定義し直すと、クラスの値を読まない名前。キーにしたときも呼ばれるものを含む
  CLASS_VALUE_OWN = [*CLASS_VALUE_SENDS, "eql?", "hash"].freeze

  # 定数 name がクラスを指すか（このファイルのクラスか、このファイルで同じ名前を定義していない組み込みのクラス）
  def class_value_name?(name)
    @class_names.include?(name) || (CLASS_VALUES.include?(name) && !@const_names.include?(name) && !@module_defs.key?(name))
  end

  # 値として書いたクラスの定数 `C`。このファイルのクラスは、定義した後に必ず動くところでだけ読む（前なら NameError）
  def class_const_value(node)
    name = node.name.to_s
    raise Unsupported, "StringIO without require \"stringio\" at the top (#{loc(node)})" if name == "StringIO" && !@class_names.include?(name) && !@required.include?("stringio")
    class_value_check(node)
    @plain_classes << name unless exc_class_name?(name)
    return late_const(name, node) if late_class?(name, node)
    { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: "%class_const" }, { t: "str", v: name }] }
  end

  # `x.class`
  def class_of(node, x)
    class_value_check(node)
    { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: "%class" }, x] }
  end

  NAME_MAKERS = %i[attr attr_reader attr_writer attr_accessor define_method define_singleton_method alias_method delegate def_delegators def_delegator new define send __send__ public_send].freeze

  # かっこも引数もない呼び出し node が、同じ名前のメソッドができる前に動きうるか。CRuby では、ないときに NoMethodError でなく NameError に
  # なるので、`v.%vcall(:m)` に読んで見分ける。node を書いたクラスの終わりまでに、メソッドの外で名前を書いていれば false
  def late_vcall?(node, name)
    return false unless node.variable_call?

    at = node.location.start_offset
    cls = find_nodes(@pass_root, Prism::ClassNode) { |c| c.location.start_offset <= at && at < c.location.end_offset }.last or return late_member?(name)
    return false if builtin_member?(cls, name)

    @late_names.fetch([cls.location.start_offset, name]) do |key|
      sites = [Prism::DefNode, Prism::SymbolNode, Prism::StringNode]
      # Symbol と文字列は、メソッドを作る呼び出しに渡すものだけを数える
      made = find_nodes(@pass_root, Prism::CallNode, Prism::AliasMethodNode) { |c| c.is_a?(Prism::AliasMethodNode) || c.is_a?(Prism::CallNode) && NAME_MAKERS.include?(c.name) }
        .flat_map { |c| c.is_a?(Prism::CallNode) ? c.arguments&.arguments.to_a : [c.new_name] }.to_set.compare_by_identity
      inside = ->(n) { find_nodes(@pass_root, Prism::DefNode) { |d| d.location.start_offset < n.location.start_offset && n.location.end_offset <= d.location.end_offset }.any? }
      others = unrelated_classes(cls)
      other = ->(n) { others.any? { |c| c.location.start_offset <= n.location.start_offset && n.location.end_offset <= c.location.end_offset } }
      @late_names[key] = find_nodes(@pass_root, *sites) { |n|
        (n.is_a?(Prism::DefNode) ? n.name.to_s : n.unescaped) == name && n.location.start_offset < cls.location.end_offset && !inside[n] && (n.is_a?(Prism::DefNode) ? !other[n] : made.include?(n))
      }.empty?
    end
  end

  # クラス cls の上のクラスでも cls の開き直しでもない、トップレベルのクラスの本体。そこに書いた def は、cls のメソッドにならない
  def unrelated_classes(cls)
    tops = @top_stmts.grep(Prism::ClassNode)
    line = [cls.constant_path.slice]
    # 足しながらたどる
    line.each { |k| tops.each { |c| line << c.superclass.slice if c.superclass && c.constant_path.slice == k && !line.include?(c.superclass.slice) } }
    # 上のクラスが式なら、どのクラスか分からない
    return [] unless tops.include?(cls) && line.all? { |k| k.match?(/\A[A-Z]\w*\z/) }

    tops.reject { |c| line.include?(c.constant_path.slice) || !c.constant_path.is_a?(Prism::ConstantReadNode) }
  end

  # かっこも引数もない呼び出し node が、同じ本体の `def self.name` より前に動きうるか
  def late_function?(node, name)
    return false unless node.variable_call? && @class_nodes.key?(@ctx[:mod])

    body = class_body(@class_nodes[@ctx[:mod]])
    pos = node.location.start_offset
    here = body.index { |s| s.location.start_offset <= pos && pos < s.location.end_offset }
    made = body.index { |s| s.is_a?(Prism::DefNode) && s.receiver.is_a?(Prism::SelfNode) && s.name.to_s == name }
    return false if here.nil? || made.nil? || made <= here

    body[here...made].any? { |s| !s.is_a?(Prism::DefNode) && !find_nodes(s, Prism::CallNode) { |c| c.is_a?(Prism::CallNode) && !(c.receiver.nil? && DECLARATIONS.include?(c.name)) }.empty? }
  end

  # 本体に書いて、このファイルのメソッドを呼ばないもの
  DECLARATIONS = %i[attr_reader attr_writer attr_accessor private public module_function include extend].freeze

  # モジュールの中の呼び出しの name を、コードが動いた後で、クラスを開き直して定義するか。入れたクラスにまだないうちに動きうる
  def late_member?(name)
    return @late_names[name] if @late_names.key?(name)

    runs = @top_stmts.index { |s| runs_code?(s) }
    @late_names[name] = !runs.nil? && @top_stmts.drop(runs).any? do |s|
      s.is_a?(Prism::ClassNode) && find_nodes(s, Prism::DefNode) { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? && d.name.to_s == name }.any?
    end
  end

  # name が、cls かこのファイルのその祖先が `< Struct`・`include Enumerable` でもらう組み込みのメソッドか（はじめから必ずある）
  def builtin_member?(cls, name)
    own = cls.constant_path.slice
    [cls, *ancestors_of(own).filter_map { @class_nodes[_1] }].any? do |c|
      (c.superclass&.slice == "Struct" && CoreMethods::SELF_CLASSES.fetch("Struct").include?(name)) ||
        (CoreMethods::SELF_CLASSES.fetch("Enumerable").include?(name) &&
          class_body(c).any? { |s| s.is_a?(Prism::CallNode) && s.name == :include && s.receiver.nil? && s.arguments&.arguments&.any? { _1.slice == "Enumerable" } })
    end
  end

  def class_value_check(node)
    own = (@class_nodes.keys.flat_map { |c| class_function_names(c) } & CLASS_VALUE_OWN).first
    raise Unsupported, "a class value in a program that defines self.#{own} (#{loc(node)})" if own
  end

  # `Time.at(...)`・`Time.utc(...)` のように、新しい Time を作る呼び出しか
  def time_new_call?(node)
    node.is_a?(Prism::CallNode) && node.receiver.is_a?(Prism::ConstantReadNode) && node.receiver.name == :Time
  end

  # node を実行するときに、このファイルのクラス name の定義が必ず済んでいるか。def の外の node は書いた順に動くので、
  # クラスの定義が node のある文より前にあるとき（そのクラス自身の本体の中も）。def の中の node は、いつ呼ばれるかわからないので、
  # クラスの定義が最初の「ほかのコードを動かしうる文」より前にあるとき（そのクラス自身のメソッドの中は、動くのは定義の後）
  def class_defined_at?(name, node)
    at = @top_stmts.index { |s| defines_class?(s, name) } or return false
    pos = node.location.start_offset
    inside = ->(n) { n.location.start_offset <= pos && pos < n.location.end_offset }
    here = @top_stmts.index(&inside) or return false
    return true if here == at && !@top_stmts[here].is_a?(Prism::ConstantWriteNode)
    # def は、書いた所を通ってから呼べるようになるので、クラスより後に書いた def の中も、クラスの定義の後に動く
    return true if at < here
    return false if find_nodes(@top_stmts[here], Prism::DefNode) { |n| n.is_a?(Prism::DefNode) && inside.(n) }.empty?

    at < (@top_stmts.index { |s| runs_code?(s) } || @top_stmts.size)
  end

  # トップレベルで定義するクラス・モジュール name の参照 node が、定義より前に動くかもしれないか
  def late_class?(name, node)
    # 組み込みのクラスを開き直す文より前でも、クラスはある
    return false if SourceRewrite::CORE_NAMES.include?(name.to_sym)

    @top_stmts.any? { |s| defines_class?(s, name) } && !class_defined_at?(name, node)
  end

  # 定義より前に動くかもしれないところで読むクラスの定数。クラスを定義した後に作る同じ名前の定数（late_consts_init）を読むので、
  # 定義の前なら NameError になる（docs/decisions/2026-12-24-binary-keys-symbols.md）
  # NameError の文は、クラスやモジュールの中では `Holder::Late` のように外側の名前がつくので、その名前の定数にする
  def late_const(name, node)
    const = scoped_const(name, node)
    raise Unsupported, "#{name} before its definition in a nested scope (#{loc(node)})" if const.include?("__sr_")
    @late_consts << [const, name] unless @late_consts.include?([const, name])
    { t: "const", name: const }
  end

  # node に書いた定数 name がないときに、NameError の文に出る名前
  def scoped_const(name, node)
    pos = node.location.start_offset
    scope = find_nodes(@program_root, Prism::ClassNode, Prism::ModuleNode) do |n|
      (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.body && n.body.location.start_offset <= pos && pos < n.body.location.end_offset
    end
    [*scope.map { |n| n.constant_path.slice }, name].join("::")
  end

  # late_const が読む定数を、クラスを定義した後の最初の文の前に作る（定義だけの間は、ほかのコードは動かない）
  def late_consts_init(out)
    @late_consts.each do |const, name|
      at = out.index { |j| j[:t] == "class" && j[:name] == name }
      raise Unsupported, "#{name} before its definition, defined in a form the semantics does not have as a class" unless at
      i = ((at + 1)...out.size).find { |k| out[k][:t] == "expr" } or next
      value = @module_defs.key?(name) ? { t: "true" } : { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: "%class_const" }, { t: "str", v: name }] }
      out[i] = { t: "expr", e: { t: "seq", first: { t: "const_set", name: const, value: }, second: out[i][:e] } }
    end
    out
  end

  # クラスやモジュールの中の def で読む、トップレベルの定数の名前。代入より前に動くかもしれないなら、外側の名前のついた写し
  # （`Holder::X`。NameError の文に出る）を読む。rescue のないファイルでは、文は見えないので区別しない
  def late_top_const(name, node)
    const = scoped_const(name, node).gsub(/(?<=\w)__sr_(?=[A-Z])/, "::")
    return name if const == name || find_nodes(@program_root, Prism::RescueNode, Prism::RescueModifierNode) { |n| n.is_a?(Prism::RescueNode) || n.is_a?(Prism::RescueModifierNode) }.empty?

    pos = node.location.start_offset
    here = @top_stmts.index { |s| s.location.start_offset <= pos && pos < s.location.end_offset }
    set = @top_stmts.index { |s| s.is_a?(Prism::ConstantWriteNode) && s.name.to_s == name }
    return name if here.nil? || set.nil? || set < here || @top_stmts[here..set].none? { runs_code?(_1) }
    raise Unsupported, "#{name} before its assignment in a nested scope (#{loc(node)})" if const.include?("__sr_")

    @late_top_consts |= [[const, name]]
    const
  end

  # late_top_const が読む写しを、元の定数に代入したすぐ後に作る
  def late_top_consts_init(json)
    return json if @late_top_consts.empty?

    case json
    when Array then json.map { late_top_consts_init(_1) }
    when Hash
      made = json.transform_values { late_top_consts_init(_1) }
      copies = json[:t] == "const_set" ? @late_top_consts.select { |_, name| name == json[:name] } : []
      copies.reduce(made) { |e, (const, name)| { t: "seq", first: e, second: { t: "const_set", name: const, value: { t: "const", name: } } } }
    else json
    end
  end

  def defines_class?(stmt, name)
    case stmt
    when Prism::ModuleNode then stmt.constant_path.is_a?(Prism::ConstantReadNode) && stmt.constant_path.name.to_s == name
    when Prism::ClassNode then stmt.constant_path.is_a?(Prism::ConstantReadNode) && stmt.constant_path.name.to_s == name
    when Prism::ConstantWriteNode then stmt.name.to_s == name && record_call?(stmt.value)
    else false
    end
  end

  # メソッドやクラスの定義のほかに、呼び出しを動かしうるトップレベルの文か（クラスの本体は、呼び出しのある定数の式だけ）
  def runs_code?(stmt)
    case stmt
    when Prism::DefNode then false
    when Prism::ClassNode, Prism::ModuleNode
      (stmt.body.is_a?(Prism::StatementsNode) ? stmt.body.body : []).any? do |k|
        k.is_a?(Prism::ConstantWriteNode) && !find_nodes(k.value, Prism::CallNode) { _1.is_a?(Prism::CallNode) }.empty?
      end
    when Prism::ConstantWriteNode then !record_call?(stmt.value) && !find_nodes(stmt.value, Prism::CallNode) { _1.is_a?(Prism::CallNode) }.empty?
    when Prism::CallNode then require_lib(stmt).nil?
    # 書き換えが足した `$__sr_slots = []`
    when Prism::GlobalVariableWriteNode then !(stmt.name.start_with?("$__sr_") && stmt.value.is_a?(Prism::ArrayNode) && stmt.value.elements.empty?)
    else true
    end
  end

  def if_node(node, discard: false)
    { t: "if", cond: expr(node.predicate), then: body(node.statements, discard:), else: else_branch(node.subsequent, discard:) }
  end

  def else_branch(node, discard: false)
    case node
    when nil then { t: "nil" }
    when Prism::ElseNode then body(node.statements, discard:)
    when Prism::IfNode then if_node(node, discard:) # elsif
    else raise Unsupported, "else branch #{node.class} (#{loc(node)})"
    end
  end

  # ブロック `{ |x| ... }`。引数は単純な名前だけ。ブロックの中だけの変数は Prism の locals。
  # 引数が2つ以上のブロックは、ユーザー定義のメソッドに渡すとき（yield で呼ばれる）は組み込みの each などに渡して
  # 配列を1つ受け取って分解する形（`[[1, 2]].map { |a, b| ... }`）は意味論が扱う
  #
  # docs/decisions/2026-12-02-zip-minmax.md: 引数の入れ子の分解 `|(k, v), memo|` は、その位置の引数を名前 `%d<i>` で受け取り、
  # 本体の前に多重代入 `k, v = %d<i>` を置く形に読み替える（信頼する基盤）。k・v はブロックの中だけの変数（Prism の locals）で、
  # `%d<i>` もブロックの中だけの変数にする。入れ子の中の入れ子と `*` は読まない
  def block(node, discard: false)
    raise Unsupported, "block argument (#{loc(node)})" unless node.is_a?(Prism::BlockNode)
    ps, pre = block_params(node, destructure: true)
    # chunk_while・slice_when のブロックそのものか（その中に書いたブロックは違う）
    pred = @pred_next
    @pred_next = false
    saved_pred = @in_pred
    @in_pred = pred
    b = with_scope(node) do
      with_jump(:block) do
        main = body(node.body, discard:)
        pre.reverse.reduce(main) do |acc, (name, targets)|
          ts = targets.map { |t| { t: cell?(t, 0) ? "cvar" : "var", name: t } }
          { t: "seq", first: { t: "masgn", targets: ts, values: [{ t: "var", name: }] }, second: acc }
        end
      end
    end
    { params: ps, locals: node.locals.map(&:to_s) + pre.map(&:first) + @repeated_procs.within[node], body: b }
  ensure
    @in_pred = saved_pred
  end

  def block_params(node, destructure: false)
    case node.parameters
    when nil then destructure ? [[], []] : []
    when Prism::BlockParametersNode
      raise Unsupported, "block-local variable declaration (#{loc(node)})" unless node.parameters.locals.empty?
      return params(node.parameters.parameters) unless destructure
      pre = []
      ps = params(node.parameters.parameters, destructure: ->(m, i) { pre << ["%d#{i}", multi_target_names(m)]; "%d#{i}" })
      [ps, pre]
    else raise Unsupported, "block parameters #{node.parameters.class} (#{loc(node)})"
    end
  end

  # 入れ子の分解の引数 `(k, v)` の名前。中の入れ子と `*` は読まない
  def multi_target_names(m)
    raise Unsupported, "splat in a destructuring parameter (#{loc(m)})" if m.rest || !m.rights.empty?
    m.lefts.map do |t|
      raise Unsupported, "nested destructuring parameter (#{loc(t)})" unless t.is_a?(Prism::RequiredParameterNode)
      t.name.to_s
    end
  end

  # 実行時の名前で呼ぶ `:m.to_proc` と `public_send` は、private のメソッドを呼べない。どれが private かは持たないので、意味論は対象外で止める
  def private_mark
    !public_only? && @growth_source.b.match?(/\b(?:to_proc|public_send)\b|&\s*[:A-Za-z_@$(\["'%\x80-\xff]/n) ? [{ t: "reader", name: "%private" }] : []
  end

  # 書き換えが置いた `->(*__sr_many) { … }`: 引数がいくつでも、1つの配列で受け取る Proc（意味論の procRest?。docs/decisions/2026-12-27-runtime-calls.md）
  def many_param(node)
    ps = node.parameters.is_a?(Prism::BlockParametersNode) ? node.parameters.parameters : nil
    ["*#{ps.rest.name}"] if @rewritten && ps && ps.rest.is_a?(Prism::RestParameterNode) && ps.rest.name&.start_with?(SourceRewrite::MANY) && ps.compact_child_nodes.size == 1
  end

  # Proc を作るブロック（`proc { }`・`lambda { }`・`Proc.new { }`・`->() { }`、`&blk` に渡すブロック）。
  # 本体の中の yield と block_given? は読まない（block_given? は CRuby と Spinel で値が違う）
  # proc（lambda でないもの。`&blk` に渡すブロックを含む）の return は、proc を作ったメソッドから戻るので、
  # initialize の中では読まない（CRuby では new の値に影響しないが、意味論ではメソッドの値になってしまう）。
  # トップレベルに書いたものはプログラムを終える（意味論の topError）。lambda の return は lambda から戻るので、いつも読む
  # exec: `instance_exec` に書いたブロックで、self がいつも替わる（ast_instance_exec.rb）
  def proc_lit(node, lam, block_lit: false, pred: false, exec: false)
    ret_ok = !(!lam && @in_init) && !pred
    saved_pred = @in_pred
    saved_ctx = @ctx
    @ctx = exec_ctx(exec)
    @in_pred = true if pred
    b = with_scope(node) do
      with_init(lam ? false : @in_init) do
        with_flags(in_proc: true) { with_ret(ret_ok) { with_jump(:block) { body(node.body) } } }
      end
    end
    { t: "proc", lambda: lam, params: many_param(node) || block_params(node), captures: (@captures[node] || []).uniq + [@repeated_procs.names[node]].compact, body: b }
  ensure
    @in_pred = saved_pred
    @ctx = saved_ctx
  end

  def with_init(v)
    saved = @in_init
    @in_init = v
    yield
  ensure
    @in_init = saved
  end

  # `begin ... end while c` / `begin ... end until c`。Prism は本体を BeginNode 1つの文の並びにする。
  # rescue / else / ensure のついた begin は入れない（例外の扱いはまだ意味論にない）
  def do_while(node, cond)
    stmts = node.statements&.body || []
    b = stmts.first
    unless stmts.size == 1 && b.is_a?(Prism::BeginNode)
      raise Unsupported, "begin/end while without a begin block (#{loc(node)})"
    end
    if b.rescue_clause || b.else_clause || b.ensure_clause
      raise Unsupported, "begin/end while with rescue/else/ensure (#{loc(node)})"
    end
    { t: "do_while", body: with_jump(:while) { body(b.statements, discard: true) }, cond: }
  end

  # next / break（docs/decisions/2026-11-30-block-control.md）。値は0個（nil）か1個。
  # ブロックか while の本体の中だけ（それ以外は Prism も構文エラーにする）
  def jump_node(node, tag)
    raise Unsupported, "#{tag} outside a block or while body (#{loc(node)})" unless @jump
    # chunk_while・slice_when のブロックの break（while の中のものは while を抜けるので読む）
    raise Unsupported, "break in a chunk, chunk_while or slice_when block (#{loc(node)})" if tag == "break" && @in_pred && @jump == :block
    args = node.arguments&.arguments || []
    { t: tag, value: jump_value(tag, args, node) }
  end

  # return（docs/decisions/2026-12-01-return.md）。値は0個（nil）か1個。
  # メソッドの本体（initialize を除く）と Proc の本体の中だけ読む。トップレベルの return（CRuby ではプログラムを終える）と、
  # initialize の中の return（CRuby では new の値に影響しない）は読まない。
  # yield で呼ばれるブロックの中の return は、ブロックを書いたメソッドから戻る（評価器の retOut と callBlockO）。
  # proc の本体の中の return は、proc を作ったメソッド（か lambda）から戻る（評価器の retHome と withHomeO）。
  # 作った呼び出しが終わっていれば LocalJumpError、トップレベルで作った proc ならプログラムを終える（topError）
  def return_node(node)
    raise Unsupported, "return outside a method body, or in initialize (#{loc(node)})" unless @ret_ok
    args = node.arguments&.arguments || []
    { t: "return", value: jump_value("return", args, node) }
  end

  # return・next・break の値。`return a, b` は `return [a, b]` と同じ
  def jump_value(tag, args, node)
    bad = args.find { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }
    raise Unsupported, "#{tag} argument #{bad.class} (#{loc(node)})" if bad

    vs = args.map { expr(_1) }
    vs.size > 1 ? { t: "array", elems: vs } : vs[0] || { t: "nil" }
  end

  def with_ret(ok)
    saved = @ret_ok
    @ret_ok = ok
    yield
  ensure
    @ret_ok = saved
  end

  def with_jump(kind)
    saved = [@jump, @retry_ok]
    @jump = kind
    # ブロック・メソッドの定義・proc の中では retry を読まない（while の本体はそのまま）
    @retry_ok = false unless kind == :while
    yield
  ensure
    @jump, @retry_ok = saved
  end

  # rescue の節の本体を読む。読んだ retry があったか（入れ子の begin の rescue の節の中のものは数えない）も返す
  def rescue_handler(stmts, discard:)
    saved = [@retry_ok, @retry_hits]
    @retry_ok = true
    @retry_hits = 0
    h = body(stmts, discard:)
    [h, @retry_hits > 0]
  ensure
    @retry_ok, @retry_hits = saved
  end

  # retry: いちばん内側の rescue の節を囲む begin を、本体からやり直す
  def retry_node(node)
    raise Unsupported, "retry outside a rescue clause, or inside a block or a proc (#{loc(node)})" unless @retry_ok
    @retry_hits += 1
    { t: "retry" }
  end

  # ブロックを渡す呼び出しが、モジュール・クラスの関数 `M.f(…)`（関数の本体の中では `f(…)`・`self.f(…)` も）なら、その名前 "M.f"
  def self_function(node)
    name = node.name.to_s
    r = node.receiver
    if r.nil? || r.is_a?(Prism::SelfNode)
      return @ctx && @ctx[:sfuncs]&.include?(name) ? "#{@ctx[:mod]}.#{name}" : nil
    end
    return nil unless r.is_a?(Prism::ConstantReadNode)

    m = r.name.to_s
    found = (@module_defs.key?(m) && module_function_names(m).include?(name)) || (@class_nodes.key?(m) && class_function_names(m).include?(name))
    return nil unless found
    if @ctx && @ctx[:const_init] && @ctx[:mod] == m && !@ctx[:sfuncs].include?(name)
      raise Unsupported, "#{m}.#{name} before its definition in the body (#{loc(node)})"
    end

    "#{m}.#{name}"
  end

  # ブロックつきの呼び出し。組み込みの each・map・times（引数なし）と、ユーザー定義のクラスのメソッド。
  # クラスの中でレシーバなしに書いたメンバーの呼び出しは self.m と同じ
  def block_call(node)
    raise Unsupported, "#{node.name} before its definition (#{loc(node)})" if @early_names.key?(node)
    return re_last_block(node) if re_last_block?(node)
    re_setter_check(node)
    raise Unsupported, "match with a block in a method that reads $~ (#{loc(node)})" if @re_scope && node.name == :match
    name = node.name.to_s
    if node.block.is_a?(Prism::BlockNode)
      # Proc を作る
      if node.receiver.nil? && PROC_KERNEL.include?(name)
        raise Unsupported, "#{name} with arguments (#{loc(node)})" if node.arguments
        kernel_call_check(name, node)
        return proc_lit(node.block, name == "lambda")
      end
      if node.receiver.is_a?(Prism::ConstantReadNode) && node.receiver.name == :Proc && name == "new"
        raise Unsupported, "Proc.new with arguments (#{loc(node)})" if node.arguments
        return proc_lit(node.block, false)
      end
    end
    # 組み込みのメソッドに `&:sym` で渡す Symbol は、ブロック `{ |x| x.sym }` に読む（sym_block?）
    return sym_block_call(node) if sym_block?(node)
    # `&blk` を受け取るメソッドへのブロック、`&p` で渡す Proc
    # docs/decisions/2026-12-22-class-values.md: `Array.new(n) { |i| ... }` は `(0...n).map { |i| ... }`（n が負なら ArgumentError。
    # 作りかけの配列はブロックから見えず、`break v` の値は v）。`Array.new(n, &f)` はまだ読まない
    if class_receiver?(node.receiver) && node.receiver.name == :Array && name == "new" && !@class_names.include?("Array")
      as = node.arguments&.arguments || []
      unless node.block.is_a?(Prism::BlockNode) && as.size == 1 && !as[0].is_a?(Prism::SplatNode) && !as[0].is_a?(Prism::KeywordHashNode)
        raise Unsupported, "Array.new with a block (#{loc(node)})"
      end
      # 配列を渡すと、ブロックを使わずに写しを作る
      return expr(as[0]) if as[0].is_a?(Prism::ArrayNode)
      n = { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: "%array_size" }, expr(as[0])] }
      b = block(node.block)
      return { t: "send_block", recv: { t: "range", lo: { t: "int", v: "0" }, hi: n, excl: true }, name: "map", args: [],
               params: b[:params], locals: b[:locals], body: b[:body] }
    end
    divide_block_check(node) if name == "divide" && !@class_methods.include?(name)
    dual = dual_block(node) and return dual
    return proc_call(node) if node.block.is_a?(Prism::BlockArgumentNode) || (@blk_methods.include?(name) && !blockless_function?(node))
    if class_receiver?(node.receiver) && node.receiver.name == :Enumerator && name == "new"
      raise Unsupported, "Enumerator.new (#{loc(node)})"
    end
    if (fn = self_function(node))
      b = block(node.block)
      return { t: "call_block", name: fn, args: call_args(node), params: b[:params], locals: b[:locals], body: b[:body] }
    end
    if class_receiver?(node.receiver)
      raise Unsupported, "Thread whose result may depend on the order of switches (#{loc(node)})" if node.receiver.name == :Thread

      raise Unsupported, "block on a constant (#{loc(node)})"
    end
    return loop_call(node) if loop_call?(node)
    return catch_call(node) if catch_call?(node)
    return chunk_enum_call(node) if chunk_enum?(node)
    indexed = indexed_call(node) and return indexed
    recv =
      if node.receiver
        expr(node.receiver)
      elsif @ctx && @ctx[:members].include?(name)
        { t: "self" }
      elsif @top_methods.include?(name)
        # トップレベルのメソッドにブロックを渡す
        top_call_check(name, node)
        b = block(node.block)
        return { t: "call_block", name:, args: call_args(node), params: b[:params], locals: b[:locals], body: b[:body] }
      else
        raise Unsupported, "block on #{name} without a receiver (#{loc(node)})"
      end
    name = "step" if step_kw?(node)
    user = @class_methods.include?(name)
    enum = BUILTIN_ENUM_SENDS.include?(name)
    raise Unsupported, "block on #{name} (#{loc(node)})" unless user || enum || BLOCK_SENDS.include?(name)
    # `fetch(k) { … }` は、まず `__sr_fetch`（harness/source_rewrite_forms.rb）に書き換える。その中の、整数でない位置の fetch だけをここで読む
    raise Unsupported, "block on fetch (#{loc(node)})" if name == "fetch" && !user && !@rewritten
    if !user && !enum && node.arguments && !BLOCK_SENDS_WITH_ARGS.include?(name)
      raise Unsupported, "block on #{name} with arguments (#{loc(node)})"
    end
    # 組み込みの each などはブロックの値を使わない（ブロックの最後に多重代入を書ける）。
    # 同じ名前のメソッドをクラスに定義していれば、yield の値として使われうるので外す
    # キーワード引数の step（`step_kw_args`）。引数を先に読む（評価の順はレシーバ、引数、ブロック）
    if step_kw?(node)
      args = step_kw_args(node)
      name = "%step_kw"
    else
      args = call_args(node)
    end
    b = block(node.block, discard: !user && BLOCK_VALUE_UNUSED.include?(node.name.to_s))
    # `[1].to_set(5) { … }` は `5.new { … }`（意味論の引数の数の ArgumentError とは違う）
    raise Unsupported, "to_set with arguments and a block (#{loc(node)})" if name == "to_set" && !args.empty? && !user

    # 意味論は、組み込みの値の `xs.slice_after { … }` を、引数もブロックもない呼び出し（ArgumentError）と区別しない。
    # 自分の slice_after のあるファイルでは、受け手が作ったばかりのオブジェクトか self のときだけ読む
    if name == "slice_after" && args.empty? && !(node.receiver.nil? || node.receiver.is_a?(Prism::SelfNode) || node.receiver.is_a?(Prism::CallNode) && node.receiver.name == :new)
      raise Unsupported, "block on slice_after with a method of the same name in this file (#{loc(node)})"
    end

    # CRuby は中で呼ぶ each にブロックを渡してしまう（`deconstruct_keys(nil) { … }` が TypeError になる）
    raise Unsupported, "deconstruct_keys with a block (#{loc(node)})" if name == "deconstruct_keys" && !user

    out = { t: "send_block", recv:, name:, args:, params: b[:params], locals: b[:locals], body: b[:body] }
    out = block_twin(out) unless node.safe_navigation?
    opened_block_call(node, out)
  end

  # `(e)`（括弧の中が式1つ）なら e、ほかはそのまま（`(x.slice_before(2)).to_a` を `x.slice_before(2).to_a` と同じに読む）
  def unparen(node)
    return node unless node.is_a?(Prism::ParenthesesNode) && node.body.is_a?(Prism::StatementsNode) && node.body.body.size == 1

    unparen(node.body.body[0])
  end

  # `chunk_while`・`slice_when` に `to_a` をつけた形か。`slice_before`・`slice_after` はブロックの形と、引数1つでブロックのない形
  def slice_when_to_a?(node)
    r = unparen(node.receiver)
    return false unless node.name == :to_a && node.arguments.nil? && node.block.nil? && r.is_a?(Prism::CallNode) &&
                        r.receiver && !r.safe_navigation?

    blk = r.arguments.nil? && r.block.is_a?(Prism::BlockNode)
    return blk if SLICE_WHEN.include?(r.name.to_s) && !@class_methods.include?(r.name.to_s)
    return false unless SLICE_PAT.include?(r.name.to_s)

    pat = r.block.nil? && r.arguments && r.arguments.arguments.size == 1 &&
          !r.arguments.arguments[0].is_a?(Prism::SplatNode) && !keyword_args?(r)
    blk || pat
  end

  # `x.chunk_while { |a, b| ... }.to_a` を `x.%chunk_while { |a, b| ... }` に読む。ブロックは CRuby では Proc になって
  # Enumerator から呼ばれるので、本体の `break` は LocalJumpError（Spinel はコンパイルを拒む）。`break` と `return` は読まない
  def slice_when_call(node)
    r = unparen(node.receiver)
    raise Unsupported, "#{r.name} on a constant (#{loc(r)})" if class_receiver?(r.receiver)
    recv = expr(r.receiver)
    # パターンの `x.slice_before(pat).to_a` は `x.%slice_before(pat)`
    return { t: "send", recv:, name: "%#{r.name}", args: call_args(r) } if r.block.nil?

    b = with_pred { block(r.block) }
    { t: "send_block", recv:, name: "%#{r.name}", args: [], params: b[:params], locals: b[:locals], body: b[:body] }
  end

  # `x.chunk { |e| ... }`（`.to_a` をすぐにつけない形）を `x.%chunk_e(proc { |e| ... })` に読む。前と同じく、
  # ブロックの本体の break と return は読まない（CRuby では Proc の break は LocalJumpError、Spinel はコンパイルを拒む）
  def chunk_enum_call(node)
    recv = expr(node.receiver)
    pr = proc_lit(node.block, false, pred: true)
    { t: "send", recv:, name: "%#{node.name}_e", args: [pr] }
  end

  # chunk_while・slice_when のブロックを読むあいだ、break と return を読まない
  def with_pred
    saved = [@pred_next, @ret_ok]
    @pred_next = true
    @ret_ok = false
    yield
  ensure
    @pred_next, @ret_ok = saved
  end

  # docs/decisions/2026-12-08-symbol-block.md: 組み込みのメソッドに `&:sym` で渡した Symbol（Symbol#to_proc）は、渡された値の
  # 1つ目をレシーバ、残りを引数にして sym を呼ぶ。ブロックに値を1つ渡すメソッド（SYM_BLOCK_ONE）ではブロック
  # `{ |__sym_x| __sym_x.sym }`、2つ渡す inject・reduce（SYM_BLOCK_TWO）では `{ |__sym_x, __sym_y| __sym_x.sym(__sym_y) }` に読む
  # （信頼する基盤）。組み込みのメソッドが引数1つのブロックに値を2つ以上渡す形は意味論の対象外（blockO）なので、
  # 値の数がずれる形は答えを出さない。同じ名前のメソッドをファイルの中で定義していれば（yield の値の数がわからない）読まない
  SYM_BLOCK_ONE = %w[each map collect select filter find_all reject filter_map flat_map collect_concat find detect find_index
                     count sum min_by max_by sort_by group_by partition any? all? none? uniq take_while drop_while
                     times upto downto each_char each_slice each_cons step each_key each_value
                     transform_values transform_keys].freeze
  SYM_BLOCK_TWO = %w[inject reduce].freeze

  def sym_block?(node)
    return false unless node.block.is_a?(Prism::BlockArgumentNode) && node.block.expression.is_a?(Prism::SymbolNode)
    name = node.name.to_s
    node.receiver && !class_receiver?(node.receiver) && !node.safe_navigation? &&
      (SYM_BLOCK_ONE.include?(name) || SYM_BLOCK_TWO.include?(name)) &&
      (!@class_methods.include?(name) || enumerable_only?(name)) && !@blk_methods.include?(name) && !@top_methods.include?(name)
  end

  # name を持つユーザーのクラスは、`include Enumerable` でもらったものだけで、その each はブロックに値を1つだけ渡すか。
  # 値を2つ渡す each では、CRuby の `&:sym` が2つ目を sym の引数にする。書き換え（EachValuesPass）は2つの値を配列リテラルにまとめるので、
  # 配列リテラルを渡す yield があるときも読まない（docs/decisions/2026-12-24-mixin-inheritance.md）
  def enumerable_only?(name)
    @enumerable_only ||= begin
      # `xs.map(&:sum)` の `:sum` はメソッドを定義しない。ほかの Symbol は `alias_method`・`define_method` などの名前かもしれない
      passed = find_nodes(@program_root, Prism::BlockArgumentNode) { _1.is_a?(Prism::BlockArgumentNode) }.map { _1.expression.__id__ }
      own = find_nodes(@program_root, Prism::DefNode) { _1.is_a?(Prism::DefNode) }.map { _1.name.to_s } +
            find_nodes(@program_root, Prism::SymbolNode) { _1.is_a?(Prism::SymbolNode) && !_1.unescaped.nil? && !passed.include?(_1.__id__) }.map(&:unescaped)
      eachs = find_nodes(@program_root, Prism::DefNode) { _1.is_a?(Prism::DefNode) && _1.name == :each }
      one = eachs.flat_map { |d| find_nodes(d, Prism::YieldNode) { _1.is_a?(Prism::YieldNode) } }.all? do |y|
        as = y.arguments&.arguments.to_a
        as.size == 1 && ![Prism::ArrayNode, Prism::SplatNode, Prism::KeywordHashNode].any? { |c| as[0].is_a?(c) }
      end
      # `alias each m` や、ブロックを `&b` で受け取ったままの each は、渡す値の数がここではわからない
      known = !own.include?("each") || eachs.size == own.count("each") && eachs.none? { _1.parameters&.block }
      one && known ? ENUMERABLE_METHODS - own : []
    end
    @enumerable_only.include?(name)
  end

  # 値を2つ渡す Enumerator の値も、配列1つにまとめてブロックに渡すメソッド（docs/decisions/2026-12-08-enumerator-values.md。
  # CRuby の `&:sym` もまとめた配列をレシーバにするので、`{ |__sym_x| __sym_x.sym }` と同じ。docs/decisions/2026-12-08-enumerator-two-specs.md）
  SYM_BLOCK_PACKED = %w[select filter find_all reject find detect sort_by group_by partition min_by max_by sum drop_while].freeze

  # `x.m(args, &:sym)` を `x.m(args) { |__sym_x| __sym_x.sym }` に読み、レシーバを
  # `(%sym<i> = x).is_a?(Enumerator) ? %sym<i>.%sym_ok : %sym<i>` にする。Enumerator の `%sym_ok` は、ブロックに値を2つ渡す
  # Enumerator（`each_with_index`・`with_index`・`each_with_object` のもの）なら意味論の対象外にし、ほかは自分を返す（`map`・`count` などは
  # 2つの値を分けてブロックに渡し、CRuby の `&:sym` は2つ目を sym の引数にする）。値をまとめて渡すメソッド（SYM_BLOCK_PACKED）は確かめない
  def sym_block_call(node)
    r = block_call(node.copy(block: sym_block(node)))
    raise Unsupported, "&:sym on #{node.name} (#{loc(node)})" unless r.is_a?(Hash) && r[:t] == "send_block"
    name = node.name.to_s
    return r if SYM_BLOCK_PACKED.include?(name) && !SYM_BLOCK_HASH_TWO.include?(name)
    var = { t: "var", name: "%sym#{@safe_count}" }
    @safe_count += 1
    cls, ok = SYM_BLOCK_HASH_TWO.include?(name) ? ["Hash", "%sym_hash_two"] : ["Enumerator", "%sym_ok"]
    r.merge(recv: { t: "if", cond: { t: "is_a", recv: { t: "assign", name: var[:name], value: r[:recv] }, class: cls },
                    then: { t: "send", recv: var, name: ok, args: [] }, else: var })
  end

  # Hash 自身の select・filter・reject はブロックにキーと値を分けて2つ渡し（rb_yield_values）、CRuby の `&:sym` は値を sym の引数にする。
  # 意味論の引数1つのブロックは1つ目（キー）だけを受け取るので（docs/decisions/2026-12-12-hash-one-param-block.md）、受け手が Hash なら
  # 意味論にないメソッド `%sym_hash_two` を呼んで意味論の対象外にする。select!・filter!・reject!・keep_if・delete_if も同じく2つ渡すが、
  # SYM_BLOCK_ONE に無いので `&:sym` を読まない（Proc を渡す形で対象外）。SYM_BLOCK_ONE に足しても守られるよう、ここに並べておく
  SYM_BLOCK_HASH_TWO = %w[select filter reject select! filter! reject! keep_if delete_if].freeze

  # `&:sym` を読み替えたブロック（Prism のブロックの節）。sym が `x.sym`・`x.sym(y)` の形で書けない名前なら読まない
  def sym_block(node)
    sym = node.block.expression.unescaped
    two = SYM_BLOCK_TWO.include?(node.name.to_s)
    call = two ? "__sym_x.#{sym}(__sym_y)" : "__sym_x.#{sym}"
    src = "_.f { |#{two ? '__sym_x, __sym_y' : '__sym_x'}| #{call} }"
    r = Prism.parse(src, line: node.location.start_line)
    blk = r.success? && r.value.statements.body[0].block
    c = blk && blk.body&.body&.size == 1 && blk.body.body[0]
    unless c.is_a?(Prism::CallNode) && c.name.to_s == sym && c.receiver.is_a?(Prism::LocalVariableReadNode) &&
           (c.arguments&.arguments&.size || 0) == (two ? 1 : 0) && c.block.nil?
      raise Unsupported, "&:#{sym} (a symbol that is not a method name) (#{loc(node)})"
    end
    blk
  end

  # 同じ名前のほかの def が `&blk` を受け取っていても、`&blk` を受け取らない `M.f` の呼び出しか
  def blockless_function?(node) = (fn = self_function(node)) && (d = function_def(fn)) && d.parameters&.block.nil?

  # Proc を `&` で渡す呼び出し `f(args, &pe)`・`recv.f(args, &pe)`。ブロックを書いたなら、それを Proc にして渡す
  def proc_call(node)
    name = node.name.to_s
    fn = self_function(node)
    raise Unsupported, "& on a constant receiver (#{loc(node)})" if fn.nil? && class_receiver?(node.receiver)
    raise Unsupported, "& on #{name} (#{loc(node)})" if BINOPS.include?(name) || %w[puts p].include?(name)
    recv = node.receiver && fn.nil? ? expr(node.receiver) : nil
    args = call_args(node)
    pe =
      if node.block.is_a?(Prism::BlockArgumentNode)
        raise Unsupported, "anonymous block argument (#{loc(node)})" if node.block.expression.nil?
        x = node.block.expression
        # `f(&method(:g))` は Method#to_proc の lambda をそのまま渡す（docs/decisions/2026-12-18-catch-throw-method.md）。
        # expr を通さずに読む（harness/locate.rb が expr の呼び出しを包むと Method の値と見分けられなくなる）
        e = if x.is_a?(Prism::CallNode) && x.receiver.nil? && x.name == :method &&
               !(@ctx && (@ctx[:members].include?("method") || @ctx[:sfuncs]&.include?("method")))
              method_obj(x)[:args][0]
            else
              expr(x)
            end
        # `f(&proc { ... })` は、意味論の AST では `f { ... }` と区別できない（break / return の行き先が違う）ので読まない。
        raise Unsupported, "& with a proc literal (#{loc(node)})" if e[:t] == "proc" && !e[:lambda]
        # 書き換えれば、意味論が挙動を定める呼び出しにできるか
        @proc_passed = true if recv && SourceRewrite::HelperPass::MERGES.include?(name.to_sym) || x.is_a?(Prism::LocalVariableReadNode) && (recv ? !@class_methods.include?(name) : !@blk_methods.include?(name))
        e
      else
        proc_lit(node.block, false, block_lit: true)
      end
    if fn
      passed = yield_pass(fn, nil, args, pe, node, fn:) if node.block.is_a?(Prism::BlockArgumentNode)
      passed || { t: "call_proc", name: fn, args:, block: pe }
    elsif recv
      passed = yield_pass(name, recv, args, pe, node) || block_pass(node, name, recv, args, pe) if node.block.is_a?(Prism::BlockArgumentNode)
      # public_send は、名前で断られるメソッドのないファイルでは、send と同じ。`initialize` は、書かなくても private
      name = "__send__" if name == "public_send" && !@class_methods.include?(name) && public_only? && !@growth_source.b.match?(/[:"']initialize\b/n)
      passed || (node.block.is_a?(Prism::BlockArgumentNode) && !node.safe_navigation? && recv[:t] != "new" && nil_pass(name, recv, args, pe)) || { t: "send_proc", recv:, name:, args:, block: pe }
    elsif @ctx && @ctx[:members].include?(name)
      passed = yield_pass(name, { t: "self" }, args, pe, node) if node.block.is_a?(Prism::BlockArgumentNode)
      passed || { t: "send_proc", recv: { t: "self" }, name:, args:, block: pe }
    elsif @top_methods.include?(name)
      top_call_check(name, node)
      passed = yield_pass(name, nil, args, pe, node) if node.block.is_a?(Prism::BlockArgumentNode)
      passed || { t: "call_proc", name:, args:, block: pe }
    else
      raise Unsupported, "& on #{name} without a receiver (#{loc(node)})"
    end
  end

  # Hash を最後の引数にとる組み込みのメソッド（括弧のない `"k" => v` を Hash リテラルに読む）
  HASH_LAST_ARG = %i[sub gsub sub! gsub!].freeze

  # docs/decisions/2026-12-14-kernel-conversions-more.md: `Integer(x, exception: false)`・`Float(x, exception: false)` は
  # `nil.%conv("Integer?", x)`・`nil.%conv("Float?", x)`（`exception: true` は書かないのと同じ）。大文字で始まる名前は
  # メソッドとして定義できないので、レシーバなしならいつも Kernel の関数
  def conv_exception_call?(node)
    node.receiver.nil? && %i[Integer Float].include?(node.name) && !node.block &&
      node.arguments&.arguments&.last.is_a?(Prism::KeywordHashNode)
  end

  def conv_exception_call(node)
    *pos, kw = node.arguments.arguments
    el = kw.elements
    ok = el.size == 1 && el[0].is_a?(Prism::AssocNode) && el[0].key.is_a?(Prism::SymbolNode) &&
         el[0].key.unescaped == "exception" && (el[0].value.is_a?(Prism::TrueNode) || el[0].value.is_a?(Prism::FalseNode))
    raise Unsupported, "#{node.name}() with keyword arguments other than exception: true/false (#{loc(node)})" unless ok
    name = node.name.to_s
    arity = name == "Integer" ? [1, 2] : [1]
    raise Unsupported, "#{name}() with #{pos.size} arguments (#{loc(node)})" unless arity.include?(pos.size)
    args = pos.map do |a|
      raise Unsupported, "argument #{a.class} (#{loc(a)})" if a.is_a?(Prism::SplatNode) || a.is_a?(Prism::BlockArgumentNode)
      expr(a)
    end
    kind = el[0].value.is_a?(Prism::FalseNode) ? "#{name}?" : name
    { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: kind }] + args }
  end

  # docs/decisions/2026-12-14-set-rest.md: Set#divide はブロックの引数の数で手順が変わる（2つなら互いに関係する要素の組に分ける）。
  # 意味論は `classify` で分ける形だけなので、`|v|` か引数なしのブロックリテラルだけを読む（`&p` は数がわからない）
  def divide_block_check(node)
    ps = node.block.is_a?(Prism::BlockNode) ? node.block.parameters : :arg
    ok = ps.nil? || (ps.is_a?(Prism::BlockParametersNode) && ps.locals.empty? && (pn = ps.parameters) &&
                     pn.requireds.size == 1 && pn.requireds[0].is_a?(Prism::RequiredParameterNode) && pn.optionals.empty? &&
                     pn.rest.nil? && pn.posts.empty? && pn.keywords.empty? && pn.keyword_rest.nil? && pn.block.nil?)
    raise Unsupported, "divide with a block that does not take exactly one parameter (#{loc(node)})" unless ok
  end

  # docs/decisions/2026-12-24-runtime-send.md: SendPass（source_rewrite_send.rb）が書く枝 `(:__sr_arm; e)` なら、e を読む。
  # e が読めなければ、その枝に来たときだけ意味論の対象外で止まる式にする。ほかの括弧は nil
  def guarded_arm(node)
    as = node.body.is_a?(Prism::StatementsNode) ? node.body.body : []
    return nil unless @rewritten && as.size == 2 && as[0].is_a?(Prism::SymbolNode) && as[0].unescaped == "#{SourceRewrite::PREFIX}arm"

    begin
      expr(as[1])
    rescue Unsupported => e
      { t: "send", recv: { t: "nil" }, name: "%oom:a send of a name whose call is not read: #{e.message.sub(/ \(line \d+\)\z/, "")}", args: [] }
    end
  end

  # docs/decisions/2026-12-16-rest-setter.md: 呼び出しの `*xs` は、最後の引数1つだけ。ユーザーのクラスのメソッドの呼び出し
  # `o.f(a, *xs)`（クラスの中でレシーバなしに書いた `f(*xs)` は `self.f(*xs)`）を内部のメソッド `o.%splat(:f, a, xs)` に、
  # `o.__send__(m, *xs)`・`o.send(m, *xs)` を `o.%splat(m, xs)` に読む。意味論はユーザーのクラスのオブジェクトの `%splat` だけを
  # 決める（objIntrospect）。組み込みのメソッド・トップレベルのメソッドの `*xs` は読まない
  def splat_call(node)
    raise Unsupported, "*x with a block (#{loc(node)})" if node.block
    as = node.arguments.arguments
    unless as.count { |a| a.is_a?(Prism::SplatNode) } == 1 && as.last.is_a?(Prism::SplatNode) && as.last.expression
      raise Unsupported, "*x other than one splat as the last argument (#{loc(node)})"
    end
    @capacities ||= [@program_root].then { |nodes| SourceRewrite.capacities(nodes.each { |n| nodes.concat(n.compact_child_nodes) }) }
    raise Unsupported, "a call with *x and too many arguments (#{loc(node)})" if SourceRewrite.overfull?(node, @capacities)
    name = node.name.to_s
    recv =
      if node.receiver.nil?
        raise Unsupported, "*x in a call of #{name} without a receiver outside its class (#{loc(node)})" unless @ctx && @ctx[:members]&.include?(name) && !@ctx[:init]
        { t: "self" }
      else
        raise Unsupported, "*x in a call with a constant receiver (#{loc(node)})" if node.receiver.is_a?(Prism::ConstantReadNode) || node.receiver.is_a?(Prism::ConstantPathNode)
        if private_name?(name) && !node.receiver.is_a?(Prism::SelfNode)
          raise Unsupported, "call of the private method #{name} with a receiver (#{loc(node)})"
        end
        expr(node.receiver)
      end
    pre = as[0..-2].map do |a|
      raise Unsupported, "argument #{a.class} (#{loc(a)})" if a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::BlockArgumentNode)
      expr(a)
    end
    if %w[__send__ send].include?(name) && node.receiver
      raise Unsupported, "#{name}(*x) without a method name (#{loc(node)})" if pre.empty?
      @proc_passed ||= :send
      return { t: "send", recv:, name: "%splat", args: pre + [expr(as.last.expression)] }
    end
    unless @class_methods.include?(name) && !RECEIVER_SENDS.include?(name) && !CoreMethods::OBJECT.include?(name)
      raise Unsupported, "*x in a call of #{name}, which is not a method of a class in the file (#{loc(node)})"
    end
    # 前に2つ以上の引数があって数が合わないと、CRuby 4.0.4 は例外の文の「given」に多すぎる数を書くことがある。
    # 合わないことがありうる def なら、数で場合分けする書き換えに任せる
    if pre.size >= 2 && find_nodes(@program_root, Prism::DefNode) { |d| d.is_a?(Prism::DefNode) && d.name == node.name && (d.parameters&.rest.nil? || d.parameters.requireds.size + d.parameters.posts.size > pre.size) }.any?
      raise Unsupported, "*x after two or more arguments in a call of #{name}, which does not take any number of arguments (#{loc(node)})"
    end
    { t: "send", recv:, name: "%splat", args: [{ t: "sym", v: name }] + pre + [expr(as.last.expression)] }
  end

  # docs/decisions/2026-12-16-rest-setter.md: `o.x = e`（attribute_write）の値は、代入のメソッド `x=` の値でなく e。
  # def で書いた代入のメソッドの名前なら `%t1 = o; %t2 = e; %t1.x=(%t2); %t2` と読む（o と e の評価は1回ずつ、この順）。
  # o が self かローカル変数で、e が値の決まったリテラル（Integer・Float・Symbol・nil・true・false）なら隠れた変数を使わない
  def setter_call(node)
    as = node.arguments&.arguments || []
    raise Unsupported, "attribute assignment with #{as.size} arguments (#{loc(node)})" unless as.size == 1
    name = node.name.to_s
    if private_name?(name) && !node.receiver.is_a?(Prism::SelfNode)
      raise Unsupported, "call of the private method #{name} with a receiver (#{loc(node)})"
    end
    recv = expr(node.receiver)
    args = call_args(node)
    simple_recv = node.receiver.is_a?(Prism::SelfNode) || node.receiver.is_a?(Prism::LocalVariableReadNode)
    simple_val = [Prism::IntegerNode, Prism::FloatNode, Prism::SymbolNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode].any? { |k| as[0].is_a?(k) }
    if simple_recv && simple_val
      return { t: "seq", first: { t: "send", recv:, name:, args: }, second: args[0] }
    end
    @asgn_tmp += 1
    r = "%asgn#{@asgn_tmp}r"
    v = "%asgn#{@asgn_tmp}v"
    { t: "seq", first: { t: "assign", name: r, value: recv },
      second: { t: "seq", first: { t: "assign", name: v, value: args[0] },
                second: { t: "seq", first: { t: "send", recv: { t: "var", name: r }, name:, args: [{ t: "var", name: v }] },
                          second: { t: "var", name: v } } } }
  end

  def call_args(node)
    args = node.arguments&.arguments || []
    # CRuby は、ブロックのない permutation の引数の数を、作った Enumerator を回すときに調べる
    if node.respond_to?(:name) && node.name == :permutation && args.size > 1 && node.block.nil? && !@class_methods.include?("permutation")
      raise Unsupported, "permutation with more than 1 argument (#{loc(node)})"
    end
    if node.respond_to?(:name) && node.name == :merge && node.receiver && args.size > SET_MERGE_MAX_ARGS && !@class_methods.include?("merge")
      raise Unsupported, "merge with more than #{SET_MERGE_MAX_ARGS} arguments (#{loc(node)})"
    end
    args.each_with_index.map do |a, i|
      if a.is_a?(Prism::KeywordHashNode) && node.is_a?(Prism::CallNode) && node.receiver && HASH_LAST_ARG.include?(node.name) && i == args.size - 1
        next hash_lit(a)
      end
      raise Unsupported, "argument #{a.class} (#{loc(a)})" if a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::BlockArgumentNode)
      expr(a)
    end
  end

  INT64 = (-(2**63))..(2**63 - 1)

  # docs/decisions/2026-12-18-bignum.md: Spinel は、両方が int64 に収まる整数リテラルの `**` と `<<` のうち、結果が int64 に
  # 収まらないものの型を Bignum に決める（src/analyze_infer.c の infer_int_pow_overflows・infer_int_shl_overflows）。
  # そうした式は値の決まった Bignum なので、そのリテラルとして読む（ほかの演算は int64 の値として実行し、あふれれば RangeError）。
  # `1 << 63` のように結果がちょうど 2**63 になる正の `<<` は Bignum にならない（Spinel は実行時に RangeError）
  def big_const_fold(node)
    return nil unless %i[** pow <<].include?(node.name) && !node.block && !node.safe_navigation? && !@class_methods.include?(node.name.to_s)
    args = node.arguments&.arguments
    return nil unless node.receiver && args&.size == 1
    # `**`・`pow` は `((2)) ** (70)` のようにかっこがあってもよい（`<<` は、かっこがあると int64 の型のまま）
    base, n = [node.receiver, args[0]].map { node.name == :<< ? _1 : Growth.strip(_1) }
    return nil unless [base, n].all?(Prism::IntegerNode)
    base = base.value
    n = n.value
    return nil unless INT64.cover?(base) && INT64.cover?(n) && n.positive?
    too_big = ->(bits) { raise Unsupported, "a Bignum constant with more than 2**20 bits (#{loc(node)})" if bits > 2**20 }
    if node.name != :<<
      return nil if base.between?(-1, 1)
      too_big.(base.abs.bit_length * n)
      v = base**n
      INT64.cover?(v) ? nil : v
    else
      return nil if base.zero?
      too_big.(base.abs.bit_length + n)
      v = base << n
      INT64.cover?(v) || v == 2**63 ? nil : v
    end
  end

  # `Enumerator__sr_1.new(…).to_enum(:each)`: 書き換えが `Enumerator.new { |y| … }`（harness/source_rewrite_generators.rb）と
  # `to_enum(:m)`・`enum_for(:m)`（harness/source_rewrite_enum_for.rb）から作る形。
  # 意味論の Enumerator は、覚えたメソッドに、ブロックを渡して受け手に呼ぶ。受け手はこのファイルのクラスのオブジェクトでもよい。
  # 値を2つずつ渡すものは `to_enum(:each_with_index)`（意味論が、ブロックに値を2つ渡すと数えているメソッド）
  def generator?(node)
    r = node.receiver
    @rewritten && node.name == :to_enum && r.is_a?(Prism::CallNode) && r.name == :new && r.receiver.is_a?(Prism::ConstantReadNode) &&
      r.receiver.name.start_with?("Enumerator#{SourceRewrite::PREFIX}")
  end

  # `[a, b].min`・`[a, b].max` と直接書いた形。CRuby は配列を作らずに比べ、`<=>` の受け手と引数が、変数に入れた配列と逆になる
  # （意味論の `aryLitMinMaxM`。docs/decisions/2026-12-24-eval-small-fixes.md）。違いが見えるのは、自作の `<=>` があるか、
  # 比べられない要素の例外を受けるときだけなので、ほかのファイルではふつうの `min`・`max` に読む。要素がどれも定数の式なら、CRuby も配列を作る
  def lit_min_max?(node)
    r = unparen(node.receiver) if node.receiver
    %i[min max].include?(node.name) && r.is_a?(Prism::ArrayNode) && (@class_methods.include?("<=>") || @rescues) && !node.safe_navigation? &&
      node.arguments.nil? && node.block.nil? && !r.elements.empty? && r.elements.none?(Prism::SplatNode) && !r.static_literal?
  end

  # 例外に中身のオブジェクトを持たせる `e.instance_variable_set(:@__sr_error, s)` と、取り出す `e.instance_variable_get(:@__sr_error)`
  # （harness/source_rewrite_errors.rb が作る文面だけ）。意味論の例外の値が cause を置くところに持つ。cause を読むファイルでは、中身と cause を
  # いっしょに持つオブジェクトを入れる
  def error_body?(node)
    return false unless @rewritten && %i[instance_variable_set instance_variable_get].include?(node.name)

    a = node.arguments&.arguments&.first
    a.is_a?(Prism::SymbolNode) && a.unescaped == "@__sr_error"
  end

  def error_body(node)
    e = expr(node.receiver)
    return { t: "send", recv: e, name: "cause", args: [] } if node.name == :instance_variable_get

    r = node.receiver
    r = r.body.body[0] while r.is_a?(Prism::ParenthesesNode)
    { t: "assign", name: r.name.to_s, value: exc_op("catch", e, expr(node.arguments.arguments[1])) }
  end

  # 起動したファイルの名前（`ruby FILE` の FILE）。定理は、読んだときと同じ名前で起動したときの話になる
  # （docs/decisions/2026-12-25-method-places.md）
  def program_file(node)
    raise Unsupported, "__FILE__ of a program without a file name (#{loc(node)})" unless @file.end_with?(".rb")

    @file
  end

  # `__FILE__ == $0`。読むのは起動するファイルだけなので、いつも真
  def started_file?(node)
    sides = [node.receiver, *node.arguments&.arguments]
    node.name == :== && node.block.nil? && sides.size == 2 && sides.partition { _1.is_a?(Prism::SourceFileNode) }.then { |f, g| f.size == 1 && g.size == 1 && g[0].is_a?(Prism::GlobalVariableReadNode) && %i[$0 $PROGRAM_NAME].include?(g[0].name) }
  end

  def call(node)
    return { t: "true" } if started_file?(node)
    return { t: "str", v: program_file(node) } if @rewritten && node.receiver.nil? && node.name == :__sr_file
    return { t: "const", name: { __sr_env: "ENV", __sr_stdin: "STDIN", __sr_zone: "$%zone", __sr_random: "$%random", __sr_clock: "$%clock", __sr_ruby: "$%ruby" }[node.name] } if @rewritten && node.receiver.nil? && %i[__sr_stdin __sr_env __sr_zone __sr_random __sr_clock __sr_ruby].include?(node.name)

    return error_body(node) if error_body?(node)

    # ブロックは、`size` が nil になる Enumerator の印（SourceRewrite::Pass#to_enum）
    if generator?(node)
      name, answered = node.arguments.arguments
      kept = answered ? { each: "%each_vis", each_with_index: "%each2_vis" }.fetch(name.unescaped.to_sym) : name.unescaped
      return { t: "new", class: "Enumerator", args: [expr(node.receiver), { t: "sym", v: kept }, node.block ? { t: "sym", v: "%unsized" } : { t: "nil" }] }
    end

    if lazy_stage?(node)
      raise Unsupported, "an Enumerator::Lazy that is not forced where it is built (#{loc(node)})" unless @lazy_forced.key?(node)
      return lazy_stage_call(node)
    end
    if node.receiver && !node.safe_navigation? && lazy_stage?(unparen(node.receiver))
      lazy_force_check(node)
      @lazy_forced[unparen(node.receiver)] = true
      node = node.copy(name: :to_a) if node.name == :force
      # docs/decisions/2026-12-15-enumerator-lazy-two.md: `eager` は段の Enumerator を回すふつうの Enumerator
      return { t: "send", recv: expr(node.receiver), name: "%lazy_eager", args: [] } if node.name == :eager
    end
    return exec_call(node) if exec_call?(node)
    return owned_call(node) if owned_call?(node)
    if node.receiver.nil? && @ctx&.dig(:rebind) && (r = exec_implicit(node))
      return r
    end
    return by_n_to_a_call(node) if by_n_to_a?(node)
    return { t: "send", recv: expr(node.receiver), name: "%lit_#{node.name}", args: [] } if lit_min_max?(node)
    return safe_nav_call(node) if node.safe_navigation? && !@safe_recv.key?(node.receiver)
    if (node.block || %i[freeze frozen? hash].include?(node.name)) && node.receiver && !node.receiver.is_a?(Prism::SelfNode) && private_name?(node.name.to_s)
      raise Unsupported, "call of the private method #{node.name} with a receiver (#{loc(node)})"
    end
    if %i[send __send__].include?(node.name) && node.receiver && (sent = node.arguments&.arguments&.first).respond_to?(:unescaped) &&
       (CORE_PRIVATE.include?(sent.unescaped) || sent.unescaped.start_with?("_enumerable_")) && [@class_methods, @class_fn_names].none? { _1.include?(sent.unescaped) }
      raise Unsupported, "send of the private method #{sent.unescaped} (#{loc(node)})"
    end
    # docs/decisions/2026-12-22-freeze.md
    return freeze_call(node) if %i[freeze frozen?].include?(node.name)
    # docs/decisions/2026-12-24-value-object-keys.md
    return conv_call("%hash", expr(node.receiver)) if node.name == :hash && node.receiver && node.arguments.nil? && node.block.nil? && !node.safe_navigation?
    # 数でない値の sum など（harness/source_rewrite_value_ops.rb）と、キーを同一性で比べる Hash（harness/source_rewrite_identity_hash.rb）
    @proc_passed ||= :send if SourceRewrite::ValueOpPass.wanted?(node) || node.name == :compare_by_identity
    # `s.split(nil)`・`s.each_byte.sum` など（harness/source_rewrite_strings.rb）
    @proc_passed ||= :send if SourceRewrite::StringFormPass.kind(node)
    # ブロックを使わない `xs.inject(1, :+) { … }` など（harness/source_rewrite_unused_blocks.rb）
    @proc_passed ||= :send if SourceRewrite::CountedBlockPass.unused?(node)
    return block_call(node) if node.block
    # 名前を渡す `inject(:+)`・`inject(op)` は、書き換え（harness/source_rewrite_inject.rb と CallPass）がブロックつきの形にする
    if %i[inject reduce].include?(node.name) && node.receiver && !node.block
      op = node.arguments&.arguments&.last
      raise Unsupported, "#{node.name}(#{op.slice}) (#{loc(node)})" if op.is_a?(Prism::SymbolNode) && !op.unescaped.match?(/\A[[:alpha:]_]/)
      @proc_passed = true
    end
    # その場で回さない lazy
    @proc_passed ||= :send if node.receiver && node.name == :lazy
    big = big_const_fold(node)
    return { t: "int", v: big.to_s } if big
    raise Unsupported, "#{node.name} (#{loc(node)})" if NO_BLOCK_KERNEL.include?(node.name.to_s) && node.receiver.nil?
    # raise と is_a?・kind_of?（引数にクラスの名前を書くので、ふつうの引数としては読まない）
    if node.receiver.nil? && node.name == :raise && !(@ctx && @ctx[:members].include?("raise"))
      return raise_node(node)
    end
    if node.receiver && %i[is_a? kind_of?].include?(node.name) && !@class_methods.include?(node.name.to_s) && !own_class_function?(node)
      return is_a_node(node)
    end
    if node.receiver && %i[encoding external_encoding].include?(node.name) && !node.arguments && (r = encoding_call(node))
      return r
    end
    if node.receiver && node.name == :encoding && !node.arguments && !node.safe_navigation? && !@safe_recv.key?(node.receiver) && !@foreign && !binary_text?
      return encoding_guard(node, "String") { |x| conv_call("%encoding_of", x) }
    end
    if node.receiver && %i[append_as_bytes setbyte <<].include?(node.name) && (r = utf8_write(node))
      return r
    end
    if CASE_OPTIONS.include?(node.name) && (r = case_option_call(node))
      return r
    end
    if (r = encoding_name_args(node))
      return r
    end
    if (r = class_value_call(node))
      return r
    end
    # docs/decisions/2026-12-14-kernel-conversions.md: `x.nil?` は `x.is_a?(NilClass)`。`nil?` を定義したクラスがなければ、
    # nil? が真になるのは nil だけで、NilClass を祖先に持つのも nil だけ（is_a? は定義し直させない）
    if node.receiver && node.name == :nil? && !node.arguments && !node.block && !@class_methods.include?("nil?") && !own_class_function?(node)
      return { t: "is_a", recv: expr(node.receiver), class: "NilClass" }
    end
    # docs/decisions/2026-12-22-class-values.md: `x.class`・`x.instance_of?(C)`（`x.class == C`）・`x.equal?(y)`。`class`・`equal?`
    # は定義し直させない名前なので、受け手のクラスによらない。`instance_of?` を定義したクラスがあれば、ふつうの呼び出しに読む
    if node.receiver && node.name == :class && !node.arguments
      return class_of(node, expr(node.receiver))
    end
    if node.receiver && node.name == :instance_of? && !@class_methods.include?("instance_of?") &&
       @class_nodes.keys.none? { |c| class_function_names(c).include?("instance_of?") } &&
       @module_defs.keys.none? { |m| module_function_names(m).include?("instance_of?") }
      c = node.arguments&.arguments || []
      unless c.size == 1 && c[0].is_a?(Prism::ConstantReadNode) && class_value_name?(c[0].name.to_s)
        raise Unsupported, "instance_of? without a single class argument (#{loc(node)})"
      end
      klass = expr(c[0])
      raise Unsupported, "instance_of? without a single class argument (#{loc(node)})" unless klass[:t] == "send"
      return { t: "binop", op: "==", lhs: class_of(node, expr(node.receiver)), rhs: klass }
    end
    if node.receiver && node.name == :equal?
      raise Unsupported, "equal? with other than one argument (#{loc(node)})" unless (node.arguments&.arguments || []).size == 1
      recv = expr(node.receiver)
      other = node.arguments.arguments[0]
      return { t: "seq", first: recv, second: { t: "true" } } if same_object?(node.receiver, other)
      if (x = integer_self(node.receiver, other))
        # 大きい Integer も、`x.numerator` などは x 自身
        return { t: "if", cond: { t: "is_a", recv: expr(x), class: "Integer" }, then: { t: "seq", first: recv, second: { t: "true" } },
                 else: conv_call(@writes_freeze ? "%same_frozen" : "%same", recv, expr(other)) }
      end
      return { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: @writes_freeze ? "%same_frozen" : "%same" }, recv] + call_args(node) }
    end
    # docs/decisions/2026-12-03-block-splat.md: `x.chunk_while { |a, b| ... }.to_a`・`x.slice_when { ... }.to_a` は、
    # 内部のメソッド `x.%chunk_while { ... }`・`x.%slice_when { ... }` に読む（CRuby は Enumerator を作り、to_a で回す）
    return slice_when_call(node) if slice_when_to_a?(node)
    # `v.with(x: e, ...)`（Data#with）は Hash を1つ渡す呼び出しに読む
    return with_call(node) if node.receiver && node.name == :with && keyword_args?(node)
    # Data のクラスの `C.new(x: e, ...)`。キーがメンバーを前から順に並べたものなら、位置の引数と同じ
    if node.receiver && node.name == :new && class_receiver?(node.receiver) && keyword_args?(node) &&
       (d = @struct_defs[node.receiver.name.to_s]) && data_define_call?(d[0])
      return data_kw_new(node, struct_member_list(d[0]))
    end
    # `x.step(to: e, by: s)`・`x.step(e, by: s)` は内部のメソッド `%step_kw` の呼び出しに読む
    return step_kw_send(node) if step_kw?(node)
    return re_last_call(node) if re_last_call?(node)
    re_setter_check(node)
    return tilde_call(node, call_args(node)) if node.receiver && %i[=~ !~].include?(node.name)
    return conv_exception_call(node) if conv_exception_call?(node)
    return splat_call(node) if (node.arguments&.arguments || []).any? { |a| a.is_a?(Prism::SplatNode) }
    # `h.default = "x"` は、書き換えられないリテラルを既定値にする（意味論の `%default_lit=`）
    if node.name == :default= && node.receiver && !@uses_default_setter && (v = node.arguments.arguments[0]).is_a?(Prism::StringNode) && (v = expr(v))[:t] == "str"
      return { t: "send", recv: expr(node.receiver), name: "%default_lit=", args: [v] }
    end
    return setter_call(node) if node.attribute_write? && @def_setters.include?(node.name.to_s) && node.receiver && !node.block
    args = call_args(node)
    name = node.name.to_s
    # `$~` を読むスコープの `a.match(...)` は `$~` に入れる
    if @re_scope && node.receiver && name == "match"
      raise Unsupported, "match inside a proc in a method that reads $~ (#{loc(node)})" if @in_proc
      return { t: "assign", name: "$~", value: { t: "send", recv: expr(node.receiver), name: "%match_md", args: args } }
    end
    if name == "block_given?" && node.receiver.nil?
      raise Unsupported, "block_given? with arguments (#{loc(node)})" unless args.empty?
      # Proc の本体では CRuby と Spinel で値が違う。`&blk` を受け取るメソッドでは意味論の印がない
      raise Unsupported, "block_given? inside a proc (#{loc(node)})" if @in_proc
      raise Unsupported, "block_given? in a method with a &block parameter (#{loc(node)})" if @in_blk_method
      kernel_call_check(name, node)
      return { t: "block_given" }
    end

    if node.receiver.nil?
      kernel_call_check(name, node) if %w[puts p].include?(name)
      return { t: "puts", args: args } if name == "puts"
      # `p(a, ...)`: inspect を1行ずつ出し、引数なしは nil、1つはその値、2つ以上は配列を返す
      return { t: "p", args: args } if name == "p"
      # モジュールの関数の本体（と本体の定数の式）では、モジュールの関数を先に探す
      if @ctx && @ctx[:sfuncs]&.include?(name)
        return { t: "send", recv: conv_call("%class_const", { t: "str", v: @ctx[:mod] }), name: "%vcall", args: [{ t: "sym", v: name }] } if @class_names.include?(@ctx[:mod]) && (late_vcall?(node, name) || late_function?(node, name))
        return { t: "call", name: "#{@ctx[:mod]}.#{name}", args: args }
      end
      if (r = class_self_call(name, args, node))
        return r
      end
      raise Unsupported, "#{name} before its definition (#{loc(node)})" if @early_names.key?(node)
      # 持たないクラスの値では、CRuby は NameError、`self.m` は NoMethodError
      raise Unsupported, "#{name} without a receiver that a class with the module may not have (#{loc(node)})" if node.variable_call? && @ctx && @ctx[:lacked]&.include?(name)
      # クラスの中で、そのクラスのメンバーをレシーバなしで呼ぶのは self.m（initialize の中では意味論の対象外になる）
      if @ctx && @ctx[:members].include?(name)
        return { t: "send", recv: { t: "self" }, name: "%vcall", args: [{ t: "sym", v: name }] } if late_vcall?(node, name)
        return reinit_send(true, { t: "self" }, args) || { t: "send", recv: { t: "self" }, name:, args: } if name == "initialize"
        return { t: "send", recv: { t: "self" }, name: name, args: args }
      end
      # 開いた組み込みのクラスの中で、組み込みのメソッドをレシーバなしで呼ぶ（`to_s + "x"` は `self.to_s + "x"`）
      if @ctx && @ctx[:builtin] && SENDS.include?(name) && !@top_methods.include?(name) && !(node.variable_call? && !Object.const_get(@ctx[:builtin]).method_defined?(name))
        return reinit_send(true, { t: "self" }, args) || { t: "send", recv: { t: "self" }, name:, args: } if name == "initialize"
        return { t: "send", recv: { t: "self" }, name: name, args: args }
      end
      # `print`・`format`・`sprintf`・`printf`（docs/decisions/2026-12-03-format-print.md）。クラスのメンバーかモジュールの
      # 関数に同じ名前のメソッドがあれば、上でそちらの呼び出しとして読んでいる（トップレベルにはこの名前を定義できない。top_def_name）
      kernel_call_check(name, node) if %w[print format sprintf printf].include?(name)
      case name
      when "print"
        # 引数なしの print は $_ を出す。`$_` を書き換えるのは gets・readline で、spinelean の Ruby では StringIO のものだけなので、
        # StringIO のないプログラムなら `$_` はいつも nil で、何も出さない
        raise Unsupported, "print without arguments (#{loc(node)})" if args.empty? && @required.include?("stringio")
        return { t: "print", args: args }
      when "format", "sprintf"
        raise Unsupported, "#{name} without arguments (#{loc(node)})" if args.empty?
        # format(fmt, a, ...) は fmt.%format(a, ...)。評価の順（fmt、a、...）は同じ
        return { t: "send", recv: args[0], name: "%format", args: args[1..] }
      when "Rational", "Complex"
        # docs/decisions/2026-12-15-rational-complex.md: `Rational(a)`・`Rational(a, b)`・`Complex(a)`・`Complex(a, b)` は
        # 意味論の組み込みのクラスの new（初期化が CRuby と同じ値を作る）
        raise Unsupported, "#{name}() with #{args.size} arguments (#{loc(node)})" unless [1, 2].include?(args.size)
        return { t: "new", class: name, args: args }
      when "Integer", "Float", "String", "Array"
        # docs/decisions/2026-12-14-kernel-conversions.md: 変換関数 `Integer(x)`・`Integer(s, base)`・`Float(x)`・`String(x)`・
        # `Array(x)` は内部のメソッド `nil.%conv("Integer", x, ...)`（大文字で始まる名前はメソッドとして定義できない）。
        # `exception:` のキーワード引数は上の conv_exception_call が読む
        arity = name == "Integer" ? [1, 2] : [1]
        raise Unsupported, "#{name}() with #{args.size} arguments (#{loc(node)})" unless arity.include?(args.size)
        return { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: name }] + args }
      when "printf"
        raise Unsupported, "printf without arguments (#{loc(node)})" if args.empty?
        # printf(fmt, a, ...) は print(format(fmt, a, ...))（printf の値も nil）
        return { t: "print", args: [{ t: "send", recv: args[0], name: "%format", args: args[1..] }] }
      end
      return throw_call(node, args) if name == "throw"
      return method_obj(node) if name == "method"
      # 整数と Float だけの Marshal（harness/library_sources/marshal.rb）
      if @rewritten && (kind = { "#{SourceRewrite::PREFIX}marshal_leaf" => "%marshal_dump", "#{SourceRewrite::PREFIX}marshal_unleaf" => "%marshal_load" }[name])
        return { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: kind }, args[0]] }
      end
      # harness/source_rewrite_libraries.rb が足した「ここから先は意味論の対象外」の印。`%` を含む名前はどのクラスも持たない
      # Enumerator::Chain などの new と、組み込みの値の `to_enum`（harness/source_rewrite_enum_classes.rb・source_rewrite_enum_for.rb）
      if @rewritten && (kind = ENUM_MAKERS[name.delete_prefix(SourceRewrite::PREFIX)]) && name.start_with?(SourceRewrite::PREFIX)
        return { t: "new", class: kind, args: } unless kind.start_with?("%")
        # Struct の `each` などを `&b` で受け取って上書きしたクラス。Enumerator は `yield` するメソッドだけを回せる
        if kind == "%to_enum_core" && find_nodes(@pass_root, Prism::DefNode) { |d| d.is_a?(Prism::DefNode) && d.name.to_s == args[1][:v] && d.parameters&.block }.any?
          return { t: "send", recv: { t: "nil" }, name: "%oom:to_enum of a method with a block parameter", args: [] }
        end
        return { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: kind }, *args] }
      end
      if name == "#{SourceRewrite::PREFIX}out_of_model" && args.size == 1 && args[0][:t] == "str"
        return { t: "send", recv: { t: "nil" }, name: "%oom:#{args[0][:v]}", args: [] }
      end
      # ファイルの中で定義していないメソッドをレシーバなしで呼ぶ形は読まない。意味論はこれを NoMethodError にするが、
      # CRuby では Kernel のメソッド（rand など）が動き、引数も括弧もない `foo` は NameError になり、
      # Spinel はコンパイルを断る。どれも意味論と食い違うので、spinelean の Ruby では呼ぶメソッドをファイルの中で定義する
      unless @top_methods.include?(name)
        kind = Object.private_method_defined?(name) || Object.method_defined?(name) ? "Kernel method" : "undefined method"
        raise Unsupported, "#{kind} #{name} without a receiver (#{loc(node)})"
      end
      # トップレベルのメソッドの呼び出し。self のクラスが同じ名前のメソッドを持つかもしれないところでは読まない
      top_call_check(name, node)
      return { t: "call", name: name, args: args }
    end

    # モジュールの関数の本体の中の `self.g(...)`
    if node.receiver.is_a?(Prism::SelfNode) && @ctx && @ctx[:sfuncs]
      return { t: "call", name: "#{@ctx[:mod]}.#{name}", args: args } if @ctx[:sfuncs].include?(name)
      if (r = class_self_call(name, args, node))
        return r
      end
      raise Unsupported, "self.#{name} in a module function (only a module function) (#{loc(node)})" unless class_self?
    end
    # モジュールの関数の呼び出し `M.f(args)` と、クラスの関数の呼び出し `C.f(args)`
    if node.receiver.is_a?(Prism::ConstantReadNode) &&
       ((@module_defs.key?(node.receiver.name.to_s) && module_function_names(node.receiver.name.to_s).include?(name)) ||
        (@class_nodes.key?(node.receiver.name.to_s) && class_function_names(node.receiver.name.to_s).include?(name)))
      # 本体の定数の式の中では、本体でまだ定義していない関数を呼ばない（Ruby では NoMethodError）
      if @ctx && @ctx[:const_init] && @ctx[:mod] == node.receiver.name.to_s && !@ctx[:sfuncs].include?(name)
        raise Unsupported, "#{node.receiver.name}.#{name} before its definition in the body (#{loc(node)})"
      end
      return { t: "call", name: "#{node.receiver.name}.#{name}", args: args }
    end
    # docs/decisions/2026-12-15-math-functions.md・2026-12-15-math-module.md: `Math.f(x, ...)` は内部のメソッド
    # `nil.%math("f", x, ...)`（このファイルで Math を定義していないときだけ。レシーバの nil と "f" は何もしないので、評価の順は
    # 引数だけ）。`Math.frexp(x)` は `[nil.%math("frexp", x), nil.%math("%frexp_exp", x)]` で、x は2回評価しても同じになるもの
    # （リテラル・定数・ローカル変数）だけ。`Math.lgamma(x)` も同じ形（docs/decisions/2026-12-22-math-libm-rest.md）
    if math_module?(node.receiver) && MATH_FUNCTIONS.key?(name)
      raise Unsupported, "Math.#{name} with a block (#{loc(node)})" if node.block
      unless MATH_FUNCTIONS[name].include?(args.size)
        raise Unsupported, "Math.#{name} with #{args.size} arguments (#{loc(node)})"
      end
      if (second = { "frexp" => "%frexp_exp", "lgamma" => "%lgamma_sign" }[name])
        x = node.arguments&.arguments || []
        unless x.size == 1 && ARRAY_NEW_FILL.any? { |k| x[0].is_a?(k) }
          raise Unsupported, "Math.#{name}(x) with x other than a literal, a constant or a local variable (#{loc(node)})"
        end
        return { t: "array", elems: [name, second].map { |f| { t: "send", recv: { t: "nil" }, name: "%math", args: [{ t: "str", v: f }, args[0]] } } }
      end
      return { t: "send", recv: { t: "nil" }, name: "%math", args: [{ t: "str", v: name }] + args }
    end
    # docs/decisions/2026-12-19-marshal.md: `Marshal.dump(v)`・`Marshal.load(s)`（`restore` も）は内部の変換
    # `nil.%conv("%marshal_dump", v)`・`nil.%conv("%marshal_load", s)`（このファイルで Marshal を定義していないときだけ）。
    # IO と深さの上限の引数、`load` の proc・`freeze:` は読まない
    if builtin_module?(node.receiver, :Marshal) && %w[dump load restore].include?(name)
      raise Unsupported, "Marshal.#{name} with a block (#{loc(node)})" if node.block
      raise Unsupported, "Marshal.#{name} with #{args.size} arguments (#{loc(node)})" unless args.size == 1
      kind = name == "dump" ? "%marshal_dump" : "%marshal_load"
      return { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: kind }, args[0]] }
    end
    # 値として書いたクラスの `C === x`・`C.name`・`C == D` など（docs/decisions/2026-12-22-class-values.md）
    if class_receiver?(node.receiver) && CLASS_VALUE_SENDS.include?(name) && (class_value_name?(node.receiver.name.to_s) || module_value?(node.receiver.name.to_s))
      recv = expr(node.receiver)
      raise Unsupported, "#{name} with #{args.size} arguments (#{loc(node)})" unless args.size == (%w[=== == !=].include?(name) ? 1 : 0)
      return %w[== !=].include?(name) ? binop_node(name, recv, args[0]) : { t: "send", recv:, name:, args: }
    end
    if class_receiver?(node.receiver)
      if node.receiver.name == :Data && name == "define"
        raise Unsupported, "Data.define outside a top-level constant or a class definition (#{loc(node)})"
      end
      # docs/decisions/2026-12-14-set.md: `Set.new`・`Set.new(e)`・`Set[a, b]` は意味論の組み込みのクラス Set の new
      if node.receiver.name == :Set && !@class_names.include?("Set")
        raise Unsupported, "Set.new with a block (#{loc(node)})" if node.block
        if name == "[]"
          return { t: "new", class: "Set", args: [{ t: "array", elems: args }] }
        elsif name == "new"
          raise Unsupported, "Set.new with #{args.size} arguments (#{loc(node)})" if args.size > 1
          return { t: "new", class: "Set", args: args }
        end
      end
      # docs/decisions/2026-12-17-stringio.md: `StringIO.new`・`StringIO.new(s)` は意味論の組み込みのクラス StringIO の new
      # （`require "stringio"` を最初に書いたプログラムだけ。モードの引数・ブロックは読まない）
      if node.receiver.name == :StringIO && !@class_names.include?("StringIO")
        raise Unsupported, "StringIO without require \"stringio\" at the top (#{loc(node)})" unless @required.include?("stringio")
        raise Unsupported, "StringIO.#{name} (#{loc(node)})" unless name == "new"
        raise Unsupported, "StringIO.new with a block (#{loc(node)})" if node.block
        raise Unsupported, "StringIO.new with #{args.size} arguments (#{loc(node)})" if args.size > 1
        return { t: "new", class: "StringIO", args: args }
      end
      # docs/decisions/2026-12-17-mutex-queue.md: `Mutex.new`・`Queue.new`・`Queue.new(a)` は意味論の組み込みのクラス
      # Thread::Mutex・Thread::Queue の new
      if %i[Mutex Queue].include?(node.receiver.name) && !@class_names.include?(node.receiver.name.to_s) && name == "new"
        raise Unsupported, "#{node.receiver.name}.new with a block (#{loc(node)})" if node.block
        max = node.receiver.name == :Mutex ? 0 : 1
        raise Unsupported, "#{node.receiver.name}.new with #{args.size} arguments (#{loc(node)})" if args.size > max
        return { t: "new", class: "Thread::#{node.receiver.name}", args: args }
      end
      # docs/decisions/2026-12-16-time-utc.md: `Time.at(...)`・`Time.utc(...)`・`Time.gm(...)` は内部のメソッド `nil.%time_at(...)`・
      # `nil.%time_utc(...)`（レシーバの nil は何もしないので、評価の順は引数だけ）
      if node.receiver.name == :Time && !@class_names.include?("Time") && %w[at utc gm].include?(name) && node.block.nil? && !args.empty?
        return { t: "send", recv: { t: "nil" }, name: (name == "at" ? "%time_at" : "%time_utc"), args: args }
      end
      raise Unsupported, "constant method #{node.receiver.name}.#{name} (#{loc(node)})" unless name == "new"
      # `Enumerator.new { |y| ... }` は、harness/source_rewrite_generators.rb が書き換えた形だけを読む（書き換えられないものは、ここに来る）
      raise Unsupported, "Enumerator.new (#{loc(node)})" if node.receiver.name == :Enumerator
      raise Unsupported, "Struct.new outside a top-level constant or a class definition (#{loc(node)})" if node.receiver.name == :Struct
      raise Unsupported, "#{node.receiver.name}.new on a module (#{loc(node)})" if @module_defs.key?(node.receiver.name.to_s)
      # docs/decisions/2026-12-13-class-consts-functions.md: `Array.new(n)`・`Array.new(n, v)` は `[v] * n`（v を省けば nil）。
      # どれも同じ1つの v を n 個並べる。v はリテラル・定数・ローカル変数だけ（評価の順が n、v から v、n に入れ替わっても変わらないもの）
      if node.receiver.name == :Array && !@class_names.include?("Array")
        raise Unsupported, "Array.new with a block (#{loc(node)})" if node.block
        raise Unsupported, "Array.new with #{args.size} arguments (#{loc(node)})" unless [1, 2].include?(args.size)
        v = node.arguments.arguments[1]
        unless v.nil? || ARRAY_NEW_FILL.any? { |k| v.is_a?(k) }
          raise Unsupported, "Array.new(n, v) with v other than a literal or a constant (#{loc(node)})"
        end
        # `Array.new([1, 2])` は、引数の配列の写し（リテラルなら、そのまま）
        return args[0] if args.size == 1 && node.arguments.arguments[0].is_a?(Prism::ArrayNode)
        # 負の長さと大きすぎる長さの例外のメッセージは `[v] * n` と違うので、例外を受け止めるプログラムでは先に長さを調べる
        # 長さがリテラルでなければ `%array_size` が調べる。値が1つだけなら、写す配列かもしれない（`%array_new`）
        size = args[0]
        unless size[:t] == "int" && (0..2**30).cover?(size[:v].to_i)
          return conv_call("%array_new", size) if args.size == 1

          size = conv_call("%array_size", size)
        end
        return { t: "binop", op: "*", lhs: { t: "array", elems: [args[1] || { t: "nil" }] }, rhs: size }
      end
      # `String.new`・`String.new(s)` は、同じ中身の書き換えできる String を作る内部のメソッド `%str_new`
      # （docs/decisions/2026-12-07-mutable-string.md。`String.new` は空の文字列の）。キーワード引数（capacity: など）は読まない
      if node.receiver.name == :String && !@class_names.include?("String")
        raise Unsupported, "String.new with #{args.size} arguments (#{loc(node)})" if args.size > 1
        made = { t: "send", recv: args[0] || { t: "str", v: "" }, name: "%str_new", args: [] }
        # `String.new` は ASCII-8BIT。エンコーディングで結果が変わりうるファイルでは、バイト列で持つ
        return made if !args.empty? || !byte_new?

        return { t: "send", recv: made, name: "force_encoding", args: [{ t: "str", v: "ASCII-8BIT" }] }
      end
      # `Hash.new`・`Hash.new(d)`。既定値 d の後にキーと値はない。ブロックつきは上で読まない
      if node.receiver.name == :Hash
        raise Unsupported, "Hash.new with #{args.size} arguments (#{loc(node)})" if args.size > 1
        return { t: "hash", elems: [args[0] || { t: "nil" }] }
      end
      # 組み込みの例外クラスの `C.new`・`C.new(m)` は、内部のメソッド `nil.%exc_new("C", m)`（m を省けば nil。
      # docs/decisions/2026-12-13-exception-methods.md）。レシーバの nil と "C" は何もしないので、評価の順は m だけ
      if EXC_CLASSES.include?(node.receiver.name.to_s) && !@class_names.include?(node.receiver.name.to_s)
        raise Unsupported, "#{node.receiver.name}.new with a block (#{loc(node)})" if node.block
        # `NameError.new(m, name)`
        named = args.pop if args.size == 2 && ExceptionNames::FAMILY.include?(node.receiver.name.to_s) && !node.arguments.arguments.any?(Prism::KeywordHashNode)
        raise Unsupported, "#{node.receiver.name}.new with #{args.size} arguments (#{loc(node)})" if args.size > 1
        return exc_op("named", exc_op("new", { t: "str", v: node.receiver.name.to_s }, args[0]), named) if named
        return exc_op("new", { t: "str", v: node.receiver.name.to_s }, args[0] || { t: "nil" }) if @exc_full
        return { t: "send", recv: { t: "nil" }, name: "%exc_new", args: [{ t: "str", v: node.receiver.name.to_s }, args[0] || { t: "nil" }] }
      end
      return regexp_new(node, args) if regexp_class?(node.receiver)
      # 組み込みのクラス（Ractor・String・例外クラスなど）の new は意味論にない。意味論はこのファイルで定義していないクラスの
      # new を NameError（定義する前に使った）にするので、ここで断る（2026-12-05）
      if CoreMethods::CLASSES.include?(node.receiver.name.to_s) && !@class_names.include?(node.receiver.name.to_s)
        raise Unsupported, "#{node.receiver.name}.new on a built-in class (#{loc(node)})"
      end
      # クラスの本体の定数の式の中では、このファイルのクラスのオブジェクトを作らない（Ruby では本体の残りの def がまだない）
      raise Unsupported, "#{node.receiver.name}.new in a constant of a class body (#{loc(node)})" if @ctx && @ctx[:class_const]
      return new_object(node, args)
    end

    # 引数のない `private` の後に定義したメソッドの名前は、self 以外のレシーバでは呼ばない（Ruby では NoMethodError）
    if private_name?(name) && !node.receiver.is_a?(Prism::SelfNode)
      raise Unsupported, "call of the private method #{name} with a receiver (#{loc(node)})"
    end
    recv = expr(node.receiver)
    # `!e`・`not e`。BasicObject#! で、spinelean の Ruby のクラスは再定義できない
    if name == "!" && args.empty?
      return { t: "not", arg: recv }
    end
    # 文字列リテラル % 配列リテラル（`"%d-%d" % [a, b]`）は format(fmt, a, b) と同じ形に読む。
    # 左辺が文字列だとわかっているときだけで、配列を作らない点のほかは評価の順も同じ（ほかの `s % x` は二項演算のまま）
    if name == "%" && args.size == 1 && args[0][:t] == "array" &&
       (node.receiver.is_a?(Prism::StringNode) || node.receiver.is_a?(Prism::InterpolatedStringNode))
      return { t: "send", recv: recv, name: "%format", args: args[0][:elems] }
    end
    # Range のリテラル % 幅（`(1..10) % 3`）は内部の名前 `%range_mod` に読む（Range#% は step の別名で、inspect だけが
    # `((1..10).%(3))` と違う。二項演算はヒープを持たないので、左辺が Range だとわかっているときだけ。ほかの `r % s` は二項演算のまま）
    if name == "%" && args.size == 1 && (range_literal?(node.receiver) ||
       @range_reads.include?(node.receiver))
      return { t: "send", recv: recv, name: "%range_mod", args: args }
    end
    if BINOPS.include?(name) && args.size == 1
      binop_node(name, recv, args[0])
    elsif name == "-@" && args.empty? && @freeze_literals && recv[:t] == "str" && node.receiver.is_a?(Prism::StringNode)
      raise Unsupported, "-\"...\" beside equal? in a program with StringIO (#{loc(node)})" if @hides_same
      @asks_same ? conv_call("%fstr", recv) : frozen_str(recv[:v])
    elsif name == "-@" && args.empty?
      @uses_num ? { t: "send", recv: recv, name: "-@", args: [] } : { t: "neg", arg: recv }
    elsif name == "+@" && args.empty? &&
          (node.receiver.is_a?(Prism::StringNode) || node.receiver.is_a?(Prism::InterpolatedStringNode))
      # 文字列のリテラルに直接書いた `+"..."` は、書き換えできる新しい String（リテラルは凍結しているので CRuby も Spinel も
      # 複製を返し、式展開の結果はほかから指されていないので複製と区別できない）。docs/decisions/2026-12-07-mutable-string.md
      { t: "send", recv: recv, name: "%str_new", args: [] }
    elsif %w[utc gmtime].include?(name) && args.empty? && time_new_call?(node.receiver) && @uses_time &&
          !@class_methods.include?(name)
      # `Time.at(0).utc` のように受け手が Time を作る呼び出しなら、書き換える先は誰も持っていないので UTC の新しい値と同じ。
      # ほかの呼び出し（`f(t).utc`・`a[0].utc`）は、変数や配列に入っている Time を返しうる
      { t: "send", recv: recv, name: "%getutc", args: [] }
    elsif INTROSPECT_SENDS.include?(name)
      @proc_passed ||= name != "respond_to?" && !(node.arguments&.arguments&.first.is_a?(Prism::SymbolNode) && @class_methods.include?(node.arguments.arguments[0].unescaped)) && :send
      # ユーザーのクラスのオブジェクトの `respond_to?(m)`・`__send__(m, ...)`・`send(m, ...)`（意味論の objIntrospectO。
      # docs/decisions/2026-12-16-object-introspect.md）。`private` のあるプログラムでは respond_to? を読まない（private は false）
      raise Unsupported, "#{name} with a block (#{loc(node)})" if node.block
      raise Unsupported, "#{name} with #{args.size} arguments (#{loc(node)})" if name == "respond_to?" ? args.size != 1 : args.empty?
      raise Unsupported, "respond_to? in a program with private methods (#{loc(node)})" if name == "respond_to?" && !@private_names.empty?
      { t: "send", recv: recv, name: name, args: args }
    elsif !args.empty? && (!@class_methods.include?(name) || BUILTIN_LITERALS.any? { |c| c === literal_receiver(node.receiver) }) && (name == "to_set" || (!@uses_io &&
          (%w[each_with_index each_entry].include?(name) || (%w[each_line detect].include?(name) && args.size > 1))))
      # `[1].to_set(5)` は `5.new`、`[1].each_entry(5)`・`[1].each_with_index(5)`・`"a".each_line(1, 2)`・`[1].detect(1, 2)` は回すまで
      # 例外にならない Enumerator で、意味論の引数の数の ArgumentError とは違う
      { t: "send", recv: { t: "nil" }, name: "%oom:#{name} with arguments", args: [] }
    elsif !args.empty? && name == "to_set" && node.block.nil? && !node.safe_navigation? && !node.receiver.is_a?(Prism::SelfNode)
      # 自作の to_set があるプログラムでも、組み込みの列挙できる値なら、引数は `[1].to_set(5)` と同じ扱いになる
      with_held(recv) do |r|
        { t: "if", cond: { t: "is_a", recv: r, class: "Enumerable" }, then: { t: "send", recv: { t: "nil" }, name: "%oom:to_set with arguments", args: [] }, else: { t: "send", recv: r, name:, args: } }
      end
    elsif args.size > 1 && %w[last chr digits].include?(name) && counted_by_value?(name, literal_receiver(node.receiver))
      # 引数の数より先に受け手の値を見る（空の整数の Range の `last` は [] を返し、負の数の `digits` は DomainError になる）
      { t: "send", recv: { t: "nil" }, name: "%oom:#{name} with #{args.size} arguments", args: [] }
    elsif !args.empty? && @class_methods.include?(name) && !@uses_io && %w[each_with_index each_entry].include?(name) && !own_receiver?(node.receiver)
      # 自作の同じ名前のメソッドがあると、受け手が組み込みの値か自作のクラスのオブジェクトかで、引数の扱いが変わる
      raise Unsupported, "#{name} with arguments beside a method with the same name (#{loc(node)})"
    elsif args.empty? && %w[inspect to_s].include?(name) && (@own_inspect || @uses_address) && !node.receiver.is_a?(Prism::SelfNode) && !node.safe_navigation?
      shown_twin(recv, name)
    elsif node.receiver.is_a?(Prism::SelfNode) && Object.private_method_defined?(name) && !%w[initialize method_missing].include?(name) && !(@ctx && @ctx[:members].include?(name))
      # `self.puts(x)` は private のメソッドも呼べる。評価器は受け手が `self` と書いたものかを知らない
      { t: "send", recv: { t: "nil" }, name: "%oom:self.#{name}", args: [] }
    elsif args.empty? && node.block.nil? && !node.safe_navigation? && (cls = BARE_ENUMERATORS[name])
      with_held(recv) do |r|
        { t: "if", cond: { t: "is_a", recv: r, class: cls }, then: conv_call("%to_enum_core", r, { t: "sym", v: name }), else: { t: "send", recv: r, name:, args: [] } }
      end
    elsif %w[[] slice].include?(name) && args.size == 1 && !%w[int str sym range].include?(args[0][:t]) && !node.safe_navigation? && makes_sequences?
      with_held(recv, args[0]) do |r, a|
        { t: "if", cond: { t: "if", cond: { t: "is_a", recv: r, class: "Array" }, then: { t: "is_a", recv: a, class: "Enumerator" }, else: { t: "false" } },
          then: { t: "send", recv: r, name: "%aref_seq", args: [a] }, else: { t: "send", recv: r, name:, args: [a] } }
      end
    elsif name == "initialize" && node.block.nil? && (sent = reinit_send(node.receiver.is_a?(Prism::SelfNode), recv, args))
      sent
    elsif SENDS.include?(name) || @class_methods.include?(name) || BUILTIN_ENUM_SENDS.include?(name) ||
          ENUMERATOR_SENDS.include?(name) || @class_fn_names.include?(name) || (name == "rationalize" && args.size <= 1)
      { t: "send", recv: recv, name: name, args: args }
    elsif !CORE_PRIVATE.include?(name) && !name.start_with?("_enumerable_") && (@implicit || late_call?)
      { t: "send", recv: recv, name: name, args: args }
    else
      raise Unsupported, "method call #{name} with receiver (#{loc(node)})"
    end
  end

  # できているオブジェクトの `initialize(...)`・`self.initialize(...)` は `send(:initialize, ...)`、受け手を書いた `o.initialize(...)` は
  # private なので `public_send` と同じ（意味論の reinitCall?）。自作の `send` があれば nil
  def reinit_send(own, recv, args)
    name = own ? "__send__" : "public_send"
    { t: "send", recv:, name:, args: [{ t: "sym", v: "initialize" }, *args] } unless @class_methods.include?(name)
  end

  BUILTIN_LITERALS = [Prism::ArrayNode, Prism::HashNode, Prism::RangeNode, Prism::StringNode, Prism::InterpolatedStringNode].freeze

  # かっこを外した受け手
  def literal_receiver(node)
    node = node.body.body[0] while node.is_a?(Prism::ParenthesesNode) && node.body.is_a?(Prism::StatementsNode) && node.body.body.size == 1
    node
  end

  # name に引数を渡しすぎたときの結果が、受け手 node の値で変わりうるか
  def counted_by_value?(name, node)
    case node
    when Prism::ArrayNode, Prism::StringNode then false
    when Prism::RangeNode then !(node.left.is_a?(Prism::IntegerNode) && node.right.is_a?(Prism::IntegerNode) && node.left.value < node.right.value)
    when Prism::IntegerNode then !node.value.between?(0, name == "chr" ? 255 : Float::INFINITY)
    else !@class_methods.include?(name)
    end
  end

  # 受け手が、このファイルのクラスのオブジェクト（`C.new(…)` か、そのクラスの中の self）か
  def own_receiver?(node)
    node = literal_receiver(node)
    node.nil? || node.is_a?(Prism::SelfNode) ||
      (node.is_a?(Prism::CallNode) && node.name == :new && node.receiver.is_a?(Prism::ConstantReadNode) && @class_names.include?(node.receiver.name.to_s))
  end

  # `require "lib"`（引数が文字列のリテラル1つで、lib が REQUIRE_LIBS のもの）なら lib
  def require_lib(node)
    return nil unless node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :require && node.block.nil?
    as = node.arguments&.arguments || []
    return nil unless as.size == 1 && as[0].is_a?(Prism::StringNode) && REQUIRE_LIBS.include?(as[0].unescaped)
    as[0].unescaped
  end

  # `(a..b)`（括弧の中が Range のリテラル1つ）か
  def range_literal?(node)
    node.is_a?(Prism::ParenthesesNode) && node.body.is_a?(Prism::StatementsNode) && node.body.body.size == 1 &&
      node.body.body[0].is_a?(Prism::RangeNode)
  end

  # 引数が `k: v, ...`（Symbol のキーのキーワード引数）だけか
  def keyword_args?(node)
    args = node.arguments&.arguments || []
    args.size == 1 && args[0].is_a?(Prism::KeywordHashNode)
  end

  # docs/decisions/2026-12-04-endless-step.md: レシーバつきの `step` で、最後の引数がキーワード引数か
  def step_kw?(node)
    node.receiver && (@rewritten && node.name == SourceRewrite::BuiltinKeywordPass::STEP || node.name == :step && node.arguments&.arguments&.last.is_a?(Prism::KeywordHashNode))
  end

  # ブロックなしの `x.step(e, by: s)` は、`x.step(to: e, by: s)` と、表示だけが違う（`by: nil` になりうる幅は、前から表示が対象外の印）
  def step_kw_send(node)
    call = { t: "send", recv: expr(node.receiver), name: "%step_kw", args: step_kw_args(node) }
    *pos, last = node.arguments.arguments
    return call unless node.name == :step && pos.any? && last.elements.none? { _1.value.is_a?(Prism::NilNode) }

    number = [Prism::IntegerNode, Prism::FloatNode, Prism::RationalNode].any? { last.elements[0].value.is_a?(_1) }
    { t: "send", recv: call, name: "%aseq_form", args: [{ t: "sym", v: number ? "step:e,by" : "?" }] }
  end

  # `step` のキーワード引数を、キーの Symbol と値を書いた順に並べた `%step_kw` の引数にする。キーは to・by だけ（CRuby の
  # num_step_extract_args）。位置の引数は終わり1つと by: の組（`x.step(e, by: s)`。`to:` と同じに読む）だけ。CRuby が
  # ArgumentError にする形（`x.step(e, to: m)`・`x.step(e, s, by: t)`・ほかのキー）は spinelean の Ruby の外にする。
  # クラスに step を定義していれば、レシーバがそのクラスのオブジェクトかもしれないので読まない
  def step_kw_args(node)
    # `x.__sr_kw_step(:to, e, :by, s)`: step を定義するクラスもあるファイルの、受け手が組み込みのクラスの値のとき
    return node.arguments.arguments.map { expr(_1) } if node.name != :step

    raise Unsupported, "step with keywords in a program that defines a step method (#{loc(node)})" if @class_methods.include?("step")
    *pos, kh = node.arguments.arguments
    pairs = keyword_pairs(kh)
    keys = pairs.map(&:first)
    raise Unsupported, "step with keywords other than to: and by: (#{loc(kh)})" unless (keys - %w[to by]).empty?
    unless pos.empty? || (pos.size == 1 && keys == ["by"])
      raise Unsupported, "step with positional arguments and keywords other than step(limit, by: s) (#{loc(node)})"
    end
    pos.each do |a|
      raise Unsupported, "argument #{a.class} (#{loc(a)})" if a.is_a?(Prism::SplatNode) || a.is_a?(Prism::BlockArgumentNode)
    end
    pairs = [["to", pos[0]]] + pairs unless pos.empty?
    pairs.flat_map { |k, v| [{ t: "sym", v: k }, expr(v)] }
  end

  # キーワード引数のキーと値の組（Symbol のキーだけ。重なりなし）。kh は KeywordHashNode
  def keyword_pairs(kh)
    pairs = kh.elements.map do |e|
      unless e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && !e.value.nil? && !e.value.is_a?(Prism::ImplicitNode)
        raise Unsupported, "keyword argument #{e.class} (only k: v with a symbol key) (#{loc(e)})"
      end
      [symbol_name(e.key), e.value]
    end
    keys = pairs.map(&:first)
    raise Unsupported, "repeated keyword argument (#{loc(kh)})" unless keys.uniq.size == keys.size
    pairs
  end

  def with_call(node)
    pairs = keyword_pairs(node.arguments.arguments[0])
    { t: "send", recv: expr(node.receiver), name: "with",
      args: [{ t: "hash", elems: [{ t: "nil" }] + pairs.flat_map { |k, v| [{ t: "sym", v: k }, expr(v)] } }] }
  end

  def data_kw_new(node, xs)
    pairs = keyword_pairs(node.arguments.arguments[0])
    keys = pairs.map(&:first)
    unless keys == xs.take(keys.size)
      raise Unsupported, "#{node.receiver.name}.new with keywords not in the member order #{xs.join(', ')} (#{loc(node)})"
    end
    new_object(node, pairs.map { |_, v| expr(v) })
  end

  # `C.new(args)`。C をまだ定義していないかもしれなければ、引数より前に定数 C を読んで NameError を写す（意味論の new は、引数の後に
  # クラスを探す）。書き換えで作った名前は、元の文面のどの定数がないのかがわからないので、そのままにする（定義の前なら意味論の対象外になる）
  def new_object(node, args)
    name = node.receiver.name.to_s
    made = { t: "new", class: name, args: }
    return made if scoped_const(name, node).include?("__sr_")
    # `P = Struct.new(...)` の P は、Spinel では代入より前にも使えるので、同じくそのまま
    return made if @const_names.include?(name)
    return { t: "seq", first: late_const(name, node), second: made } if late_class?(name, node)

    @class_names.include?(name) || @module_defs.key?(name) ? made : { t: "const", name: scoped_const(name, node) }
  end

  # レシーバがクラス（の名前の定数）か。ファイルの中で代入した定数は値なので、ふつうのレシーバとして読む
  # このファイルで定義していない組み込みの Math モジュールか
  def math_module?(recv) = builtin_module?(recv, :Math)

  # このファイルで定義していない組み込みのモジュール name（Math・Marshal）か
  def builtin_module?(recv, name)
    recv.is_a?(Prism::ConstantReadNode) && recv.name == name && !@module_defs.key?(name.to_s) &&
      !@class_names.include?(name.to_s) && !@const_names.include?(name.to_s)
  end

  def float_class?(recv)
    recv.is_a?(Prism::ConstantReadNode) && recv.name == :Float && !@module_defs.key?("Float") && !@class_names.include?("Float") &&
      !@const_names.include?("Float")
  end

  def class_receiver?(recv)
    recv.is_a?(Prism::ConstantReadNode) && !(@const_names.include?(recv.name.to_s) && !@class_names.include?(recv.name.to_s))
  end

  # Symbol のリテラルの名前。`%` で始まる2文字以上の名前は、意味論の中で使う名前と重なるので読まない
  def symbol_name(node)
    name = node.unescaped
    raise Unsupported, "symbol with invalid bytes (#{loc(node)})" unless name.dup.force_encoding("UTF-8").valid_encoding?
    raise Unsupported, "symbol :#{name.inspect} (names starting with % are reserved) (#{loc(node)})" if name.match?(/\A%./m)
    name
  end

  def loc(node) = "line #{node.location.start_line}"
end

if $PROGRAM_NAME == __FILE__
  path = ARGV.fetch(0) { abort "usage: ast.rb FILE.rb" }
  begin
    puts JSON.generate(SpinelAst.program(RequiredFiles.read(path), path))
  rescue SpinelAst::Unsupported => e
    warn "unsupported: #{e.message}"
    exit 2
  end
end
