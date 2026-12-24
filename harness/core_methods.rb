# frozen_string_literal: true

# CRuby の組み込みのクラスが持つメソッドの名前（spinelean の Ruby のメソッド名の形のものだけ）。
# harness/tables_check.rb --update の生成物（固定した CRuby を何も読み込まずに起動して調べる）。手で編集しない。
# make check の tables-check が、いまの CRuby と一致するかを確かめる。
module CoreMethods
  # 調べた CRuby の版
  RUBY = "4.0.4"
  # Object（Kernel を含む）と main が持つメソッド（public・private）
  OBJECT = %w[
    __callee__ __dir__ __id__ __method__ __send__ abort at_exit autoload autoload? binding block_given? caller
    caller_locations catch class clone define_method define_singleton_method display dup enum_for eql? equal? eval
    exec exit exit! extend fail fork format freeze frozen? gem gem_original_require gets global_variables hash
    include initialize initialize_clone initialize_copy initialize_dup inspect instance_eval instance_exec
    instance_of? instance_variable_defined? instance_variable_get instance_variable_set instance_variables
    instance_variables_to_inspect is_a? iterator? itself kind_of? lambda load local_variables loop method
    method_missing methods nil? object_id open p pp print printf private private_methods proc protected_methods
    public public_method public_methods public_send putc puts raise rand readline readlines
    remove_instance_variable require require_relative respond_to? respond_to_missing? ruby2_keywords select send
    set_trace_func singleton_class singleton_method singleton_method_added singleton_method_removed
    singleton_method_undefined singleton_methods sleep spawn sprintf srand syscall system tap test then throw
    to_enum to_s trace_var trap untrace_var using warn yield_self
  ].freeze
  # self になりうる組み込みのクラス・モジュールが、Object より手前で持つメソッド（public・private。Object より手前の祖先から
  # 継承したものと、Object・Kernel のメソッドを定義し直したものを含む）
  SELF_CLASSES = {
    "Integer" => %w[
      abs abs2 allbits? angle anybits? arg between? bit_length ceil ceildiv chr clamp clone coerce conj conjugate
      denominator digits div divmod downto dup eql? even? fdiv finite? floor gcd gcdlcm i imag imaginary infinite?
      inspect integer? lcm magnitude modulo negative? next nobits? nonzero? numerator odd? ord phase polar positive?
      pow pred quo rationalize real real? rect rectangular remainder round singleton_method_added size step succ
      times to_c to_f to_i to_int to_r to_s truncate upto zero?
    ].freeze,
    "Float" => %w[
      abs abs2 angle arg between? ceil clamp clone coerce conj conjugate denominator div divmod dup eql? fdiv
      finite? floor hash i imag imaginary infinite? inspect integer? magnitude modulo nan? negative? next_float
      nonzero? numerator phase polar positive? prev_float quo rationalize real real? rect rectangular remainder
      round singleton_method_added step to_c to_f to_i to_int to_r to_s truncate zero?
    ].freeze,
    "String" => %w[
      append_as_bytes ascii_only? b between? byteindex byterindex bytes bytesize byteslice bytesplice capitalize
      capitalize! casecmp casecmp? center chars chomp chomp! chop chop! chr clamp clear codepoints concat count
      crypt dedup delete delete! delete_prefix delete_prefix! delete_suffix delete_suffix! downcase downcase! dump
      dup each_byte each_char each_codepoint each_grapheme_cluster each_line empty? encode encode! encoding
      end_with? eql? force_encoding freeze getbyte grapheme_clusters gsub gsub! hash hex include? index initialize
      initialize_copy insert inspect intern length lines ljust lstrip lstrip! match match? next next! oct ord
      partition prepend replace reverse reverse! rindex rjust rpartition rstrip rstrip! scan scrub scrub! setbyte
      size slice slice! split squeeze squeeze! start_with? strip strip! sub sub! succ succ! sum swapcase swapcase!
      to_c to_f to_i to_r to_s to_str to_sym tr tr! tr_s tr_s! undump unicode_normalize unicode_normalize!
      unicode_normalized? unpack unpack1 upcase upcase! upto valid_encoding?
    ].freeze,
    "Struct" => %w[
      all? any? chain chunk chunk_while collect collect_concat compact count cycle deconstruct deconstruct_keys
      detect dig drop drop_while each each_cons each_entry each_pair each_slice each_with_index each_with_object
      entries eql? filter filter_map find find_all find_index first flat_map grep grep_v group_by hash include?
      initialize initialize_copy inject inspect lazy length map max max_by member? members min min_by minmax
      minmax_by none? one? partition reduce reject reverse_each select size slice_after slice_before slice_when sort
      sort_by sum take take_while tally to_a to_h to_s to_set uniq values values_at zip
    ].freeze,
    "Data" => %w[
      deconstruct deconstruct_keys eql? hash initialize initialize_copy inspect members to_h to_s with
    ].freeze,
    "Module" => %w[
      alias_method ancestors append_features attr attr_accessor attr_reader attr_writer autoload autoload?
      class_eval class_exec class_variable_defined? class_variable_get class_variable_set class_variables
      const_added const_defined? const_get const_missing const_set const_source_location constants define_method
      deprecate_constant extend_object extended freeze include include? included included_modules initialize
      initialize_clone inspect instance_method instance_methods method_added method_defined? method_removed
      method_undefined module_eval module_exec module_function name prepend prepend_features prepended private
      private_class_method private_constant private_instance_methods private_method_defined? protected
      protected_instance_methods protected_method_defined? public public_class_method public_constant
      public_instance_method public_instance_methods public_method_defined? refine refinements remove_class_variable
      remove_const remove_method ruby2_keywords set_temporary_name singleton_class? to_s undef_method
      undefined_instance_methods using
    ].freeze,
    "Enumerable" => %w[
      all? any? chain chunk chunk_while collect collect_concat compact count cycle detect drop drop_while each_cons
      each_entry each_slice each_with_index each_with_object entries filter filter_map find find_all find_index
      first flat_map grep grep_v group_by include? inject lazy map max max_by member? min min_by minmax minmax_by
      none? one? partition reduce reject reverse_each select slice_after slice_before slice_when sort sort_by sum
      take take_while tally to_a to_h to_set uniq zip
    ].freeze,
    "Comparable" => %w[
      between? clamp
    ].freeze
  }.freeze
  # 値のクラスが、Object より手前で持つ public のメソッド（Object・Kernel のメソッドを定義し直したものは含まない）
  VALUE_CLASSES = {
    "Integer" => %w[
      abs abs2 allbits? angle anybits? arg between? bit_length ceil ceildiv chr clamp clone coerce conj conjugate
      denominator digits div divmod downto dup eql? even? fdiv finite? floor gcd gcdlcm i imag imaginary infinite?
      inspect integer? lcm magnitude modulo negative? next nobits? nonzero? numerator odd? ord phase polar positive?
      pow pred quo rationalize real real? rect rectangular remainder round singleton_method_added size step succ
      times to_c to_f to_i to_int to_r to_s truncate upto zero?
    ].freeze,
    "Float" => %w[
      abs abs2 angle arg between? ceil clamp clone coerce conj conjugate denominator div divmod dup eql? fdiv
      finite? floor hash i imag imaginary infinite? inspect integer? magnitude modulo nan? negative? next_float
      nonzero? numerator phase polar positive? prev_float quo rationalize real real? rect rectangular remainder
      round singleton_method_added step to_c to_f to_i to_int to_r to_s truncate zero?
    ].freeze,
    "Rational" => %w[
      abs abs2 angle arg between? ceil clamp clone coerce conj conjugate denominator div divmod dup eql? fdiv
      finite? floor hash i imag imaginary infinite? inspect integer? magnitude modulo negative? nonzero? numerator
      phase polar positive? quo rationalize real real? rect rectangular remainder round singleton_method_added step
      to_c to_f to_i to_int to_r to_s truncate zero?
    ].freeze,
    "Complex" => %w[
      abs abs2 angle arg clone coerce conj conjugate denominator dup eql? fdiv finite? hash imag imaginary infinite?
      inspect integer? magnitude nonzero? numerator phase polar quo rationalize real real? rect rectangular
      singleton_method_added to_c to_f to_i to_int to_r to_s zero?
    ].freeze,
    "String" => %w[
      append_as_bytes ascii_only? b between? byteindex byterindex bytes bytesize byteslice bytesplice capitalize
      capitalize! casecmp casecmp? center chars chomp chomp! chop chop! chr clamp clear codepoints concat count
      crypt dedup delete delete! delete_prefix delete_prefix! delete_suffix delete_suffix! downcase downcase! dump
      dup each_byte each_char each_codepoint each_grapheme_cluster each_line empty? encode encode! encoding
      end_with? eql? force_encoding freeze getbyte grapheme_clusters gsub gsub! hash hex include? index insert
      inspect intern length lines ljust lstrip lstrip! match match? next next! oct ord partition prepend replace
      reverse reverse! rindex rjust rpartition rstrip rstrip! scan scrub scrub! setbyte size slice slice! split
      squeeze squeeze! start_with? strip strip! sub sub! succ succ! sum swapcase swapcase! to_c to_f to_i to_r to_s
      to_str to_sym tr tr! tr_s tr_s! undump unicode_normalize unicode_normalize! unicode_normalized? unpack unpack1
      upcase upcase! upto valid_encoding?
    ].freeze,
    "Symbol" => %w[
      between? capitalize casecmp casecmp? clamp downcase empty? encoding end_with? id2name inspect intern length
      match match? name next size slice start_with? succ swapcase to_proc to_s to_sym upcase
    ].freeze,
    "Array" => %w[
      all? any? append assoc at bsearch bsearch_index chain chunk chunk_while clear collect collect! collect_concat
      combination compact compact! concat count cycle deconstruct delete delete_at delete_if detect difference dig
      drop drop_while each each_cons each_entry each_index each_slice each_with_index each_with_object empty?
      entries eql? fetch fetch_values fill filter filter! filter_map find find_all find_index first flat_map flatten
      flatten! freeze grep grep_v group_by hash include? index inject insert inspect intersect? intersection join
      keep_if last lazy length map map! max max_by member? min min_by minmax minmax_by none? one? pack partition
      permutation pop prepend product push rassoc reduce reject reject! repeated_combination repeated_permutation
      replace reverse reverse! reverse_each rfind rindex rotate rotate! sample select select! shift shuffle shuffle!
      size slice slice! slice_after slice_before slice_when sort sort! sort_by sort_by! sum take take_while tally
      to_a to_ary to_h to_s to_set transpose union uniq uniq! unshift values_at zip
    ].freeze,
    "Hash" => %w[
      all? any? assoc chain chunk chunk_while clear collect collect_concat compact compact! compare_by_identity
      compare_by_identity? count cycle deconstruct_keys default default_proc delete delete_if detect dig drop
      drop_while each each_cons each_entry each_key each_pair each_slice each_value each_with_index each_with_object
      empty? entries eql? except fetch fetch_values filter filter! filter_map find find_all find_index first
      flat_map flatten freeze grep grep_v group_by has_key? has_value? hash include? inject inspect invert keep_if
      key key? keys lazy length map max max_by member? merge merge! min min_by minmax minmax_by none? one? partition
      rassoc reduce rehash reject reject! replace reverse_each select select! shift size slice slice_after
      slice_before slice_when sort sort_by store sum take take_while tally to_a to_h to_hash to_proc to_s to_set
      transform_keys transform_keys! transform_values transform_values! uniq update value? values values_at zip
    ].freeze,
    "Range" => %w[
      all? any? begin bsearch chain chunk chunk_while collect collect_concat compact count cover? cycle detect drop
      drop_while each each_cons each_entry each_slice each_with_index each_with_object end entries eql? exclude_end?
      filter filter_map find find_all find_index first flat_map grep grep_v group_by hash include? inject inspect
      last lazy map max max_by member? min min_by minmax minmax_by none? one? overlap? partition reduce reject
      reverse_each select size slice_after slice_before slice_when sort sort_by step sum take take_while tally to_a
      to_h to_s to_set uniq zip
    ].freeze,
    "Proc" => %w[
      arity binding call clone curry dup eql? hash inspect lambda? parameters ruby2_keywords source_location to_proc
      to_s yield
    ].freeze,
    "NilClass" => %w[
      inspect nil? rationalize to_a to_c to_f to_h to_i to_r to_s
    ].freeze,
    "TrueClass" => %w[
      inspect to_s
    ].freeze,
    "FalseClass" => %w[
      inspect to_s
    ].freeze
  }.freeze
  # トップレベルの定数のうち、クラス・モジュールの名前（このファイルで定義していなければ `C.new` を読まない）
  CLASSES = %w[
    ArgumentError Array BasicObject Binding Class ClosedQueueError Comparable Complex ConditionVariable Data
    DidYouMean Dir EOFError Encoding EncodingError Enumerable Enumerator Errno ErrorHighlight Exception FalseClass
    Fiber FiberError File FileTest Float FloatDomainError FrozenError GC Gem Hash IO IOError IndexError Integer
    Interrupt Kernel KeyError LoadError LocalJumpError Marshal MatchData Math Method Module Monitor MonitorMixin
    Mutex NameError NilClass NoMatchingPatternError NoMatchingPatternKeyError NoMemoryError NoMethodError
    NotImplementedError Numeric Object ObjectSpace Pathname Proc Process Queue Ractor Random Range RangeError
    Rational RbConfig Refinement Regexp RegexpError Ruby RubyVM RuntimeError ScriptError SecurityError Set Signal
    SignalException SizedQueue StandardError StopIteration String Struct Symbol SyntaxError SyntaxSuggest
    SystemCallError SystemExit SystemStackError Thread ThreadError ThreadGroup Time TracePoint TrueClass TypeError
    UnboundMethod UncaughtThrowError UnicodeNormalize Warning ZeroDivisionError
  ].freeze
  # トップレベルの定数の名前すべて（クラス名・定数名にさせない。ハーネスのプロセスが後から定義した定数は入らない）
  CONSTANTS = %w[
    ARGF ARGV ArgumentError Array BasicObject Binding CROSS_COMPILING Class ClosedQueueError Comparable Complex
    ConditionVariable Data DidYouMean Dir ENV EOFError Encoding EncodingError Enumerable Enumerator Errno
    ErrorHighlight Exception FalseClass Fiber FiberError File FileTest Float FloatDomainError FrozenError GC Gem
    Hash IO IOError IndexError Integer Interrupt Kernel KeyError LoadError LocalJumpError Marshal MatchData Math
    Method Module Monitor MonitorMixin Mutex NameError NilClass NoMatchingPatternError NoMatchingPatternKeyError
    NoMemoryError NoMethodError NotImplementedError Numeric Object ObjectSpace Pathname Proc Process Queue
    RUBYGEMS_ACTIVATION_MONITOR RUBY_COPYRIGHT RUBY_DESCRIPTION RUBY_ENGINE RUBY_ENGINE_VERSION RUBY_PATCHLEVEL
    RUBY_PLATFORM RUBY_RELEASE_DATE RUBY_REVISION RUBY_VERSION Ractor Random Range RangeError Rational RbConfig
    Refinement Regexp RegexpError Ruby RubyVM RuntimeError STDERR STDIN STDOUT ScriptError SecurityError Set
    Signal SignalException SizedQueue StandardError StopIteration String Struct Symbol SyntaxError SyntaxSuggest
    SystemCallError SystemExit SystemStackError TOPLEVEL_BINDING Thread ThreadError ThreadGroup Time TracePoint
    TrueClass TypeError UnboundMethod UncaughtThrowError UnicodeNormalize Warning ZeroDivisionError
  ].freeze
end
