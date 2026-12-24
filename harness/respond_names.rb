# frozen_string_literal: true

# CRuby の組み込みのクラスの値と、クラス・モジュールそのものが、`respond_to?` に何と答えるか。
# harness/tables_check.rb --update の生成物（harness/respond_probe.rb が、固定した CRuby を調べる）。手で編集しない。
module RespondNames
  RUBY = "4.0.4"
  # Object・Class・Module の値が持つ、public のメソッドと、そうでないメソッド
  OBJECT = [
    %w[
      ! != !~ <=> == === __id__ __send__ class clone define_singleton_method display dup enum_for eql? equal? extend
      freeze frozen? hash inspect instance_eval instance_exec instance_of? instance_variable_defined?
      instance_variable_get instance_variable_set instance_variables is_a? itself kind_of? method methods nil?
      object_id private_methods protected_methods public_method public_methods public_send remove_instance_variable
      respond_to? send singleton_class singleton_method singleton_methods tap then to_enum to_s yield_self
    ],
    %w[
      Array Complex Float Hash Integer Pathname Rational String __callee__ __dir__ __method__ ` abort at_exit autoload
      autoload? binding block_given? caller caller_locations catch eval exec exit exit! fail fork format gem
      gem_original_require gets global_variables initialize initialize_clone initialize_copy initialize_dup
      instance_variables_to_inspect iterator? lambda load local_variables loop method_missing open p pp print printf
      proc putc puts raise rand readline readlines require require_relative respond_to_missing? select set_trace_func
      singleton_method_added singleton_method_removed singleton_method_undefined sleep spawn sprintf srand syscall
      system test throw trace_var trap untrace_var warn
    ],
  ].freeze
  CLASS = [
    %w[
      ! != !~ < <= <=> == === > >= __id__ __send__ alias_method allocate ancestors attached_object attr attr_accessor
      attr_reader attr_writer autoload autoload? class class_eval class_exec class_variable_defined?
      class_variable_get class_variable_set class_variables clone const_defined? const_get const_missing const_set
      const_source_location constants define_method define_singleton_method deprecate_constant display dup enum_for
      eql? equal? extend freeze frozen? hash include include? included_modules inspect instance_eval instance_exec
      instance_method instance_methods instance_of? instance_variable_defined? instance_variable_get
      instance_variable_set instance_variables is_a? itself kind_of? method method_defined? methods module_eval
      module_exec name new nil? object_id prepend private_class_method private_constant private_instance_methods
      private_method_defined? private_methods protected_instance_methods protected_method_defined? protected_methods
      public_class_method public_constant public_instance_method public_instance_methods public_method
      public_method_defined? public_methods public_send refinements remove_class_variable remove_instance_variable
      remove_method respond_to? send set_temporary_name singleton_class singleton_class? singleton_method
      singleton_methods subclasses superclass tap then to_enum to_s undef_method undefined_instance_methods yield_self
    ],
    %w[
      Array Complex Float Hash Integer Pathname Rational String __callee__ __dir__ __method__ ` abort at_exit binding
      block_given? caller caller_locations catch const_added eval exec exit exit! extended fail fork format gem
      gem_original_require gets global_variables included inherited initialize initialize_clone initialize_copy
      initialize_dup instance_variables_to_inspect iterator? lambda load local_variables loop method_added
      method_missing method_removed method_undefined open p pp prepended print printf private proc protected public
      putc puts raise rand readline readlines remove_const require require_relative respond_to_missing? ruby2_keywords
      select set_trace_func singleton_method_added singleton_method_removed singleton_method_undefined sleep spawn
      sprintf srand syscall system test throw trace_var trap untrace_var using warn
    ],
  ].freeze
  MODULE = [
    %w[
      ! != !~ < <= <=> == === > >= __id__ __send__ alias_method ancestors attr attr_accessor attr_reader attr_writer
      autoload autoload? class class_eval class_exec class_variable_defined? class_variable_get class_variable_set
      class_variables clone const_defined? const_get const_missing const_set const_source_location constants
      define_method define_singleton_method deprecate_constant display dup enum_for eql? equal? extend freeze frozen?
      hash include include? included_modules inspect instance_eval instance_exec instance_method instance_methods
      instance_of? instance_variable_defined? instance_variable_get instance_variable_set instance_variables is_a?
      itself kind_of? method method_defined? methods module_eval module_exec name nil? object_id prepend
      private_class_method private_constant private_instance_methods private_method_defined? private_methods
      protected_instance_methods protected_method_defined? protected_methods public_class_method public_constant
      public_instance_method public_instance_methods public_method public_method_defined? public_methods public_send
      refinements remove_class_variable remove_instance_variable remove_method respond_to? send set_temporary_name
      singleton_class singleton_class? singleton_method singleton_methods tap then to_enum to_s undef_method
      undefined_instance_methods yield_self
    ],
    %w[
      Array Complex Float Hash Integer Pathname Rational String __callee__ __dir__ __method__ ` abort append_features
      at_exit binding block_given? caller caller_locations catch const_added eval exec exit exit! extend_object
      extended fail fork format gem gem_original_require gets global_variables included initialize initialize_clone
      initialize_copy initialize_dup instance_variables_to_inspect iterator? lambda load local_variables loop
      method_added method_missing method_removed method_undefined module_function open p pp prepend_features prepended
      print printf private proc protected public putc puts raise rand readline readlines refine remove_const require
      require_relative respond_to_missing? ruby2_keywords select set_trace_func singleton_method_added
      singleton_method_removed singleton_method_undefined sleep spawn sprintf srand syscall system test throw
      trace_var trap untrace_var using warn
    ],
  ].freeze
  # クラスから、その値が Object の値に加えて持つ public のメソッド、そうでないメソッド、持たないメソッド
  VALUES = {
    "ArgumentError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      %w[
        generate_snippet
      ],
      [],
    ],
    "Array" => [
      %w[
        & * + - << [] []= all? any? append assoc at bsearch bsearch_index chain chunk chunk_while clear collect
        collect! collect_concat combination compact compact! concat count cycle deconstruct delete delete_at delete_if
        detect difference dig drop drop_while each each_cons each_entry each_index each_slice each_with_index
        each_with_object empty? entries fetch fetch_values fill filter filter! filter_map find find_all find_index
        first flat_map flatten flatten! grep grep_v group_by include? index inject insert intersect? intersection join
        keep_if last lazy length map map! max max_by member? min min_by minmax minmax_by none? one? pack partition
        permutation pop prepend product push rassoc reduce reject reject! repeated_combination repeated_permutation
        replace reverse reverse! reverse_each rfind rindex rotate rotate! sample select select! shift shuffle shuffle!
        size slice slice! slice_after slice_before slice_when sort sort! sort_by sort_by! sum take take_while tally
        to_a to_ary to_h to_set transpose union uniq uniq! unshift values_at zip |
      ],
      [],
      [],
    ],
    "Binding" => [
      %w[
        eval implicit_parameter_defined? implicit_parameter_get implicit_parameters irb local_variable_defined?
        local_variable_get local_variable_set local_variables receiver source_location
      ],
      [],
      [],
    ],
    "ClosedQueueError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message result set_backtrace
      ],
      [],
      [],
    ],
    "Complex" => [
      %w[
        * ** + +@ - -@ / abs abs2 angle arg coerce conj conjugate denominator fdiv finite? imag imaginary infinite?
        integer? magnitude nonzero? numerator phase polar quo rationalize real real? rect rectangular
        singleton_method_added to_c to_f to_i to_int to_r zero?
      ],
      %w[
        marshal_dump
      ],
      [],
    ],
    "ConditionVariable" => [
      %w[
        broadcast marshal_dump signal wait
      ],
      [],
      %w[
        initialize_copy
      ],
    ],
    "Data" => [
      %w[
        deconstruct deconstruct_keys members to_h with
      ],
      [],
      [],
    ],
    "Dir" => [
      %w[
        all? any? chain chdir children chunk chunk_while close collect collect_concat compact count cycle detect drop
        drop_while each each_child each_cons each_entry each_slice each_with_index each_with_object entries fileno
        filter filter_map find find_all find_index first flat_map grep grep_v group_by include? inject lazy map max
        max_by member? min min_by minmax minmax_by none? one? partition path pos pos= read reduce reject reverse_each
        rewind seek select slice_after slice_before slice_when sort sort_by sum take take_while tally tell to_a to_h
        to_path to_set uniq zip
      ],
      [],
      [],
    ],
    "EOFError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "Encoding" => [
      %w[
        _dump ascii_compatible? dummy? name names
      ],
      [],
      [],
    ],
    "EncodingError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "Enumerator" => [
      %w[
        + all? any? chain chunk chunk_while collect collect_concat compact count cycle detect drop drop_while each
        each_cons each_entry each_slice each_with_index each_with_object entries feed filter filter_map find find_all
        find_index first flat_map grep grep_v group_by include? inject lazy map max max_by member? min min_by minmax
        minmax_by next next_values none? one? partition peek peek_values reduce reject reverse_each rewind select size
        slice_after slice_before slice_when sort sort_by sum take take_while tally to_a to_h to_set uniq with_index
        with_object zip
      ],
      [],
      [],
    ],
    "Exception" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "FalseClass" => [
      %w[
        & ^ |
      ],
      [],
      [],
    ],
    "Fiber" => [
      %w[
        alive? backtrace backtrace_locations blocking? kill raise resume storage storage= transfer
      ],
      [],
      [],
    ],
    "FiberError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "File" => [
      %w[
        << advise all? any? atime autoclose= autoclose? binmode binmode? birthtime chain chmod chown chunk chunk_while
        close close_on_exec= close_on_exec? close_read close_write closed? collect collect_concat compact count ctime
        cycle detect drop drop_while each each_byte each_char each_codepoint each_cons each_entry each_line each_slice
        each_with_index each_with_object entries eof eof? external_encoding fcntl fdatasync fileno filter filter_map
        find find_all find_index first flat_map flock flush fsync getbyte getc gets grep grep_v group_by include?
        inject internal_encoding ioctl isatty lazy lineno lineno= lstat map max max_by member? min min_by minmax
        minmax_by mtime none? one? partition path pid pos pos= pread print printf putc puts pwrite read read_nonblock
        readbyte readchar readline readlines readpartial reduce reject reopen reverse_each rewind seek select
        set_encoding set_encoding_by_bom size slice_after slice_before slice_when sort sort_by stat sum sync sync=
        sysread sysseek syswrite take take_while tally tell timeout timeout= to_a to_h to_i to_io to_path to_set
        truncate tty? ungetbyte ungetc uniq wait wait_priority wait_readable wait_writable write write_nonblock zip
      ],
      [],
      [],
    ],
    "Float" => [
      %w[
        % * ** + +@ - -@ / < <= > >= abs abs2 angle arg between? ceil clamp coerce conj conjugate denominator div
        divmod fdiv finite? floor i imag imaginary infinite? integer? magnitude modulo nan? negative? next_float
        nonzero? numerator phase polar positive? prev_float quo rationalize real real? rect rectangular remainder
        round singleton_method_added step to_c to_f to_i to_int to_r truncate zero?
      ],
      [],
      [],
    ],
    "FloatDomainError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "FrozenError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message receiver set_backtrace
      ],
      [],
      [],
    ],
    "Hash" => [
      %w[
        < <= > >= [] []= all? any? assoc chain chunk chunk_while clear collect collect_concat compact compact!
        compare_by_identity compare_by_identity? count cycle deconstruct_keys default default= default_proc
        default_proc= delete delete_if detect dig drop drop_while each each_cons each_entry each_key each_pair
        each_slice each_value each_with_index each_with_object empty? entries except fetch fetch_values filter filter!
        filter_map find find_all find_index first flat_map flatten grep grep_v group_by has_key? has_value? include?
        inject invert keep_if key key? keys lazy length map max max_by member? merge merge! min min_by minmax
        minmax_by none? one? partition rassoc reduce rehash reject reject! replace reverse_each select select! shift
        size slice slice_after slice_before slice_when sort sort_by store sum take take_while tally to_a to_h to_hash
        to_proc to_set transform_keys transform_keys! transform_values transform_values! uniq update value? values
        values_at zip
      ],
      [],
      [],
    ],
    "IO" => [
      %w[
        << advise all? any? autoclose= autoclose? binmode binmode? chain chunk chunk_while close close_on_exec=
        close_on_exec? close_read close_write closed? collect collect_concat compact count cycle detect drop
        drop_while each each_byte each_char each_codepoint each_cons each_entry each_line each_slice each_with_index
        each_with_object entries eof eof? external_encoding fcntl fdatasync fileno filter filter_map find find_all
        find_index first flat_map flush fsync getbyte getc gets grep grep_v group_by include? inject internal_encoding
        ioctl isatty lazy lineno lineno= map max max_by member? min min_by minmax minmax_by none? one? partition path
        pid pos pos= pread print printf putc puts pwrite read read_nonblock readbyte readchar readline readlines
        readpartial reduce reject reopen reverse_each rewind seek select set_encoding set_encoding_by_bom slice_after
        slice_before slice_when sort sort_by stat sum sync sync= sysread sysseek syswrite take take_while tally tell
        timeout timeout= to_a to_h to_i to_io to_path to_set tty? ungetbyte ungetc uniq wait wait_priority
        wait_readable wait_writable write write_nonblock zip
      ],
      [],
      [],
    ],
    "IOError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "IndexError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "Integer" => [
      %w[
        % & * ** + +@ - -@ / < << <= > >= >> [] ^ abs abs2 allbits? angle anybits? arg between? bit_length ceil
        ceildiv chr clamp coerce conj conjugate denominator digits div divmod downto even? fdiv finite? floor gcd
        gcdlcm i imag imaginary infinite? integer? lcm magnitude modulo negative? next nobits? nonzero? numerator odd?
        ord phase polar positive? pow pred quo rationalize real real? rect rectangular remainder round
        singleton_method_added size step succ times to_c to_f to_i to_int to_r truncate upto zero? | ~
      ],
      [],
      [],
    ],
    "Interrupt" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace signm signo
      ],
      [],
      [],
    ],
    "KeyError" => [
      %w[
        backtrace backtrace_locations cause corrections detailed_message exception full_message key message
        original_message receiver set_backtrace spell_checker
      ],
      [],
      [],
    ],
    "LoadError" => [
      %w[
        backtrace backtrace_locations cause corrections detailed_message exception full_message message
        original_message path set_backtrace spell_checker
      ],
      [],
      [],
    ],
    "LocalJumpError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception exit_value full_message message reason
        set_backtrace
      ],
      [],
      [],
    ],
    "MatchData" => [
      %w[
        [] begin bytebegin byteend byteoffset captures deconstruct deconstruct_keys end length match match_length
        named_captures names offset post_match pre_match regexp size string to_a values_at
      ],
      [],
      [],
    ],
    "Method" => [
      %w[
        << >> [] arity box call curry name original_name owner parameters receiver source_location super_method
        to_proc unbind
      ],
      [],
      [],
    ],
    "Monitor" => [
      %w[
        enter exit mon_check_owner mon_enter mon_exit mon_locked? mon_owned? mon_synchronize mon_try_enter new_cond
        synchronize try_enter try_mon_enter wait_for_cond
      ],
      [],
      [],
    ],
    "Mutex" => [
      %w[
        lock locked? owned? sleep synchronize try_lock unlock
      ],
      [],
      [],
    ],
    "NameError" => [
      %w[
        backtrace backtrace_locations cause corrections detailed_message exception full_message local_variables
        message name original_message receiver set_backtrace spell_checker
      ],
      %w[
        generate_snippet
      ],
      [],
    ],
    "NilClass" => [
      %w[
        & =~ ^ rationalize to_a to_c to_f to_h to_i to_r |
      ],
      [],
      [],
    ],
    "NoMatchingPatternError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "NoMatchingPatternKeyError" => [
      %w[
        backtrace backtrace_locations cause corrections detailed_message exception full_message key matchee message
        original_message set_backtrace spell_checker
      ],
      [],
      [],
    ],
    "NoMemoryError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "NoMethodError" => [
      %w[
        args backtrace backtrace_locations cause corrections detailed_message exception full_message local_variables
        message name original_message private_call? receiver set_backtrace spell_checker
      ],
      %w[
        generate_snippet
      ],
      [],
    ],
    "NotImplementedError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "Numeric" => [
      %w[
        % +@ -@ < <= > >= abs abs2 angle arg between? ceil clamp coerce conj conjugate denominator div divmod fdiv
        finite? floor i imag imaginary infinite? integer? magnitude modulo negative? nonzero? numerator phase polar
        positive? quo real real? rect rectangular remainder round singleton_method_added step to_c to_int truncate
        zero?
      ],
      [],
      [],
    ],
    "Pathname" => [
      %w[
        + / absolute? ascend atime basename binread binwrite birthtime blockdev? chardev? children chmod chown
        cleanpath ctime delete descend directory? dirname each_child each_entry each_filename each_line empty? entries
        executable? executable_real? exist? expand_path extname file? fnmatch fnmatch? ftype glob grpowned? join
        lchmod lchown lstat lutime make_link make_symlink mkdir mkpath mountpoint? mtime open opendir owned? parent
        pipe? read readable? readable_real? readlines readlink realdirpath realpath relative? relative_path_from
        rename rmdir root? setgid? setuid? size size? socket? split stat sticky? sub sub_ext symlink? sysopen to_path
        truncate unlink utime world_readable? world_writable? writable? writable_real? write zero?
      ],
      %w[
        add_trailing_separator chop_basename cleanpath_aggressive cleanpath_conservative del_trailing_separator
        has_trailing_separator? path plus prepend_prefix same_paths? split_names
      ],
      [],
    ],
    "Proc" => [
      %w[
        << >> [] arity binding call curry lambda? parameters ruby2_keywords source_location to_proc yield
      ],
      [],
      [],
    ],
    "Queue" => [
      %w[
        << clear close closed? deq empty? enq length marshal_dump num_waiting pop push shift size
      ],
      [],
      %w[
        initialize_copy
      ],
    ],
    "Ractor" => [
      %w[
        << [] []= close default_port join monitor name unmonitor value
      ],
      %w[
        receive recv
      ],
      [],
    ],
    "Random" => [
      %w[
        bytes rand random_number seed
      ],
      %w[
        left marshal_dump marshal_load state
      ],
      [],
    ],
    "Range" => [
      %w[
        % all? any? begin bsearch chain chunk chunk_while collect collect_concat compact count cover? cycle detect
        drop drop_while each each_cons each_entry each_slice each_with_index each_with_object end entries exclude_end?
        filter filter_map find find_all find_index first flat_map grep grep_v group_by include? inject last lazy map
        max max_by member? min min_by minmax minmax_by none? one? overlap? partition reduce reject reverse_each select
        size slice_after slice_before slice_when sort sort_by step sum take take_while tally to_a to_h to_set uniq zip
      ],
      [],
      [],
    ],
    "RangeError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "Rational" => [
      %w[
        % * ** + +@ - -@ / < <= > >= abs abs2 angle arg between? ceil clamp coerce conj conjugate denominator div
        divmod fdiv finite? floor i imag imaginary infinite? integer? magnitude modulo negative? nonzero? numerator
        phase polar positive? quo rationalize real real? rect rectangular remainder round singleton_method_added step
        to_c to_f to_i to_int to_r truncate zero?
      ],
      %w[
        marshal_dump
      ],
      [],
    ],
    "Regexp" => [
      %w[
        =~ casefold? encoding fixed_encoding? match match? named_captures names options source timeout ~
      ],
      [],
      [],
    ],
    "RegexpError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "RubyVM" => [[], [], []],
    "RuntimeError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "ScriptError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "SecurityError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "Set" => [
      %w[
        & + - < << <= > >= ^ add add? all? any? chain chunk chunk_while classify clear collect collect! collect_concat
        compact compare_by_identity compare_by_identity? count cycle delete delete? delete_if detect difference
        disjoint? divide drop drop_while each each_cons each_entry each_slice each_with_index each_with_object empty?
        entries filter filter! filter_map find find_all find_index first flat_map flatten flatten! grep grep_v
        group_by include? inject intersect? intersection join keep_if lazy length map map! max max_by member? merge
        min min_by minmax minmax_by none? one? partition proper_subset? proper_superset? reduce reject reject! replace
        reset reverse_each select select! size slice_after slice_before slice_when sort sort_by subset? subtract sum
        superset? take take_while tally to_a to_h to_set union uniq zip |
      ],
      [],
      [],
    ],
    "SignalException" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace signm signo
      ],
      [],
      [],
    ],
    "SizedQueue" => [
      %w[
        << clear close closed? deq empty? enq length marshal_dump max max= num_waiting pop push shift size
      ],
      [],
      %w[
        initialize_copy
      ],
    ],
    "StandardError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "StopIteration" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message result set_backtrace
      ],
      [],
      [],
    ],
    "String" => [
      %w[
        % * + +@ -@ < << <= =~ > >= [] []= append_as_bytes ascii_only? b between? byteindex byterindex bytes bytesize
        byteslice bytesplice capitalize capitalize! casecmp casecmp? center chars chomp chomp! chop chop! chr clamp
        clear codepoints concat count crypt dedup delete delete! delete_prefix delete_prefix! delete_suffix
        delete_suffix! downcase downcase! dump each_byte each_char each_codepoint each_grapheme_cluster each_line
        empty? encode encode! encoding end_with? force_encoding getbyte grapheme_clusters gsub gsub! hex include?
        index insert intern length lines ljust lstrip lstrip! match match? next next! oct ord partition prepend
        replace reverse reverse! rindex rjust rpartition rstrip rstrip! scan scrub scrub! setbyte size slice slice!
        split squeeze squeeze! start_with? strip strip! sub sub! succ succ! sum swapcase swapcase! to_c to_f to_i to_r
        to_str to_sym tr tr! tr_s tr_s! undump unicode_normalize unicode_normalize! unicode_normalized? unpack unpack1
        upcase upcase! upto valid_encoding?
      ],
      [],
      [],
    ],
    "Struct" => [
      %w[
        [] []= all? any? chain chunk chunk_while collect collect_concat compact count cycle deconstruct
        deconstruct_keys detect dig drop drop_while each each_cons each_entry each_pair each_slice each_with_index
        each_with_object entries filter filter_map find find_all find_index first flat_map grep grep_v group_by
        include? inject lazy length map max max_by member? members min min_by minmax minmax_by none? one? partition
        reduce reject reverse_each select size slice_after slice_before slice_when sort sort_by sum take take_while
        tally to_a to_h to_set uniq values values_at zip
      ],
      [],
      [],
    ],
    "Symbol" => [
      %w[
        < <= =~ > >= [] between? capitalize casecmp casecmp? clamp downcase empty? encoding end_with? id2name intern
        length match match? name next size slice start_with? succ swapcase to_proc to_sym upcase
      ],
      [],
      [],
    ],
    "SyntaxError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message path set_backtrace
      ],
      [],
      [],
    ],
    "SystemCallError" => [
      %w[
        backtrace backtrace_locations cause detailed_message errno exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "SystemExit" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace status
        success?
      ],
      [],
      [],
    ],
    "SystemStackError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "Thread" => [
      %w[
        [] []= abort_on_exception abort_on_exception= add_trace_func alive? backtrace backtrace_locations exit fetch
        group join key? keys kill name name= native_thread_id pending_interrupt? priority priority= raise
        report_on_exception report_on_exception= run set_trace_func status stop? terminate thread_variable?
        thread_variable_get thread_variable_set thread_variables value wakeup
      ],
      [],
      [],
    ],
    "ThreadError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "ThreadGroup" => [
      %w[
        add enclose enclosed? list
      ],
      [],
      [],
    ],
    "Time" => [
      %w[
        + - < <= > >= asctime between? ceil clamp ctime day deconstruct_keys dst? floor friday? getgm getlocal getutc
        gmt? gmt_offset gmtime gmtoff hour isdst iso8601 localtime mday min mon monday? month nsec round saturday? sec
        strftime subsec sunday? thursday? to_a to_f to_i to_r tuesday? tv_nsec tv_sec tv_usec usec utc utc? utc_offset
        wday wednesday? xmlschema yday year zone
      ],
      %w[
        _dump
      ],
      [],
    ],
    "TracePoint" => [
      %w[
        binding callee_id defined_class disable enable enabled? eval_script event instruction_sequence lineno
        method_id parameters path raised_exception return_value self
      ],
      [],
      [],
    ],
    "TrueClass" => [
      %w[
        & ^ |
      ],
      [],
      [],
    ],
    "TypeError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      %w[
        generate_snippet
      ],
      [],
    ],
    "UnboundMethod" => [
      %w[
        arity bind bind_call name original_name owner parameters source_location super_method
      ],
      [],
      [],
    ],
    "UncaughtThrowError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace tag value
      ],
      %w[
        generate_snippet
      ],
      [],
    ],
    "ZeroDivisionError" => [
      %w[
        backtrace backtrace_locations cause detailed_message exception full_message message set_backtrace
      ],
      [],
      [],
    ],
    "Enumerator::Lazy" => [
      %w[
        + all? any? chain chunk chunk_while collect collect_concat compact count cycle detect drop drop_while each
        each_cons each_entry each_slice each_with_index each_with_object eager entries feed filter filter_map find
        find_all find_index first flat_map force grep grep_v group_by include? inject lazy map max max_by member? min
        min_by minmax minmax_by next next_values none? one? partition peek peek_values reduce reject reverse_each
        rewind select size slice_after slice_before slice_when sort sort_by sum take take_while tally to_a to_h to_set
        uniq with_index with_object zip
      ],
      %w[
        _enumerable_collect _enumerable_collect_concat _enumerable_drop _enumerable_drop_while _enumerable_filter
        _enumerable_filter_map _enumerable_find_all _enumerable_flat_map _enumerable_grep _enumerable_grep_v
        _enumerable_map _enumerable_reject _enumerable_select _enumerable_take _enumerable_take_while _enumerable_uniq
        _enumerable_with_index _enumerable_zip
      ],
      [],
    ],
  }.freeze
  # モジュールから、include したクラスの値に足される public のメソッドと、そうでないメソッド
  MIXED = {
    "Comparable" => [
      %w[
        < <= == > >= between? clamp
      ],
      [],
      [],
    ],
    "DidYouMean" => [[], [], []],
    "Enumerable" => [
      %w[
        all? any? chain chunk chunk_while collect collect_concat compact count cycle detect drop drop_while each_cons
        each_entry each_slice each_with_index each_with_object entries filter filter_map find find_all find_index
        first flat_map grep grep_v group_by include? inject lazy map max max_by member? min min_by minmax minmax_by
        none? one? partition reduce reject reverse_each select slice_after slice_before slice_when sort sort_by sum
        take take_while tally to_a to_h to_set uniq zip
      ],
      [],
      [],
    ],
    "Errno" => [[], [], []],
    "ErrorHighlight" => [[], [], []],
    "FileTest" => [
      [],
      %w[
        blockdev? chardev? directory? empty? executable? executable_real? exist? file? grpowned? identical? owned?
        pipe? readable? readable_real? setgid? setuid? size size? socket? sticky? symlink? world_readable?
        world_writable? writable? writable_real? zero?
      ],
      [],
    ],
    "GC" => [
      %w[
        garbage_collect
      ],
      [],
      [],
    ],
    "Gem" => [[], [], []],
    "Marshal" => [
      [],
      %w[
        dump
      ],
      [],
    ],
    "Math" => [
      [],
      %w[
        acos acosh asin asinh atan atan2 atanh cbrt cos cosh erf erfc exp expm1 frexp gamma hypot ldexp lgamma log
        log10 log1p log2 sin sinh sqrt tan tanh
      ],
      [],
    ],
    "MonitorMixin" => [
      %w[
        mon_enter mon_exit mon_locked? mon_owned? mon_synchronize mon_try_enter new_cond synchronize try_mon_enter
      ],
      %w[
        initialize mon_check_owner mon_initialize
      ],
      [],
    ],
    "ObjectSpace" => [
      [],
      %w[
        _id2ref count_objects define_finalizer each_object garbage_collect undefine_finalizer
      ],
      [],
    ],
    "Process" => [
      [],
      %w[
        argv0 clock_getres clock_gettime daemon detach egid egid= euid euid= getpgid getpgrp getpriority getrlimit
        getsid gid gid= groups groups= initgroups kill maxgroups maxgroups= pid ppid setpgid setpgrp setpriority
        setproctitle setrlimit setsid times uid uid= wait wait2 waitall waitpid waitpid2 warmup
      ],
      [],
    ],
    "RbConfig" => [[], [], []],
    "Ruby" => [[], [], []],
    "Signal" => [
      [],
      %w[
        list signame trap
      ],
      [],
    ],
    "SyntaxSuggest" => [[], [], []],
    "UnicodeNormalize" => [[], [], []],
    "Warning" => [
      %w[
        warn
      ],
      [],
      [],
    ],
  }.freeze
  # クラス・モジュールから、それ自身が Class・Module の値に加えて持つ public のメソッド、そうでないメソッド、持たないメソッド
  SELVES = {
    "ArgumentError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "Array" => [
      %w[
        [] try_convert
      ],
      [],
      [],
    ],
    "Binding" => [
      [],
      [],
      %w[
        new
      ],
    ],
    "Class" => [
      %w[
        nesting used_modules used_refinements
      ],
      [],
      [],
    ],
    "ClosedQueueError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "Comparable" => [[], [], []],
    "Complex" => [
      %w[
        polar rect rectangular
      ],
      %w[
        convert
      ],
      %w[
        allocate new
      ],
    ],
    "ConditionVariable" => [[], [], []],
    "Data" => [
      %w[
        define
      ],
      [],
      %w[
        new
      ],
    ],
    "DidYouMean" => [
      %w[
        correct_error formatter formatter= spell_checkers
      ],
      [],
      [],
    ],
    "Dir" => [
      %w[
        [] chdir children chroot delete each_child empty? entries exist? fchdir for_fd foreach getwd glob home mkdir
        open pwd rmdir unlink
      ],
      [],
      [],
    ],
    "EOFError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "Encoding" => [
      %w[
        _load aliases compatible? default_external default_external= default_internal default_internal= find list
        locale_charmap name_list
      ],
      [],
      %w[
        new
      ],
    ],
    "EncodingError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "Enumerable" => [[], [], []],
    "Enumerator" => [
      %w[
        produce product
      ],
      [],
      [],
    ],
    "Errno" => [[], [], []],
    "ErrorHighlight" => [
      %w[
        formatter formatter= spot
      ],
      %w[
        prism_find
      ],
      [],
    ],
    "Exception" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "FalseClass" => [
      [],
      [],
      %w[
        new
      ],
    ],
    "Fiber" => [
      %w[
        [] []= blocking blocking? current current_scheduler schedule scheduler set_scheduler yield
      ],
      [],
      [],
    ],
    "FiberError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "File" => [
      %w[
        absolute_path absolute_path? atime basename binread binwrite birthtime blockdev? chardev? chmod chown
        copy_stream ctime delete directory? dirname empty? executable? executable_real? exist? expand_path extname
        file? fnmatch fnmatch? for_fd foreach ftype grpowned? identical? join lchmod lchown link lstat lutime mkfifo
        mtime open owned? path pipe pipe? popen read readable? readable_real? readlines readlink realdirpath realpath
        rename select setgid? setuid? size size? socket? split stat sticky? symlink symlink? sysopen truncate
        try_convert umask unlink utime world_readable? world_writable? writable? writable_real? write zero?
      ],
      [],
      [],
    ],
    "FileTest" => [
      %w[
        blockdev? chardev? directory? empty? executable? executable_real? exist? file? grpowned? identical? owned?
        pipe? readable? readable_real? setgid? setuid? size size? socket? sticky? symlink? world_readable?
        world_writable? writable? writable_real? zero?
      ],
      [],
      [],
    ],
    "Float" => [
      [],
      [],
      %w[
        new
      ],
    ],
    "FloatDomainError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "FrozenError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "GC" => [
      %w[
        auto_compact auto_compact= compact config count disable enable latest_compact_info latest_gc_info
        measure_total_time measure_total_time= start stat stat_heap stress stress= total_time
        verify_compaction_references verify_internal_consistency
      ],
      [],
      [],
    ],
    "Gem" => [
      %w[
        activate_and_load_bin_path activate_bin_path activated_gem_paths add_to_load_path bin_path binary_mode bindir
        cache_home clear_default_specs clear_paths config_file config_home configuration configuration= data_home
        default_bindir default_cert_path default_dir default_exec_format default_ext_dir_for default_key_path
        default_path default_rubygems_dirs default_sources default_spec_cache_dir default_specifications_dir
        default_user_install deflate dir disable_system_update_message disable_system_update_message=
        discover_gems_on_require discover_gems_on_require= done_installing done_installing_hooks
        dynamic_library_suffixes ensure_default_gem_subdirectories ensure_gem_subdirectories ensure_subdirectories
        env_requirement extension_api_version find_config_file find_default_spec find_files find_files_from_load_path
        find_latest_files find_unresolved_default_spec finish_resolve freebsd_platform? gemdeps host host= install
        install_extension_in_lib java_platform? latest_rubygems_version latest_spec_for latest_version_for
        load_bundler_extensions load_env_plugins load_path_insert_index load_plugin_files load_plugins
        load_safe_marshal load_yaml loaded_specs location_of_caller marshal_version needs open_file
        open_file_with_flock open_file_with_lock operating_system_defaults path path_separator paths paths=
        platform_defaults platforms platforms= plugin_suffix_pattern plugin_suffix_regexp plugindir post_build
        post_build_hooks post_install post_install_hooks post_reset post_reset_hooks post_uninstall
        post_uninstall_hooks pre_install pre_install_hooks pre_reset pre_reset_hooks pre_uninstall pre_uninstall_hooks
        prefix read_binary refresh register_default_spec ruby ruby_api_version ruby_engine ruby_version
        rubygems_version set_target_rbconfig solaris_platform? source_date_epoch source_date_epoch_string sources
        sources= spec_cache_dir state_file state_home suffix_pattern suffix_regexp suffixes target_rbconfig time
        try_activate ui use_gemdeps use_paths user_dir user_home vendor_dir win_platform? write_binary
      ],
      %w[
        already_loaded? default_gem_load_paths find_and_activate_spec_for_exe find_home find_spec_for_exe
      ],
      [],
    ],
    "Hash" => [
      %w[
        [] ruby2_keywords_hash ruby2_keywords_hash? try_convert
      ],
      [],
      [],
    ],
    "IO" => [
      %w[
        binread binwrite copy_stream for_fd foreach open pipe popen read readlines select sysopen try_convert write
      ],
      [],
      [],
    ],
    "IOError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "IndexError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "Integer" => [
      %w[
        sqrt try_convert
      ],
      [],
      %w[
        new
      ],
    ],
    "Interrupt" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "Kernel" => [
      %w[
        Array Complex Float Hash Integer Pathname Rational String __callee__ __dir__ __method__ ` abort at_exit
        binding block_given? caller caller_locations catch eval exec exit exit! fail fork format gets global_variables
        iterator? lambda load local_variables loop open p print printf proc putc puts raise rand readline readlines
        require require_relative select set_trace_func sleep spawn sprintf srand syscall system test throw trace_var
        trap untrace_var warn
      ],
      [],
      [],
    ],
    "KeyError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "LoadError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "LocalJumpError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "Marshal" => [
      %w[
        dump load restore
      ],
      [],
      [],
    ],
    "MatchData" => [
      [],
      [],
      %w[
        allocate new
      ],
    ],
    "Math" => [
      %w[
        acos acosh asin asinh atan atan2 atanh cbrt cos cosh erf erfc exp expm1 frexp gamma hypot ldexp lgamma log
        log10 log1p log2 sin sinh sqrt tan tanh
      ],
      [],
      [],
    ],
    "Method" => [
      [],
      [],
      %w[
        new
      ],
    ],
    "Module" => [
      %w[
        nesting used_modules used_refinements
      ],
      [],
      %w[
        allocate
      ],
    ],
    "Monitor" => [[], [], []],
    "MonitorMixin" => [
      %w[
        extend_object
      ],
      [],
      [],
    ],
    "Mutex" => [[], [], []],
    "NameError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "NilClass" => [
      [],
      [],
      %w[
        new
      ],
    ],
    "NoMatchingPatternError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "NoMatchingPatternKeyError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "NoMemoryError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "NoMethodError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "NotImplementedError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "Numeric" => [[], [], []],
    "Object" => [[], [], []],
    "ObjectSpace" => [
      %w[
        _id2ref count_objects define_finalizer each_object garbage_collect undefine_finalizer
      ],
      [],
      [],
    ],
    "Pathname" => [
      %w[
        getwd glob pwd
      ],
      [],
      [],
    ],
    "Proc" => [[], [], []],
    "Process" => [
      %w[
        _fork abort argv0 clock_getres clock_gettime daemon detach egid egid= euid euid= exec exit exit! fork getpgid
        getpgrp getpriority getrlimit getsid gid gid= groups groups= initgroups kill last_status maxgroups maxgroups=
        pid ppid setpgid setpgrp setpriority setproctitle setrlimit setsid spawn times uid uid= wait wait2 waitall
        waitpid waitpid2 warmup
      ],
      [],
      [],
    ],
    "Queue" => [[], [], []],
    "Ractor" => [
      %w[
        [] []= _require count current main main? make_shareable receive recv select shareable? shareable_lambda
        shareable_proc store_if_absent
      ],
      %w[
        _activated
      ],
      [],
    ],
    "Random" => [
      %w[
        bytes new_seed rand random_number seed srand urandom
      ],
      %w[
        left state
      ],
      [],
    ],
    "Range" => [[], [], []],
    "RangeError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "Rational" => [
      [],
      %w[
        convert
      ],
      %w[
        allocate new
      ],
    ],
    "RbConfig" => [
      %w[
        expand fire_update! ruby
      ],
      [],
      [],
    ],
    "Refinement" => [
      %w[
        nesting used_modules used_refinements
      ],
      [],
      %w[
        allocate
      ],
    ],
    "Regexp" => [
      %w[
        compile escape last_match linear_time? quote timeout timeout= try_convert union
      ],
      [],
      [],
    ],
    "RegexpError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "Ruby" => [[], [], []],
    "RubyVM" => [
      %w[
        keep_script_lines keep_script_lines= stat
      ],
      [],
      %w[
        new
      ],
    ],
    "RuntimeError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "ScriptError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "SecurityError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "Set" => [
      %w[
        []
      ],
      [],
      [],
    ],
    "Signal" => [
      %w[
        list signame trap
      ],
      [],
      [],
    ],
    "SignalException" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "SizedQueue" => [[], [], []],
    "StandardError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "StopIteration" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "String" => [
      %w[
        try_convert
      ],
      [],
      [],
    ],
    "Struct" => [[], [], []],
    "Symbol" => [
      %w[
        all_symbols
      ],
      [],
      %w[
        new
      ],
    ],
    "SyntaxError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "SyntaxSuggest" => [
      %w[
        module_for_detailed_message
      ],
      [],
      [],
    ],
    "SystemCallError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "SystemExit" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "SystemStackError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "Thread" => [
      %w[
        abort_on_exception abort_on_exception= current each_caller_location exit fork handle_interrupt ignore_deadlock
        ignore_deadlock= kill list main pass pending_interrupt? report_on_exception report_on_exception= start stop
      ],
      [],
      [],
    ],
    "ThreadError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "ThreadGroup" => [[], [], []],
    "Time" => [
      %w[
        at gm local mktime now utc
      ],
      %w[
        _load
      ],
      [],
    ],
    "TracePoint" => [
      %w[
        allow_reentry stat trace
      ],
      [],
      [],
    ],
    "TrueClass" => [
      [],
      [],
      %w[
        new
      ],
    ],
    "TypeError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "UnboundMethod" => [
      [],
      [],
      %w[
        new
      ],
    ],
    "UncaughtThrowError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
    "UnicodeNormalize" => [[], [], []],
    "Warning" => [
      %w[
        [] []= categories warn
      ],
      [],
      [],
    ],
    "ZeroDivisionError" => [
      %w[
        exception to_tty?
      ],
      [],
      [],
    ],
  }.freeze
  # 上のどのクラスにもなく、クラスの中のクラス（`Process::Status` など）か、ARGF・ENV が持つ public のメソッド
  INNER = %w[
    and! argv asciicompat_encoding base_label blksize blocks change_privilege convert convpath copy coredump? cstime
    cstime= cutime cutime= destination_encoding destination_encoding_name dev dev_major dev_minor eager eid eid=
    error_bytes error_char exited? exitstatus external? file filename finish for force free from_name get_string
    get_value get_values getegid geteuid getgid getkey getuid grant_privilege hexdump incomplete_input? ino
    inplace_mode inplace_mode= insert_output internal? issetugid keyword_init? label last_error limit load_path locked
    mapped? mode nlink not! null? or! primitive_convert primitive_errinfo private? putback ractor raw_data rdev
    rdev_major rdev_minor re_exchange re_exchangeable? readagain_bytes readonly? replacement replacement= report
    resize rid search_convpath set_string set_value set_values setegid seteuid setgid setregid setresgid setresuid
    setreuid setrgid setruid setuid shared? sid_available? signaled? size_of skip source_encoding source_encoding_name
    stime stime= stopped? stopsig switch termsig to_write_io utime= valid? wait_until wait_while xor!
  ].freeze
end
