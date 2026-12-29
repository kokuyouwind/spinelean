/-! # CRuby の組み込みのクラスが持つメソッドの名前

`harness/tables_check.rb --update` の生成物（固定した CRuby を何も読み込まずに起動して調べる。`make check` の tables-check が照合する）。
手で編集しない。意味論が、組み込みの値に「CRuby にもないメソッド」を呼んだときの NoMethodError と、`respond_to?` に使う
（docs/decisions/2026-12-24-out-of-model.md）。`%` を含む名前（`Integer#%` など）は入れない（意味論の内部の名前と区別できない）。 -/

namespace SpinelSem

/-- Object（Kernel を含む）の public のメソッド。 -/
def coreObjectPublic : List String :=
  ["!", "!=", "!~", "<=>", "==", "===", "__id__", "__send__", "class", "clone", "define_singleton_method",
       "display", "dup", "enum_for", "eql?", "equal?", "extend", "freeze", "frozen?", "hash", "inspect",
       "instance_eval", "instance_exec", "instance_of?", "instance_variable_defined?", "instance_variable_get",
       "instance_variable_set", "instance_variables", "is_a?", "itself", "kind_of?", "method", "methods", "nil?",
       "object_id", "private_methods", "protected_methods", "public_method", "public_methods", "public_send",
       "remove_instance_variable", "respond_to?", "send", "singleton_class", "singleton_method",
       "singleton_methods", "tap", "then", "to_enum", "to_s", "yield_self"]

/-- Object（Kernel を含む）と main の private のメソッド。 -/
def coreObjectPrivate : List String :=
  ["Array", "Complex", "Float", "Hash", "Integer", "Pathname", "Rational", "String", "__callee__", "__dir__",
       "__method__", "`", "abort", "at_exit", "autoload", "autoload?", "binding", "block_given?", "caller",
       "caller_locations", "catch", "define_method", "eval", "exec", "exit", "exit!", "fail", "fork", "format",
       "gem", "gem_original_require", "gets", "global_variables", "include", "initialize", "initialize_clone",
       "initialize_copy", "initialize_dup", "instance_variables_to_inspect", "iterator?", "lambda", "load",
       "local_variables", "loop", "method_missing", "open", "p", "pp", "print", "printf", "private", "proc",
       "public", "putc", "puts", "raise", "rand", "readline", "readlines", "require", "require_relative",
       "respond_to_missing?", "ruby2_keywords", "select", "set_trace_func", "singleton_method_added",
       "singleton_method_removed", "singleton_method_undefined", "sleep", "spawn", "sprintf", "srand", "syscall",
       "system", "test", "throw", "trace_var", "trap", "untrace_var", "using", "warn"]

/-- 値のクラスが Object より手前で持つ public のメソッド。表にないクラスは none。 -/
def coreClassPublic : String → Option (List String)
  | "NilClass" => some
    ["&", "=~", "^", "rationalize", "to_a", "to_c", "to_f", "to_h", "to_i", "to_r", "|"]
  | "TrueClass" => some
    ["&", "^", "|"]
  | "FalseClass" => some
    ["&", "^", "|"]
  | "Integer" => some
    ["&", "*", "**", "+", "+@", "-", "-@", "/", "<", "<<", "<=", ">", ">=", ">>", "[]", "^", "abs", "abs2",
     "allbits?", "angle", "anybits?", "arg", "between?", "bit_length", "ceil", "ceildiv", "chr", "clamp",
     "coerce", "conj", "conjugate", "denominator", "digits", "div", "divmod", "downto", "even?", "fdiv",
     "finite?", "floor", "gcd", "gcdlcm", "i", "imag", "imaginary", "infinite?", "integer?", "lcm", "magnitude",
     "modulo", "negative?", "next", "nobits?", "nonzero?", "numerator", "odd?", "ord", "phase", "polar",
     "positive?", "pow", "pred", "quo", "rationalize", "real", "real?", "rect", "rectangular", "remainder",
     "round", "singleton_method_added", "size", "step", "succ", "times", "to_c", "to_f", "to_i", "to_int", "to_r",
     "truncate", "upto", "zero?", "|", "~"]
  | "Float" => some
    ["*", "**", "+", "+@", "-", "-@", "/", "<", "<=", ">", ">=", "abs", "abs2", "angle", "arg", "between?",
     "ceil", "clamp", "coerce", "conj", "conjugate", "denominator", "div", "divmod", "fdiv", "finite?", "floor",
     "i", "imag", "imaginary", "infinite?", "integer?", "magnitude", "modulo", "nan?", "negative?", "next_float",
     "nonzero?", "numerator", "phase", "polar", "positive?", "prev_float", "quo", "rationalize", "real", "real?",
     "rect", "rectangular", "remainder", "round", "singleton_method_added", "step", "to_c", "to_f", "to_i",
     "to_int", "to_r", "truncate", "zero?"]
  | "String" => some
    ["*", "+", "+@", "-@", "<", "<<", "<=", "=~", ">", ">=", "[]", "[]=", "append_as_bytes", "ascii_only?", "b",
     "between?", "byteindex", "byterindex", "bytes", "bytesize", "byteslice", "bytesplice", "capitalize",
     "capitalize!", "casecmp", "casecmp?", "center", "chars", "chomp", "chomp!", "chop", "chop!", "chr", "clamp",
     "clear", "codepoints", "concat", "count", "crypt", "dedup", "delete", "delete!", "delete_prefix",
     "delete_prefix!", "delete_suffix", "delete_suffix!", "downcase", "downcase!", "dump", "each_byte",
     "each_char", "each_codepoint", "each_grapheme_cluster", "each_line", "empty?", "encode", "encode!",
     "encoding", "end_with?", "force_encoding", "getbyte", "grapheme_clusters", "gsub", "gsub!", "hex",
     "include?", "index", "insert", "intern", "length", "lines", "ljust", "lstrip", "lstrip!", "match", "match?",
     "next", "next!", "oct", "ord", "partition", "prepend", "replace", "reverse", "reverse!", "rindex", "rjust",
     "rpartition", "rstrip", "rstrip!", "scan", "scrub", "scrub!", "setbyte", "size", "slice", "slice!", "split",
     "squeeze", "squeeze!", "start_with?", "strip", "strip!", "sub", "sub!", "succ", "succ!", "sum", "swapcase",
     "swapcase!", "to_c", "to_f", "to_i", "to_r", "to_str", "to_sym", "tr", "tr!", "tr_s", "tr_s!", "undump",
     "unicode_normalize", "unicode_normalize!", "unicode_normalized?", "unpack", "unpack1", "upcase", "upcase!",
     "upto", "valid_encoding?"]
  | "Symbol" => some
    ["<", "<=", "=~", ">", ">=", "[]", "between?", "capitalize", "casecmp", "casecmp?", "clamp", "downcase",
     "empty?", "encoding", "end_with?", "id2name", "intern", "length", "match", "match?", "name", "next", "size",
     "slice", "start_with?", "succ", "swapcase", "to_proc", "to_sym", "upcase"]
  | "Array" => some
    ["&", "*", "+", "-", "<<", "[]", "[]=", "all?", "any?", "append", "assoc", "at", "bsearch", "bsearch_index",
     "chain", "chunk", "chunk_while", "clear", "collect", "collect!", "collect_concat", "combination", "compact",
     "compact!", "concat", "count", "cycle", "deconstruct", "delete", "delete_at", "delete_if", "detect",
     "difference", "dig", "drop", "drop_while", "each", "each_cons", "each_entry", "each_index", "each_slice",
     "each_with_index", "each_with_object", "empty?", "entries", "fetch", "fetch_values", "fill", "filter",
     "filter!", "filter_map", "find", "find_all", "find_index", "first", "flat_map", "flatten", "flatten!",
     "grep", "grep_v", "group_by", "include?", "index", "inject", "insert", "intersect?", "intersection", "join",
     "keep_if", "last", "lazy", "length", "map", "map!", "max", "max_by", "member?", "min", "min_by", "minmax",
     "minmax_by", "none?", "one?", "pack", "partition", "permutation", "pop", "prepend", "product", "push",
     "rassoc", "reduce", "reject", "reject!", "repeated_combination", "repeated_permutation", "replace",
     "reverse", "reverse!", "reverse_each", "rfind", "rindex", "rotate", "rotate!", "sample", "select", "select!",
     "shift", "shuffle", "shuffle!", "size", "slice", "slice!", "slice_after", "slice_before", "slice_when",
     "sort", "sort!", "sort_by", "sort_by!", "sum", "take", "take_while", "tally", "to_a", "to_ary", "to_h",
     "to_set", "transpose", "union", "uniq", "uniq!", "unshift", "values_at", "zip", "|"]
  | "Hash" => some
    ["<", "<=", ">", ">=", "[]", "[]=", "all?", "any?", "assoc", "chain", "chunk", "chunk_while", "clear",
     "collect", "collect_concat", "compact", "compact!", "compare_by_identity", "compare_by_identity?", "count",
     "cycle", "deconstruct_keys", "default", "default=", "default_proc", "default_proc=", "delete", "delete_if",
     "detect", "dig", "drop", "drop_while", "each", "each_cons", "each_entry", "each_key", "each_pair",
     "each_slice", "each_value", "each_with_index", "each_with_object", "empty?", "entries", "except", "fetch",
     "fetch_values", "filter", "filter!", "filter_map", "find", "find_all", "find_index", "first", "flat_map",
     "flatten", "grep", "grep_v", "group_by", "has_key?", "has_value?", "include?", "inject", "invert", "keep_if",
     "key", "key?", "keys", "lazy", "length", "map", "max", "max_by", "member?", "merge", "merge!", "min",
     "min_by", "minmax", "minmax_by", "none?", "one?", "partition", "rassoc", "reduce", "rehash", "reject",
     "reject!", "replace", "reverse_each", "select", "select!", "shift", "size", "slice", "slice_after",
     "slice_before", "slice_when", "sort", "sort_by", "store", "sum", "take", "take_while", "tally", "to_a",
     "to_h", "to_hash", "to_proc", "to_set", "transform_keys", "transform_keys!", "transform_values",
     "transform_values!", "uniq", "update", "value?", "values", "values_at", "zip"]
  | "Range" => some
    ["all?", "any?", "begin", "bsearch", "chain", "chunk", "chunk_while", "collect", "collect_concat", "compact",
     "count", "cover?", "cycle", "detect", "drop", "drop_while", "each", "each_cons", "each_entry", "each_slice",
     "each_with_index", "each_with_object", "end", "entries", "exclude_end?", "filter", "filter_map", "find",
     "find_all", "find_index", "first", "flat_map", "grep", "grep_v", "group_by", "include?", "inject", "last",
     "lazy", "map", "max", "max_by", "member?", "min", "min_by", "minmax", "minmax_by", "none?", "one?",
     "overlap?", "partition", "reduce", "reject", "reverse_each", "select", "size", "slice_after", "slice_before",
     "slice_when", "sort", "sort_by", "step", "sum", "take", "take_while", "tally", "to_a", "to_h", "to_set",
     "uniq", "zip"]
  | "Rational" => some
    ["*", "**", "+", "+@", "-", "-@", "/", "<", "<=", ">", ">=", "abs", "abs2", "angle", "arg", "between?",
     "ceil", "clamp", "coerce", "conj", "conjugate", "denominator", "div", "divmod", "fdiv", "finite?", "floor",
     "i", "imag", "imaginary", "infinite?", "integer?", "magnitude", "modulo", "negative?", "nonzero?",
     "numerator", "phase", "polar", "positive?", "quo", "rationalize", "real", "real?", "rect", "rectangular",
     "remainder", "round", "singleton_method_added", "step", "to_c", "to_f", "to_i", "to_int", "to_r", "truncate",
     "zero?"]
  | "Complex" => some
    ["*", "**", "+", "+@", "-", "-@", "/", "abs", "abs2", "angle", "arg", "coerce", "conj", "conjugate",
     "denominator", "fdiv", "finite?", "imag", "imaginary", "infinite?", "integer?", "magnitude", "nonzero?",
     "numerator", "phase", "polar", "quo", "rationalize", "real", "real?", "rect", "rectangular",
     "singleton_method_added", "to_c", "to_f", "to_i", "to_int", "to_r", "zero?"]
  | "Set" => some
    ["&", "+", "-", "<", "<<", "<=", ">", ">=", "^", "add", "add?", "all?", "any?", "chain", "chunk",
     "chunk_while", "classify", "clear", "collect", "collect!", "collect_concat", "compact",
     "compare_by_identity", "compare_by_identity?", "count", "cycle", "delete", "delete?", "delete_if", "detect",
     "difference", "disjoint?", "divide", "drop", "drop_while", "each", "each_cons", "each_entry", "each_slice",
     "each_with_index", "each_with_object", "empty?", "entries", "filter", "filter!", "filter_map", "find",
     "find_all", "find_index", "first", "flat_map", "flatten", "flatten!", "grep", "grep_v", "group_by",
     "include?", "inject", "intersect?", "intersection", "join", "keep_if", "lazy", "length", "map", "map!",
     "max", "max_by", "member?", "merge", "min", "min_by", "minmax", "minmax_by", "none?", "one?", "partition",
     "proper_subset?", "proper_superset?", "reduce", "reject", "reject!", "replace", "reset", "reverse_each",
     "select", "select!", "size", "slice_after", "slice_before", "slice_when", "sort", "sort_by", "subset?",
     "subtract", "sum", "superset?", "take", "take_while", "tally", "to_a", "to_h", "to_set", "union", "uniq",
     "zip", "|"]
  | _ => none

/-- 値のクラスのほかの組み込みのクラス・モジュールが、Object より手前で持つ public のメソッド。表にないクラスは none
（例外クラスは、親のクラスにないメソッドを持つものだけ）。 -/
def coreOtherPublic : String → Option (List String)
  | "Class" => some ["<", "<=", ">", ">=", "alias_method", "allocate", "ancestors", "attached_object", "attr", "attr_accessor",
     "attr_reader", "attr_writer", "autoload", "autoload?", "class_eval", "class_exec", "class_variable_defined?",
     "class_variable_get", "class_variable_set", "class_variables", "const_defined?", "const_get",
     "const_missing", "const_set", "const_source_location", "constants", "define_method", "deprecate_constant",
     "include", "include?", "included_modules", "instance_method", "instance_methods", "method_defined?",
     "module_eval", "module_exec", "name", "new", "prepend", "private_class_method", "private_constant",
     "private_instance_methods", "private_method_defined?", "protected_instance_methods",
     "protected_method_defined?", "public_class_method", "public_constant", "public_instance_method",
     "public_instance_methods", "public_method_defined?", "refinements", "remove_class_variable", "remove_method",
     "set_temporary_name", "singleton_class?", "subclasses", "superclass", "undef_method",
     "undefined_instance_methods"]
  | "Comparable" => some ["<", "<=", ">", ">=", "between?", "clamp"]
  | "Data" => some ["deconstruct", "deconstruct_keys", "members", "to_h", "with"]
  | "Encoding" => some ["_dump", "ascii_compatible?", "dummy?", "name", "names"]
  | "Enumerable" => some ["all?", "any?", "chain", "chunk", "chunk_while", "collect", "collect_concat", "compact", "count", "cycle",
     "detect", "drop", "drop_while", "each_cons", "each_entry", "each_slice", "each_with_index",
     "each_with_object", "entries", "filter", "filter_map", "find", "find_all", "find_index", "first", "flat_map",
     "grep", "grep_v", "group_by", "include?", "inject", "lazy", "map", "max", "max_by", "member?", "min",
     "min_by", "minmax", "minmax_by", "none?", "one?", "partition", "reduce", "reject", "reverse_each", "select",
     "slice_after", "slice_before", "slice_when", "sort", "sort_by", "sum", "take", "take_while", "tally", "to_a",
     "to_h", "to_set", "uniq", "zip"]
  | "Enumerator" => some ["+", "all?", "any?", "chain", "chunk", "chunk_while", "collect", "collect_concat", "compact", "count",
     "cycle", "detect", "drop", "drop_while", "each", "each_cons", "each_entry", "each_slice", "each_with_index",
     "each_with_object", "entries", "feed", "filter", "filter_map", "find", "find_all", "find_index", "first",
     "flat_map", "grep", "grep_v", "group_by", "include?", "inject", "lazy", "map", "max", "max_by", "member?",
     "min", "min_by", "minmax", "minmax_by", "next", "next_values", "none?", "one?", "partition", "peek",
     "peek_values", "reduce", "reject", "reverse_each", "rewind", "select", "size", "slice_after", "slice_before",
     "slice_when", "sort", "sort_by", "sum", "take", "take_while", "tally", "to_a", "to_h", "to_set", "uniq",
     "with_index", "with_object", "zip"]
  | "Enumerator::ArithmeticSequence" => some ["+", "all?", "any?", "begin", "chain", "chunk", "chunk_while", "collect", "collect_concat", "compact",
     "count", "cycle", "detect", "drop", "drop_while", "each", "each_cons", "each_entry", "each_slice",
     "each_with_index", "each_with_object", "end", "entries", "exclude_end?", "feed", "filter", "filter_map",
     "find", "find_all", "find_index", "first", "flat_map", "grep", "grep_v", "group_by", "include?", "inject",
     "last", "lazy", "map", "max", "max_by", "member?", "min", "min_by", "minmax", "minmax_by", "next",
     "next_values", "none?", "one?", "partition", "peek", "peek_values", "reduce", "reject", "reverse_each",
     "rewind", "select", "size", "slice_after", "slice_before", "slice_when", "sort", "sort_by", "step", "sum",
     "take", "take_while", "tally", "to_a", "to_h", "to_set", "uniq", "with_index", "with_object", "zip"]
  | "Enumerator::Chain" => some ["+", "all?", "any?", "chain", "chunk", "chunk_while", "collect", "collect_concat", "compact", "count",
     "cycle", "detect", "drop", "drop_while", "each", "each_cons", "each_entry", "each_slice", "each_with_index",
     "each_with_object", "entries", "filter", "filter_map", "find", "find_all", "find_index", "first", "flat_map",
     "grep", "grep_v", "group_by", "include?", "inject", "lazy", "map", "max", "max_by", "member?", "min",
     "min_by", "minmax", "minmax_by", "none?", "one?", "partition", "reduce", "reject", "reverse_each", "rewind",
     "select", "size", "slice_after", "slice_before", "slice_when", "sort", "sort_by", "sum", "take",
     "take_while", "tally", "to_a", "to_h", "to_set", "uniq", "with_index", "with_object", "zip"]
  | "Enumerator::Lazy" => some ["+", "all?", "any?", "chain", "chunk", "chunk_while", "collect", "collect_concat", "compact", "count",
     "cycle", "detect", "drop", "drop_while", "each", "each_cons", "each_entry", "each_slice", "each_with_index",
     "each_with_object", "eager", "entries", "feed", "filter", "filter_map", "find", "find_all", "find_index",
     "first", "flat_map", "force", "grep", "grep_v", "group_by", "include?", "inject", "lazy", "map", "max",
     "max_by", "member?", "min", "min_by", "minmax", "minmax_by", "next", "next_values", "none?", "one?",
     "partition", "peek", "peek_values", "reduce", "reject", "reverse_each", "rewind", "select", "size",
     "slice_after", "slice_before", "slice_when", "sort", "sort_by", "sum", "take", "take_while", "tally", "to_a",
     "to_h", "to_set", "uniq", "with_index", "with_object", "zip"]
  | "Enumerator::Product" => some ["+", "all?", "any?", "chain", "chunk", "chunk_while", "collect", "collect_concat", "compact", "count",
     "cycle", "detect", "drop", "drop_while", "each", "each_cons", "each_entry", "each_slice", "each_with_index",
     "each_with_object", "entries", "filter", "filter_map", "find", "find_all", "find_index", "first", "flat_map",
     "grep", "grep_v", "group_by", "include?", "inject", "lazy", "map", "max", "max_by", "member?", "min",
     "min_by", "minmax", "minmax_by", "none?", "one?", "partition", "reduce", "reject", "reverse_each", "rewind",
     "select", "size", "slice_after", "slice_before", "slice_when", "sort", "sort_by", "sum", "take",
     "take_while", "tally", "to_a", "to_h", "to_set", "uniq", "with_index", "with_object", "zip"]
  | "Enumerator::Yielder" => some ["<<", "to_proc", "yield"]
  | "File" => some ["<<", "advise", "all?", "any?", "atime", "autoclose=", "autoclose?", "binmode", "binmode?", "birthtime",
     "chain", "chmod", "chown", "chunk", "chunk_while", "close", "close_on_exec=", "close_on_exec?", "close_read",
     "close_write", "closed?", "collect", "collect_concat", "compact", "count", "ctime", "cycle", "detect",
     "drop", "drop_while", "each", "each_byte", "each_char", "each_codepoint", "each_cons", "each_entry",
     "each_line", "each_slice", "each_with_index", "each_with_object", "entries", "eof", "eof?",
     "external_encoding", "fcntl", "fdatasync", "fileno", "filter", "filter_map", "find", "find_all",
     "find_index", "first", "flat_map", "flock", "flush", "fsync", "getbyte", "getc", "gets", "grep", "grep_v",
     "group_by", "include?", "inject", "internal_encoding", "ioctl", "isatty", "lazy", "lineno", "lineno=",
     "lstat", "map", "max", "max_by", "member?", "min", "min_by", "minmax", "minmax_by", "mtime", "none?", "one?",
     "partition", "path", "pid", "pos", "pos=", "pread", "print", "printf", "putc", "puts", "pwrite", "read",
     "read_nonblock", "readbyte", "readchar", "readline", "readlines", "readpartial", "reduce", "reject",
     "reopen", "reverse_each", "rewind", "seek", "select", "set_encoding", "set_encoding_by_bom", "size",
     "slice_after", "slice_before", "slice_when", "sort", "sort_by", "stat", "sum", "sync", "sync=", "sysread",
     "sysseek", "syswrite", "take", "take_while", "tally", "tell", "timeout", "timeout=", "to_a", "to_h", "to_i",
     "to_io", "to_path", "to_set", "truncate", "tty?", "ungetbyte", "ungetc", "uniq", "wait", "wait_priority",
     "wait_readable", "wait_writable", "write", "write_nonblock", "zip"]
  | "MatchData" => some ["[]", "begin", "bytebegin", "byteend", "byteoffset", "captures", "deconstruct", "deconstruct_keys", "end",
     "length", "match", "match_length", "named_captures", "names", "offset", "post_match", "pre_match", "regexp",
     "size", "string", "to_a", "values_at"]
  | "Method" => some ["<<", ">>", "[]", "arity", "box", "call", "curry", "name", "original_name", "owner", "parameters",
     "receiver", "source_location", "super_method", "to_proc", "unbind"]
  | "Proc" => some ["<<", ">>", "[]", "arity", "binding", "call", "curry", "lambda?", "parameters", "ruby2_keywords",
     "source_location", "to_proc", "yield"]
  | "Random" => some ["bytes", "rand", "random_number", "seed"]
  | "Regexp" => some ["=~", "casefold?", "encoding", "fixed_encoding?", "match", "match?", "named_captures", "names", "options",
     "source", "timeout", "~"]
  | "StringIO" => some ["<<", "all?", "any?", "binmode", "chain", "chunk", "chunk_while", "close", "close_read", "close_write",
     "closed?", "closed_read?", "closed_write?", "collect", "collect_concat", "compact", "count", "cycle",
     "detect", "drop", "drop_while", "each", "each_byte", "each_char", "each_codepoint", "each_cons",
     "each_entry", "each_line", "each_slice", "each_with_index", "each_with_object", "entries", "eof", "eof?",
     "external_encoding", "fcntl", "fileno", "filter", "filter_map", "find", "find_all", "find_index", "first",
     "flat_map", "flush", "fsync", "getbyte", "getc", "gets", "grep", "grep_v", "group_by", "include?", "inject",
     "internal_encoding", "isatty", "lazy", "length", "lineno", "lineno=", "map", "max", "max_by", "member?",
     "min", "min_by", "minmax", "minmax_by", "none?", "one?", "partition", "pid", "pos", "pos=", "pread", "print",
     "printf", "putc", "puts", "read", "read_nonblock", "readbyte", "readchar", "readline", "readlines",
     "readpartial", "reduce", "reject", "reopen", "reverse_each", "rewind", "seek", "select", "set_encoding",
     "set_encoding_by_bom", "size", "slice_after", "slice_before", "slice_when", "sort", "sort_by", "string",
     "string=", "sum", "sync", "sync=", "sysread", "syswrite", "take", "take_while", "tally", "tell", "to_a",
     "to_h", "to_set", "truncate", "tty?", "ungetbyte", "ungetc", "uniq", "write", "write_nonblock", "zip"]
  | "Struct" => some ["[]", "[]=", "all?", "any?", "chain", "chunk", "chunk_while", "collect", "collect_concat", "compact",
     "count", "cycle", "deconstruct", "deconstruct_keys", "detect", "dig", "drop", "drop_while", "each",
     "each_cons", "each_entry", "each_pair", "each_slice", "each_with_index", "each_with_object", "entries",
     "filter", "filter_map", "find", "find_all", "find_index", "first", "flat_map", "grep", "grep_v", "group_by",
     "include?", "inject", "lazy", "length", "map", "max", "max_by", "member?", "members", "min", "min_by",
     "minmax", "minmax_by", "none?", "one?", "partition", "reduce", "reject", "reverse_each", "select", "size",
     "slice_after", "slice_before", "slice_when", "sort", "sort_by", "sum", "take", "take_while", "tally", "to_a",
     "to_h", "to_set", "uniq", "values", "values_at", "zip"]
  | "Thread" => some ["[]", "[]=", "abort_on_exception", "abort_on_exception=", "add_trace_func", "alive?", "backtrace",
     "backtrace_locations", "exit", "fetch", "group", "join", "key?", "keys", "kill", "name", "name=",
     "native_thread_id", "pending_interrupt?", "priority", "priority=", "raise", "report_on_exception",
     "report_on_exception=", "run", "set_trace_func", "status", "stop?", "terminate", "thread_variable?",
     "thread_variable_get", "thread_variable_set", "thread_variables", "value", "wakeup"]
  | "Thread::Mutex" => some ["lock", "locked?", "owned?", "sleep", "synchronize", "try_lock", "unlock"]
  | "Thread::Queue" => some ["<<", "clear", "close", "closed?", "deq", "empty?", "enq", "length", "marshal_dump", "num_waiting", "pop",
     "push", "shift", "size"]
  | "Time" => some ["+", "-", "<", "<=", ">", ">=", "asctime", "between?", "ceil", "clamp", "ctime", "day", "deconstruct_keys",
     "dst?", "floor", "friday?", "getgm", "getlocal", "getutc", "gmt?", "gmt_offset", "gmtime", "gmtoff", "hour",
     "isdst", "iso8601", "localtime", "mday", "min", "mon", "monday?", "month", "nsec", "round", "saturday?",
     "sec", "strftime", "subsec", "sunday?", "thursday?", "to_a", "to_f", "to_i", "to_r", "tuesday?", "tv_nsec",
     "tv_sec", "tv_usec", "usec", "utc", "utc?", "utc_offset", "wday", "wednesday?", "xmlschema", "yday", "year",
     "zone"]
  | "UnboundMethod" => some ["arity", "bind", "bind_call", "name", "original_name", "owner", "parameters", "source_location",
     "super_method"]
  | "Encoding::InvalidByteSequenceError" => some ["backtrace", "backtrace_locations", "cause", "destination_encoding", "destination_encoding_name",
     "detailed_message", "error_bytes", "exception", "full_message", "incomplete_input?", "message",
     "readagain_bytes", "set_backtrace", "source_encoding", "source_encoding_name"]
  | "Encoding::UndefinedConversionError" => some ["backtrace", "backtrace_locations", "cause", "destination_encoding", "destination_encoding_name",
     "detailed_message", "error_char", "exception", "full_message", "message", "set_backtrace", "source_encoding",
     "source_encoding_name"]
  | "Exception" => some ["backtrace", "backtrace_locations", "cause", "detailed_message", "exception", "full_message", "message",
     "set_backtrace"]
  | "FrozenError" => some ["backtrace", "backtrace_locations", "cause", "detailed_message", "exception", "full_message", "message",
     "receiver", "set_backtrace"]
  | "KeyError" => some ["backtrace", "backtrace_locations", "cause", "corrections", "detailed_message", "exception", "full_message",
     "key", "message", "original_message", "receiver", "set_backtrace", "spell_checker"]
  | "LoadError" => some ["backtrace", "backtrace_locations", "cause", "corrections", "detailed_message", "exception", "full_message",
     "message", "original_message", "path", "set_backtrace", "spell_checker"]
  | "LocalJumpError" => some ["backtrace", "backtrace_locations", "cause", "detailed_message", "exception", "exit_value", "full_message",
     "message", "reason", "set_backtrace"]
  | "NameError" => some ["backtrace", "backtrace_locations", "cause", "corrections", "detailed_message", "exception", "full_message",
     "local_variables", "message", "name", "original_message", "receiver", "set_backtrace", "spell_checker"]
  | "NoMatchingPatternKeyError" => some ["backtrace", "backtrace_locations", "cause", "corrections", "detailed_message", "exception", "full_message",
     "key", "matchee", "message", "original_message", "set_backtrace", "spell_checker"]
  | "NoMethodError" => some ["args", "backtrace", "backtrace_locations", "cause", "corrections", "detailed_message", "exception",
     "full_message", "local_variables", "message", "name", "original_message", "private_call?", "receiver",
     "set_backtrace", "spell_checker"]
  | "Ractor::RemoteError" => some ["backtrace", "backtrace_locations", "cause", "detailed_message", "exception", "full_message", "message",
     "ractor", "set_backtrace"]
  | "SignalException" => some ["backtrace", "backtrace_locations", "cause", "detailed_message", "exception", "full_message", "message",
     "set_backtrace", "signm", "signo"]
  | "StopIteration" => some ["backtrace", "backtrace_locations", "cause", "detailed_message", "exception", "full_message", "message",
     "result", "set_backtrace"]
  | "SyntaxError" => some ["backtrace", "backtrace_locations", "cause", "detailed_message", "exception", "full_message", "message",
     "path", "set_backtrace"]
  | "SystemCallError" => some ["backtrace", "backtrace_locations", "cause", "detailed_message", "errno", "exception", "full_message",
     "message", "set_backtrace"]
  | "SystemExit" => some ["backtrace", "backtrace_locations", "cause", "detailed_message", "exception", "full_message", "message",
     "set_backtrace", "status", "success?"]
  | "UncaughtThrowError" => some ["backtrace", "backtrace_locations", "cause", "detailed_message", "exception", "full_message", "message",
     "set_backtrace", "tag", "value"]
  | _ => none

/-- 組み込みのクラスの値 `K` の public のメソッドのうち、ふつうのクラス（`Class.new`）にないもの。表にないクラスは none。 -/
def coreClassFns : String → Option (List String)
  | "Data" => some ["define"]
  | "Encoding" => some ["_load", "aliases", "compatible?", "default_external", "default_external=", "default_internal",
     "default_internal=", "find", "list", "locale_charmap", "name_list"]
  | "Enumerator" => some ["produce", "product"]
  | "Enumerator::ArithmeticSequence" => some ["produce", "product"]
  | "Enumerator::Chain" => some ["produce", "product"]
  | "Enumerator::Lazy" => some ["produce", "product"]
  | "Enumerator::Product" => some ["produce", "product"]
  | "Enumerator::Yielder" => some []
  | "File" => some ["absolute_path", "absolute_path?", "atime", "basename", "binread", "binwrite", "birthtime", "blockdev?",
     "chardev?", "chmod", "chown", "copy_stream", "ctime", "delete", "directory?", "dirname", "empty?",
     "executable?", "executable_real?", "exist?", "expand_path", "extname", "file?", "fnmatch", "fnmatch?",
     "for_fd", "foreach", "ftype", "grpowned?", "identical?", "join", "lchmod", "lchown", "link", "lstat",
     "lutime", "mkfifo", "mtime", "open", "owned?", "path", "pipe", "pipe?", "popen", "read", "readable?",
     "readable_real?", "readlines", "readlink", "realdirpath", "realpath", "rename", "select", "setgid?",
     "setuid?", "size", "size?", "socket?", "split", "stat", "sticky?", "symlink", "symlink?", "sysopen",
     "truncate", "try_convert", "umask", "unlink", "utime", "world_readable?", "world_writable?", "writable?",
     "writable_real?", "write", "zero?"]
  | "MatchData" => some []
  | "Method" => some []
  | "Proc" => some []
  | "Random" => some ["bytes", "new_seed", "rand", "random_number", "seed", "srand", "urandom"]
  | "Regexp" => some ["compile", "escape", "last_match", "linear_time?", "quote", "timeout", "timeout=", "try_convert", "union"]
  | "StringIO" => some ["open"]
  | "Struct" => some []
  | "Thread" => some ["abort_on_exception", "abort_on_exception=", "current", "each_caller_location", "exit", "fork",
     "handle_interrupt", "ignore_deadlock", "ignore_deadlock=", "kill", "list", "main", "pass",
     "pending_interrupt?", "report_on_exception", "report_on_exception=", "start", "stop"]
  | "Thread::Mutex" => some []
  | "Thread::Queue" => some []
  | "Time" => some ["at", "gm", "local", "mktime", "now", "utc"]
  | "UnboundMethod" => some []
  | "NilClass" => some []
  | "TrueClass" => some []
  | "FalseClass" => some []
  | "Integer" => some ["sqrt", "try_convert"]
  | "Float" => some []
  | "String" => some ["try_convert"]
  | "Symbol" => some ["all_symbols"]
  | "Array" => some ["[]", "try_convert"]
  | "Hash" => some ["[]", "ruby2_keywords_hash", "ruby2_keywords_hash?", "try_convert"]
  | "Range" => some []
  | "Rational" => some []
  | "Complex" => some ["polar", "rect", "rectangular"]
  | "Set" => some ["[]"]
  | "Object" => some []
  | "BasicObject" => some []
  | "Numeric" => some []
  | "Exception" => some ["exception", "to_tty?"]
  | _ => none

/-- ふつうのクラスにあって、組み込みのクラスの値 `K` にない public のメソッド（`Integer.new` など）。 -/
def coreClassNoFns : String → List String
  | "Data" => ["new"]
  | "Encoding" => ["new"]
  | "Enumerator::ArithmeticSequence" => ["new"]
  | "MatchData" => ["allocate", "new"]
  | "Method" => ["new"]
  | "UnboundMethod" => ["new"]
  | "NilClass" => ["new"]
  | "TrueClass" => ["new"]
  | "FalseClass" => ["new"]
  | "Integer" => ["new"]
  | "Float" => ["new"]
  | "Symbol" => ["new"]
  | "Rational" => ["allocate", "new"]
  | "Complex" => ["allocate", "new"]
  | _ => []

/-- Class の private のメソッドのうち、Object にないもの。 -/
def coreClassPrivate : List String :=
  ["const_added", "extended", "included", "inherited", "method_added", "method_removed", "method_undefined",
       "prepended", "private", "protected", "public", "remove_const", "ruby2_keywords", "using"]

end SpinelSem
