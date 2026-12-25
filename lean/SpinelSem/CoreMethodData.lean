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

end SpinelSem
