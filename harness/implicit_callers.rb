# frozen_string_literal: true

# 組み込みのメソッドや構文が中で呼ぶメソッド（harness/implicit_callers_probe.rb --update の生成物。手で編集しない）。
# 名前 => { それを呼ばれる値のクラス => 呼ぶ操作 }。`op@Time` は、Time の値が関わるときだけ呼ぶ。
module SourceRewrite
  IMPLICIT_CALLERS = {
    "!=" => {
      "Array Exception FalseClass Float Hash Integer MatchData NilClass Object Proc Range Regexp String Struct Symbol TrueClass" => "!=",
      "Complex" => "!=@Complex",
      "Enumerator" => "!=@Enumerator",
      "Rational" => "!=@Rational",
      "Set" => "!=@Set",
      "Time" => "!=@Time"
    },
    "%" => {
      "Complex" => "%@Complex modulo@Complex remainder@Complex",
      "Float" => "% modulo remainder",
      "Integer" => "ceil@Time floor@Time remainder round@Time",
      "Rational" => "%@Rational ceil@Time floor@Time modulo@Rational remainder@Rational round@Time",
      "String" => "%"
    },
    "&" => {
      "Complex" => "&@Complex",
      "Float" => "&",
      "Rational" => "&@Rational"
    },
    "*" => {
      "Complex" => "*@Complex Complex@Complex",
      "Float" => "%@Rational **@Complex *@Complex *@Rational /@Complex abs2 div@Complex divmod@Rational fdiv@Complex last@Enumerator modulo@Rational pow@Complex quo@Complex remainder@Rational",
      "Integer" => "%@Rational **@Complex *@Complex /@Complex Complex@Complex Rational@Complex abs2 div@Complex divmod@Rational fdiv@Complex getlocal@Time localtime@Time modulo@Rational new numerator@Complex pow@Complex quo@Complex remainder@Rational",
      "Rational" => "%@Rational **@Complex *@Rational +@Time -@Time /@Complex Rational@Complex abs2@Rational at ceil@Time div@Complex divmod@Rational fdiv@Complex floor@Time getlocal@Time localtime@Time modulo@Rational quo@Complex remainder@Rational round@Time sum@Enumerator",
      "String" => "pp"
    },
    "**" => {
      "Complex" => "**@Complex pow@Complex",
      "Float" => "**@Complex **@Rational pow@Rational",
      "Rational" => "**@Rational pow@Rational"
    },
    "+" => {
      "Array" => "pp sum",
      "Complex" => "+@Complex Complex@Complex sum@Complex",
      "Enumerator" => "sum@Enumerator",
      "Exception FalseClass Hash MatchData NilClass Object Proc Range Regexp Struct Symbol TrueClass" => "sum",
      "Float" => "% **@Complex *@Complex +@Complex +@Rational /@Complex [] div@Complex fdiv@Complex last@Enumerator pow@Complex quo@Complex rationalize step sum",
      "Integer" => "% %in **@Complex *@Complex +@Complex /@Complex Complex@Complex Rational@Complex abs2@Complex at div@Complex divmod@Complex fdiv@Complex modulo@Complex new pp quo@Complex remainder@Complex step sum upto",
      "Rational" => "%@Complex **@Complex *@Complex +@Rational /@Complex Rational@Complex div@Complex divmod@Complex fdiv@Complex modulo@Complex quo@Complex remainder@Complex step@Rational sum@Rational",
      "Set" => "sum@Set",
      "String" => "% pp step sum",
      "Time" => "sum@Time"
    },
    "-" => {
      "Complex" => "-@Complex ceildiv@Complex",
      "Float" => "**@Complex *@Complex -@Complex -@Rational [] fdiv@Complex last@Enumerator pow@Complex rand rationalize remainder",
      "Integer" => "%in **@Complex *@Complex -@Complex Complex@Complex ceildiv downto pp rand rationalize",
      "Rational" => "%@Rational **@Complex *@Complex -@Rational /@Complex Rational@Complex ceil@Time ceildiv@Rational div@Complex divmod@Rational fdiv@Complex floor@Time getlocal@Time localtime@Time modulo@Rational quo@Complex rationalize remainder@Rational round@Time",
      "String" => "rand"
    },
    "-@" => {
      "Integer" => "ceildiv pp",
      "String" => "pp"
    },
    "/" => {
      "Complex" => "%@Complex **@Complex /@Complex Rational@Complex div@Complex divmod@Complex fdiv@Complex modulo@Complex quo@Complex remainder@Complex",
      "Float" => "/@Complex /@Rational div fdiv quo",
      "Rational" => "%@Rational /@Rational Rational ceil@Time ceildiv@Rational div@Rational divmod@Rational floor@Time getlocal@Time localtime@Time modulo@Rational remainder@Rational round@Time"
    },
    "<" => {
      "Complex" => "<@Complex",
      "Float" => "<@Rational remainder",
      "Integer" => "%for@Enumerator %rescue@Enumerator %splat@Enumerator &@Enumerator +@Enumerator -@Enumerator Array@Enumerator ^@Enumerator all?@Enumerator any?@Enumerator collect@Enumerator collect_concat@Enumerator compact@Enumerator count@Enumerator cycle@Enumerator detect@Enumerator difference@Enumerator digits disjoint?@Enumerator downto drop@Enumerator drop_while@Enumerator each@Enumerator each_cons@Enumerator each_entry@Enumerator each_slice@Enumerator entries@Enumerator filter@Enumerator filter_map@Enumerator find@Enumerator find_all@Enumerator find_index@Enumerator flat_map@Enumerator grep@Enumerator grep_v@Enumerator group_by@Enumerator include?@Enumerator inject@Enumerator intersect?@Enumerator intersection@Enumerator last map@Enumerator max@Enumerator max_by@Enumerator member?@Enumerator merge@Enumerator min@Enumerator min_by@Enumerator minmax@Enumerator minmax_by@Enumerator negative? new@Enumerator next@Enumerator next_values@Enumerator none?@Enumerator one?@Enumerator partition@Enumerator peek@Enumerator peek_values@Enumerator pp reduce@Enumerator reject@Enumerator remainder replace@Enumerator reverse_each@Enumerator select@Enumerator size@Enumerator sort@Enumerator sort_by@Enumerator subtract@Enumerator sum@Enumerator take@Enumerator take_while@Enumerator tally@Enumerator times to_a@Enumerator to_h@Enumerator to_set@Enumerator union@Enumerator uniq@Enumerator zip@Enumerator |@Enumerator",
      "Rational" => "**@Rational <@Rational pow@Rational remainder@Rational"
    },
    "<<" => {
      "Array" => "pp"
    },
    "<=" => {
      "Complex" => "<=@Complex",
      "Float Rational" => "<=@Rational",
      "Integer" => "%in pp"
    },
    "<=>" => {
      "Array" => "!=@Time %case %in %range < <= <=> === ==@Time > >= all? any? between? clamp cover? grep grep_v max min minmax new none? one? rassoc@Time sort sort!",
      "Complex" => "!=@Complex %case@Complex %in@Complex %range@Complex <=>@Complex <=@Complex <@Complex ===@Complex ==@Complex >=@Complex >@Complex cover?@Complex include?@Complex member?@Complex new@Complex",
      "Enumerator" => "!=@Enumerator %case@Enumerator %in@Enumerator %range@Enumerator <=>@Enumerator <=@Enumerator <@Enumerator ===@Enumerator ==@Enumerator >=@Enumerator >@Enumerator cover?@Enumerator new@Enumerator",
      "Exception MatchData Regexp Struct" => "!=@Time %case %in %range < <= <=> === ==@Time > >= cover? new",
      "FalseClass" => "!=@Time %case %in %range < <= <=> === ==@Time > >= cover? new rassoc@Time",
      "Float" => "!=@Time % %case %in %range < <= <=> === ==@Time > >= [] all? any? assoc@Time between? bsearch bsearch_index clamp count@Time cover? delete@Time find_index@Time first@Enumerator grep grep_v include? index@Time max max_by member? min min_by minmax minmax_by@Enumerator new none? one? overlap? rindex@Time sort@Enumerator sort_by@Enumerator step",
      "Hash" => "!=@Time %case %in %range < <= <=> === ==@Time > >= any? between? clamp cover? grep grep_v max_by min_by minmax_by new none? one? rassoc@Time sort sort! sort_by sort_by!",
      "Integer" => "!=@Time % %case %in %range %splat < <= <=> === ==@Time > >= [] all? any? assoc@Time between? clamp count@Time cover? delete@Time div@Time divmod@Rational each_cons@Enumerator each_slice@Enumerator fdiv@Rational find_index@Time first@Enumerator grep grep_v has_value?@Time include? index@Time key@Time max max_by member? min min_by minmax minmax_by modulo@Rational new none? one? overlap? pp rassoc@Time rindex@Time round@Time size@Enumerator sort sort! sort_by sort_by! step value?@Time",
      "NilClass" => "!=@Time %case %in %range < <= <=> === ==@Time > >= all? any? assoc@Time between? cover? grep grep_v max max_by min min_by minmax minmax_by new none? one? sort sort! sort_by sort_by!",
      "Object" => "!= %@Rational %case %in %range %splat < <= <=> == === > >= all? any? assoc between? clamp count cover? delete div divmod@Rational fdiv@Rational find_index grep grep_v has_value? include? index key member? modulo@Rational new none? one? rassoc rindex value?",
      "Proc" => "!=@Time %case %in %range < <= <=> === ==@Time > >= between? clamp cover? new",
      "Range" => "!=@Time %case %in %range < <= <=> === ==@Time > >= any? between? clamp grep grep_v new none? one?",
      "Rational" => "!=@Rational %case@Rational %in@Rational %range@Rational **@Rational <=>@Rational <=@Rational <@Rational ===@Rational ==@Rational >=@Rational >@Rational between?@Rational clamp@Rational cover?@Rational getlocal@Time include?@Rational localtime@Time member?@Rational new@Rational pow@Rational rationalize remainder@Rational round@Time step@Rational",
      "Set" => "!=@Set %case@Set %in@Set %range@Set <=>@Set <=@Set <@Set ===@Set ==@Set >=@Set >@Set cover?@Set new@Set",
      "String" => "!=@Time % %case %in %range < <= <=> === ==@Time > >= [] all? any? assoc@Time between? clamp cover? grep grep_v max max_by min min_by minmax minmax_by new none? one? overlap? pp sort sort! sort_by sort_by! step",
      "Symbol" => "!=@Time %case %in %range < <= <=> === ==@Time > >= any? assoc@Time between? clamp cover? grep grep_v max max_by min min_by minmax new none? one? pp rassoc@Time sort sort!",
      "Time" => "!=@Time %@Rational %case@Time %in@Time %range@Time <=>@Time <=@Time <@Time ===@Time ==@Time >=@Time >@Time all?@Time any?@Time assoc@Time between?@Time clamp@Time count@Time cover?@Time delete@Time div@Time divmod@Rational fdiv@Rational find_index@Time grep@Time grep_v@Time has_value?@Time include?@Time index@Time key@Time member?@Time modulo@Rational new@Time none?@Time one?@Time rassoc@Time rindex@Time value?@Time",
      "TrueClass" => "!=@Time %case %in %range < <= <=> === ==@Time > >= any? cover? grep grep_v new none? one?"
    },
    "==" => {
      "Array" => "!= %@Rational %case %for %in %range %splat <= <=> == === >= all? any? assoc count delete div divmod@Rational fdiv@Rational find_index grep grep_v has_value? include? index key member? modulo@Rational new none? one? pp rassoc rindex step value?",
      "Complex" => "!=@Complex %@Complex %case@Complex %hash@Complex %in@Complex %splat@Complex **@Complex ===@Complex ==@Complex Complex@Complex []@Complex all?@Complex any?@Complex assoc@Complex count@Complex delete@Complex div@Complex divmod@Complex eql?@Complex fdiv@Complex find_index@Complex grep@Complex grep_v@Complex has_value?@Complex include?@Complex index@Complex key@Complex member?@Complex modulo@Complex none?@Complex nonzero?@Complex one?@Complex pow@Complex rassoc@Complex remainder@Complex rindex@Complex step@Complex value?@Complex zero?@Complex",
      "Enumerator" => "!=@Enumerator %@Enumerator %case@Enumerator %in@Enumerator %range@Enumerator <=>@Enumerator <=@Enumerator <@Enumerator ===@Enumerator ==@Enumerator >=@Enumerator >@Enumerator all?@Enumerator any?@Enumerator assoc@Enumerator count@Enumerator cover?@Enumerator delete@Enumerator div@Enumerator divmod@Enumerator fdiv@Enumerator find_index@Enumerator grep@Enumerator grep_v@Enumerator has_value?@Enumerator include?@Enumerator index@Enumerator key@Enumerator member?@Enumerator modulo@Enumerator new@Enumerator none?@Enumerator one?@Enumerator rassoc@Enumerator rindex@Enumerator value?@Enumerator",
      "Exception Object" => "!= %@Rational %case %in %range %splat < <= <=> == === > >= all? any? assoc count cover? delete div divmod@Rational fdiv@Rational find_index grep grep_v has_value? include? index key member? modulo@Rational new none? one? rassoc rindex value?",
      "FalseClass" => "!= %@Rational %case %in %range %splat < <= <=> == === > >= all? any? assoc count cover? delete div divmod@Rational fdiv@Rational find_index grep grep_v has_value? include? index key member? modulo@Rational none? one? rassoc rindex value?",
      "Float" => "!= % %case@Enumerator %for %in@Enumerator %range <=> == ===@Enumerator assoc count delete each_with_index@Enumerator each_with_object@Enumerator eql?@Enumerator fdiv@Rational find_index include? index member? pp rassoc rationalize remainder rindex step with_index@Enumerator with_object@Enumerator",
      "Hash" => "!= %@Rational %case %for %in %range %splat < <= <=> == === > >= all? any? assoc between? clamp count cover? delete div divmod@Rational fdiv@Rational find_index grep grep_v has_value? include? index key max_by member? min_by minmax_by modulo@Rational new none? one? rassoc rindex sort sort! sort_by sort_by! step value?",
      "Integer" => "!= % %case %for %in %range %rescue@Enumerator %splat@Enumerator & +@Enumerator - <=> == === Array@Enumerator ^@Enumerator all? any? assoc ceil@Time ceildiv@Rational collect@Enumerator collect_concat@Enumerator compact@Enumerator count cycle@Enumerator delete detect@Enumerator difference disjoint?@Enumerator div divmod@Rational drop@Enumerator drop_while@Enumerator each@Enumerator each_cons@Enumerator each_entry@Enumerator each_slice@Enumerator each_with_index@Enumerator each_with_object@Enumerator entries@Enumerator eql? filter@Enumerator filter_map@Enumerator find@Enumerator find_all@Enumerator find_index flat_map@Enumerator floor@Time getlocal@Time grep grep_v group_by@Enumerator has_value? include? index inject@Enumerator intersect?@Enumerator intersection key localtime@Time map@Enumerator max@Enumerator max_by@Enumerator member? merge@Enumerator min@Enumerator min_by@Enumerator minmax@Enumerator minmax_by@Enumerator modulo@Rational new next@Enumerator next_values@Enumerator none? one? partition@Enumerator peek@Enumerator peek_values@Enumerator pp rassoc reduce@Enumerator reject@Enumerator remainder@Rational replace@Enumerator reverse_each@Enumerator rindex round@Time select@Enumerator size@Enumerator sort@Enumerator sort_by@Enumerator step subtract@Enumerator sum@Enumerator take@Enumerator take_while@Enumerator tally@Enumerator to_a@Enumerator to_h@Enumerator to_set@Enumerator union uniq@Enumerator value? with_index@Enumerator with_object@Enumerator zip@Enumerator |",
      "MatchData Struct" => "!= %@Rational %case %in %range < <= <=> == === > >= all? any? assoc count cover? delete div divmod@Rational fdiv@Rational find_index grep grep_v has_value? include? index key member? modulo@Rational new none? one? rassoc rindex value?",
      "NilClass" => "!= %@Rational %case %for %in %range %splat < <= <=> == === > >= all? any? assoc between? count cover? delete div divmod@Rational fdiv@Rational find_index grep grep_v has_value? include? index key max max_by member? min min_by minmax minmax_by modulo@Rational none? one? pp rassoc rindex sort sort! sort_by sort_by! step value?",
      "Proc" => "!= %@Rational %case %in %range < <= <=> == === > >= assoc between? clamp count cover? delete div divmod@Rational fdiv@Rational find_index has_value? include? index key member? modulo@Rational new rassoc rindex step value?",
      "Range" => "!= %@Rational %case %for %in %range < <= <=> == === > >= any? assoc between? clamp count delete div divmod@Rational fdiv@Rational find_index grep grep_v has_value? include? index key member? modulo@Rational new none? one? rassoc rindex step value?",
      "Rational" => "!=@Rational %@Rational %case@Rational %hash@Rational %in@Rational %splat@Rational ===@Rational ==@Rational []@Rational all?@Rational any?@Rational assoc@Rational ceil@Time ceildiv@Rational count@Rational delete@Rational div@Rational divmod@Rational eql?@Rational find_index@Rational floor@Time getlocal@Time grep@Rational grep_v@Rational has_value?@Rational include?@Rational index@Rational key@Rational localtime@Time member?@Rational modulo@Rational none?@Rational nonzero?@Rational one?@Rational rassoc@Rational rationalize@Rational remainder@Rational rindex@Rational round@Time step@Rational value?@Rational zero?@Rational",
      "Regexp" => "!= %@Rational %case %in %range < <= <=> == === > >= assoc count cover? delete div divmod@Rational fdiv@Rational find_index has_value? include? index key member? modulo@Rational rassoc rindex value?",
      "Set" => "!=@Set %@Rational %case@Set %in@Set ===@Set ==@Set assoc@Set count@Set delete@Set div@Set divmod@Rational fdiv@Rational find_index@Set has_value?@Set include?@Set index@Set key@Set member?@Set modulo@Rational rassoc@Set rindex@Set value?@Set",
      "String" => "!= %@Rational %case %for %in %range <=> == === all? any? assoc count delete div divmod@Rational fdiv@Rational find_index grep grep_v has_value? include? index key member? modulo@Rational new none? one? pp rassoc rindex step value?",
      "Symbol" => "!= %@Rational %case %for %in == === all? any? assoc count delete div divmod@Rational fdiv@Rational find_index grep grep_v has_value? include? index key member? modulo@Rational none? one? pp rassoc rindex value?",
      "Time" => "!=@Time %@Rational %case@Time %in@Time ===@Time ==@Time all?@Time any?@Time assoc@Time count@Time delete@Time div@Time divmod@Rational fdiv@Rational find_index@Time grep@Time grep_v@Time has_value?@Time include?@Time index@Time key@Time member?@Time modulo@Rational none?@Time one?@Time rassoc@Time rindex@Time value?@Time",
      "TrueClass" => "!= %@Rational %case %for %in %range %splat < <= <=> == === > >= all? any? assoc count cover? delete div divmod@Rational fdiv@Rational find_index grep grep_v has_value? include? index key member? modulo@Rational none? one? rassoc rindex value?"
    },
    "===" => {
      "Array Exception FalseClass Float Hash Integer NilClass Object Proc Range Regexp TrueClass" => "%case %in %splat all? any? grep grep_v none? one?",
      "Complex" => "%case@Complex %in@Complex %splat@Complex all?@Complex any?@Complex grep@Complex grep_v@Complex none?@Complex one?@Complex",
      "Enumerator" => "%case@Enumerator %in@Enumerator all?@Enumerator any?@Enumerator grep@Enumerator grep_v@Enumerator none?@Enumerator one?@Enumerator",
      "MatchData Struct" => "%case %in all? any? grep grep_v none? one?",
      "Rational" => "%case@Rational %in@Rational %splat@Rational all?@Rational any?@Rational grep@Rational grep_v@Rational none?@Rational one?@Rational",
      "Set" => "%case@Set %in@Set all?@Set any?@Set disjoint?@Set grep@Set grep_v@Set intersect?@Set none?@Set one?@Set",
      "String" => "%case %in %splat all? any? grep grep_v none? one? pp",
      "Symbol" => "%case %in %splat all? any? grep grep_v none? one? unicode_normalize unicode_normalized?",
      "Time" => "%case@Time %in@Time all?@Time any?@Time grep@Time grep_v@Time none?@Time one?@Time"
    },
    "=~" => {
      "Array Exception FalseClass Float Hash Integer MatchData NilClass Object Proc Range Struct Symbol TrueClass" => "!~ =~",
      "Complex" => "!~@Complex =~@Complex",
      "Enumerator" => "!~@Enumerator =~@Enumerator",
      "Rational" => "!~@Rational =~@Rational",
      "Regexp" => "!~ pp",
      "Set" => "!~@Set =~@Set",
      "String" => "!~",
      "Time" => "!~@Time =~@Time"
    },
    ">" => {
      "Array Hash String Symbol" => "max min minmax sort sort!",
      "Complex" => ">@Complex",
      "Float" => ">@Rational first@Enumerator max@Enumerator min@Enumerator minmax@Enumerator remainder sort@Enumerator",
      "Integer" => "first@Enumerator positive? pp remainder step upto",
      "Range" => "sort sort!",
      "Rational" => ">@Rational remainder@Rational step@Rational"
    },
    ">=" => {
      "Complex" => ">=@Complex",
      "Float Rational" => ">=@Rational",
      "Integer" => "%for@Enumerator %in %rescue@Enumerator %splat@Enumerator &@Enumerator +@Enumerator -@Enumerator Array@Enumerator ^@Enumerator all?@Enumerator any?@Enumerator collect@Enumerator collect_concat@Enumerator compact@Enumerator count@Enumerator cycle@Enumerator detect@Enumerator difference@Enumerator disjoint?@Enumerator drop@Enumerator drop_while@Enumerator each@Enumerator each_cons@Enumerator each_entry@Enumerator each_slice@Enumerator entries@Enumerator filter@Enumerator filter_map@Enumerator find@Enumerator find_all@Enumerator find_index@Enumerator flat_map@Enumerator grep@Enumerator grep_v@Enumerator group_by@Enumerator include?@Enumerator inject@Enumerator intersect?@Enumerator intersection@Enumerator map@Enumerator max@Enumerator max_by@Enumerator member?@Enumerator merge@Enumerator min@Enumerator min_by@Enumerator minmax@Enumerator minmax_by@Enumerator new@Enumerator next@Enumerator next_values@Enumerator none?@Enumerator one?@Enumerator partition@Enumerator peek@Enumerator peek_values@Enumerator reduce@Enumerator reject@Enumerator replace@Enumerator reverse_each@Enumerator select@Enumerator sort@Enumerator sort_by@Enumerator subtract@Enumerator sum@Enumerator take@Enumerator take_while@Enumerator tally@Enumerator to_a@Enumerator to_h@Enumerator to_set@Enumerator union@Enumerator uniq@Enumerator zip@Enumerator |@Enumerator",
      "String" => "pp"
    },
    "[]" => {
      "Array Hash" => "%in pp",
      "MatchData String Struct" => "pp"
    },
    "[]=" => {
      "Hash" => "pp"
    },
    "^" => {
      "Complex" => "^@Complex",
      "Float" => "^",
      "Rational" => "^@Rational"
    },
    "abs" => {
      "Array Exception FalseClass Float Hash MatchData NilClass Object Proc Range Regexp String Struct Symbol TrueClass" => "rationalize",
      "Complex" => "rationalize@Complex",
      "Enumerator" => "rationalize@Enumerator",
      "Rational" => "rationalize@Rational",
      "Set" => "rationalize@Set",
      "Time" => "rationalize@Time"
    },
    "all?" => {
      "Array" => "pp"
    },
    "any?" => {
      "Array" => "disjoint?@Set intersect?@Set pp",
      "Enumerator" => "disjoint?@Enumerator intersect?@Enumerator",
      "Hash Object Range Struct" => "disjoint?@Set intersect?@Set"
    },
    "begin" => {
      "Array Float Proc String" => "[] []= byteslice bytesplice clamp fill rand slice slice! values_at",
      "Complex" => "[]@Complex byteslice@Complex clamp@Complex rand@Complex slice!@Complex slice@Complex values_at@Complex",
      "Enumerator" => "[]@Enumerator byteslice@Enumerator clamp@Enumerator rand@Enumerator slice!@Enumerator slice@Enumerator sum@Enumerator values_at@Enumerator",
      "Exception FalseClass MatchData Regexp Symbol TrueClass" => "[] byteslice clamp rand slice slice! values_at",
      "Hash" => "[] []= byteslice bytesplice clamp fill rand slice slice! sum values_at",
      "Integer" => "[] bytesplice clamp fill rand",
      "NilClass" => "[] []= byteslice bytesplice clamp fill slice slice! values_at",
      "Object Struct" => "[] byteslice clamp rand slice slice! sum values_at",
      "Range" => "pp",
      "Rational" => "[]@Rational byteslice@Rational clamp@Rational rand@Rational slice!@Rational slice@Rational values_at@Rational",
      "Set" => "[]@Set byteslice@Set clamp@Set rand@Set slice!@Set slice@Set sum@Set values_at@Set",
      "Time" => "[]@Time byteslice@Time clamp@Time rand@Time slice!@Time slice@Time values_at@Time"
    },
    "call" => {
      "Array Float Hash Integer Range String" => "detect find rfind",
      "Proc" => "!= % %block_arg %case %defined %dsplat %for %hash %in %interp %masgn %not %params %range %rescue %safe %splat %yield Array Complex Float Hash Integer Rational String [] all? any? at atan2 bsearch bsearch_index bytes catch cbrt chars classify@Set codepoints collect collect! collect_concat combination compile count cycle deconstruct_keys delete delete_if detect divide@Set downto drop_while each each_byte each_char each_codepoint each_cons each_entry each_grapheme_cluster each_index each_key each_line each_pair each_slice each_value each_with_index each_with_object escape exp fetch fetch_values fill filter filter! filter_map find find_all find_index flat_map format full_message grapheme_clusters grep grep_v group_by gsub gsub! hypot index inject inspect keep_if lines log loop map map! match max max_by merge merge! message min min_by minmax minmax_by new none? now one? p partition permutation pp print printf product putc puts raise rand reduce reject reject! repeated_combination repeated_permutation reverse_each rfind rindex scan select select! sin sort sort! sort_by sort_by! split sprintf sqrt srand step sub sub! sum take_while tap then throw times to_h to_set transform_keys transform_keys! transform_values transform_values! try_convert union uniq uniq! update upto warn with_index@Enumerator with_object@Enumerator yield_self zip"
    },
    "ceil" => {
      "Rational" => "rationalize"
    },
    "chomp!" => {
      "String" => "pp"
    },
    "clear" => {
      "Array" => "pp"
    },
    "coerce" => {
      "Array" => "% %case %in %range & * ** + - / < <= <=> === > >= ^ all? any? between? ceildiv clamp cover? div divmod downto fdiv grep grep_v include? member? modulo new none? one? pow quo remainder step sum upto |",
      "Complex" => "%@Complex %case@Complex %in@Complex %range@Complex &@Complex **@Complex *@Complex +@Complex -@Complex /@Complex <=>@Complex <=@Complex <@Complex ===@Complex >=@Complex >@Complex ^@Complex ceildiv@Complex cover?@Complex div@Complex divmod@Complex fdiv@Complex include?@Complex member?@Complex modulo@Complex new@Complex pow@Complex quo@Complex remainder@Complex |@Complex",
      "Enumerator" => "%@Enumerator %case@Enumerator %in@Enumerator %range@Enumerator &@Enumerator **@Enumerator *@Enumerator +@Enumerator -@Enumerator /@Enumerator <=>@Enumerator <=@Enumerator <@Enumerator ===@Enumerator >=@Enumerator >@Enumerator ^@Enumerator ceildiv@Enumerator cover?@Enumerator div@Enumerator divmod@Enumerator fdiv@Enumerator include?@Enumerator member?@Enumerator modulo@Enumerator new@Enumerator pow@Enumerator quo@Enumerator remainder@Enumerator |@Enumerator",
      "Exception FalseClass MatchData Object Regexp Struct" => "% %case %in %range & * ** + - / < <= <=> === > >= ^ ceildiv cover? div divmod fdiv include? member? modulo new pow quo remainder |",
      "Float" => "% & [] ^ divmod last@Enumerator modulo remainder |",
      "Hash" => "% %case %in %range & * ** + - / < <= <=> === > >= ^ any? between? ceildiv clamp cover? div divmod downto fdiv grep grep_v include? member? modulo new none? one? pow quo remainder step sum upto |",
      "Integer" => "%for@Enumerator %rescue@Enumerator %splat@Enumerator &@Enumerator +@Enumerator -@Enumerator Array@Enumerator [] ^@Enumerator all?@Enumerator any?@Enumerator collect@Enumerator collect_concat@Enumerator compact@Enumerator count@Enumerator cycle@Enumerator detect@Enumerator difference@Enumerator disjoint?@Enumerator drop@Enumerator drop_while@Enumerator each@Enumerator each_cons@Enumerator each_entry@Enumerator each_slice@Enumerator entries@Enumerator filter@Enumerator filter_map@Enumerator find@Enumerator find_all@Enumerator find_index@Enumerator first@Enumerator flat_map@Enumerator grep@Enumerator grep_v@Enumerator group_by@Enumerator include?@Enumerator inject@Enumerator intersect?@Enumerator intersection@Enumerator last@Enumerator map@Enumerator max@Enumerator max_by@Enumerator member?@Enumerator merge@Enumerator min@Enumerator min_by@Enumerator minmax@Enumerator minmax_by@Enumerator new@Enumerator next@Enumerator next_values@Enumerator none?@Enumerator one?@Enumerator partition@Enumerator peek@Enumerator peek_values@Enumerator reduce@Enumerator reject@Enumerator replace@Enumerator reverse_each@Enumerator select@Enumerator sort@Enumerator sort_by@Enumerator subtract@Enumerator sum take@Enumerator take_while@Enumerator tally@Enumerator to_a@Enumerator to_h@Enumerator to_set@Enumerator union@Enumerator uniq@Enumerator zip@Enumerator |@Enumerator",
      "NilClass" => "% %case %in %range & * ** + - / < <= <=> === > >= ^ all? any? between? ceildiv cover? div divmod downto fdiv grep grep_v include? max max_by member? min min_by minmax_by modulo none? one? pow quo remainder sort_by step sum upto |",
      "Proc" => "% %case %in %range & * ** + - / < <= <=> === > >= ^ between? ceildiv clamp cover? div divmod fdiv include? member? modulo new pow quo remainder |",
      "Range" => "% %case %in %range & * ** + - / < <= <=> === > >= ^ any? between? ceildiv clamp div divmod downto fdiv grep grep_v include? member? modulo new none? one? pow quo remainder step sum upto |",
      "Rational" => "%@Rational %case@Rational %in@Rational %range@Rational &@Rational **@Complex **@Rational *@Rational +@Rational -@Rational /@Complex /@Rational <=>@Rational <=@Rational <@Rational ===@Rational >=@Rational >@Rational Rational@Complex ^@Rational ceil@Time ceildiv@Rational cover?@Rational div@Complex div@Rational divmod@Rational fdiv@Complex fdiv@Rational floor@Time include?@Rational member?@Rational modulo@Rational new@Rational pow@Rational quo@Complex quo@Rational rationalize remainder@Rational round@Time sum@Rational |@Rational",
      "Set" => "%@Set %case@Set %in@Set %range@Set &@Set **@Set *@Set +@Set -@Set /@Set <=>@Set <=@Set <@Set ===@Set >=@Set >@Set ^@Set ceildiv@Set cover?@Set div@Set divmod@Set fdiv@Set include?@Set member?@Set modulo@Set new@Set pow@Set quo@Set remainder@Set |@Set",
      "String" => "% %case %in %range & * ** + - / < <= <=> === > >= [] ^ all? any? between? ceildiv clamp cover? div divmod downto fdiv grep grep_v include? max max_by member? min min_by minmax minmax_by modulo new none? one? overlap? pow quo remainder sort sort! sort_by step sum upto |",
      "Symbol" => "% %case %in %range & * ** + - / < <= <=> === > >= ^ any? ceildiv cover? div divmod fdiv grep grep_v include? max_by member? min_by minmax_by modulo new none? one? pow quo remainder sort_by sum |",
      "Time" => "!=@Time %@Time %case@Time %in@Time %range@Time &@Time **@Time *@Time +@Time -@Time /@Time <=>@Time <=@Time <@Time ===@Time ==@Time >=@Time >@Time ^@Time all?@Time any?@Time assoc@Time between?@Time ceildiv@Time clamp@Time count@Time cover?@Time delete@Time div@Time divmod@Time fdiv@Time find_index@Time grep@Time grep_v@Time has_value?@Time include?@Time index@Time key@Time member?@Time modulo@Time new@Time none?@Time one?@Time pow@Time quo@Time rassoc@Time remainder@Time rindex@Time value?@Time |@Time",
      "TrueClass" => "% %case %in %range & * ** + - / < <= <=> === > >= ^ ceildiv cover? div divmod fdiv grep grep_v include? member? modulo new one? pow quo remainder sum |"
    },
    "compact" => {
      "Array" => "pp"
    },
    "compact!" => {
      "Array" => "pp"
    },
    "compare_by_identity" => {
      "Hash" => "%hash pp"
    },
    "deconstruct" => {
      "Array Exception FalseClass Float Hash Integer MatchData NilClass Object Proc Range Regexp String Struct Symbol TrueClass" => "%in",
      "Complex" => "%in@Complex",
      "Enumerator" => "%in@Enumerator",
      "Rational" => "%in@Rational",
      "Set" => "%in@Set",
      "Time" => "%in@Time"
    },
    "deconstruct_keys" => {
      "Array Exception FalseClass Float Hash Integer MatchData NilClass Object Proc Range Regexp String Struct Symbol TrueClass" => "%in",
      "Complex" => "%in@Complex",
      "Enumerator" => "%in@Enumerator",
      "Rational" => "%in@Rational",
      "Set" => "%in@Set",
      "Time" => "%in@Time"
    },
    "default" => {
      "Hash" => "%block_arg & * ===@Rational [] ^ dig divide@Set divmod@Rational fdiv@Complex floor@Rational group_by gsub gsub! modulo@Rational pp puts quo remainder singleton_method_added sub sub! union values_at |"
    },
    "delete" => {
      "Array Hash" => "pp"
    },
    "delete_prefix!" => {
      "String" => "pp"
    },
    "detailed_message" => {
      "Exception" => "full_message"
    },
    "dig" => {
      "Array FalseClass Float Hash Integer Range String Symbol" => "dig"
    },
    "div" => {
      "Complex" => "ceildiv@Complex div@Complex",
      "Integer" => "ceildiv",
      "Rational" => "%@Rational ceil@Time ceildiv@Rational div@Rational divmod@Rational floor@Time getlocal@Time localtime@Time modulo@Rational remainder@Rational round@Time"
    },
    "divmod" => {
      "Complex" => "divmod@Complex",
      "Float" => "divmod",
      "Integer" => "new",
      "Rational" => "divmod@Rational getlocal@Time localtime@Time"
    },
    "downto" => {
      "Integer" => "pp"
    },
    "each" => {
      "Array" => "%block_arg %for %rescue@Enumerator %splat@Enumerator &@Set +@Enumerator -@Set Array@Enumerator ^@Enumerator all?@Enumerator any?@Enumerator collect@Enumerator collect_concat compact@Enumerator count@Enumerator cycle@Enumerator detect@Enumerator difference@Set disjoint?@Enumerator drop@Enumerator drop_while@Enumerator each@Enumerator each_cons each_entry each_slice each_with_index each_with_object entries filter@Enumerator filter_map find@Enumerator find_all find_index@Enumerator first@Enumerator flat_map grep grep_v group_by include?@Enumerator inject intersect?@Enumerator intersection@Set map@Enumerator max@Enumerator max_by member? merge@Enumerator min@Enumerator min_by minmax minmax_by new@Enumerator next@Enumerator next_values@Enumerator none?@Enumerator one?@Enumerator partition peek@Enumerator peek_values@Enumerator pp reduce reject@Enumerator replace@Enumerator reverse_each@Enumerator select@Enumerator sort@Enumerator sort_by sort_by! subtract@Set sum@Enumerator take@Enumerator take_while@Enumerator tally to_a@Enumerator to_h@Enumerator to_set@Enumerator union@Enumerator uniq@Enumerator with_index@Enumerator with_object@Enumerator zip |@Enumerator",
      "Complex" => "%for@Complex &@Complex +@Complex -@Complex ^@Complex difference@Complex intersection@Complex merge@Complex new@Complex replace@Complex subtract@Complex union@Complex zip@Complex |@Complex",
      "Enumerator" => "%for@Enumerator %rescue@Enumerator %splat@Enumerator &@Enumerator +@Enumerator -@Enumerator Array@Enumerator ^@Enumerator all?@Enumerator any?@Enumerator collect@Enumerator collect_concat@Enumerator compact@Enumerator count@Enumerator cycle@Enumerator detect@Enumerator difference@Enumerator disjoint?@Enumerator drop@Enumerator drop_while@Enumerator each_cons@Enumerator each_entry@Enumerator each_slice@Enumerator entries@Enumerator filter@Enumerator filter_map@Enumerator find@Enumerator find_all@Enumerator find_index@Enumerator first@Enumerator flat_map@Enumerator grep@Enumerator grep_v@Enumerator group_by@Enumerator include?@Enumerator inject@Enumerator intersect?@Enumerator intersection@Enumerator map@Enumerator max@Enumerator max_by@Enumerator member?@Enumerator merge@Enumerator min@Enumerator min_by@Enumerator minmax@Enumerator minmax_by@Enumerator new@Enumerator next@Enumerator next_values@Enumerator none?@Enumerator one?@Enumerator partition@Enumerator peek@Enumerator peek_values@Enumerator reduce@Enumerator reject@Enumerator replace@Enumerator reverse_each@Enumerator select@Enumerator sort@Enumerator sort_by@Enumerator subtract@Enumerator sum@Enumerator take@Enumerator take_while@Enumerator tally@Enumerator to_a@Enumerator to_h@Enumerator to_set@Enumerator union@Enumerator uniq@Enumerator zip |@Enumerator",
      "Exception FalseClass MatchData Proc Regexp" => "%for &@Set +@Set -@Set ^@Set difference@Set intersection@Set merge@Set new replace@Set subtract@Set union@Set zip |@Set",
      "Float Integer String Symbol TrueClass" => "%for &@Set +@Set -@Set ^@Set difference@Set intersection@Set merge@Set new replace@Set subtract@Set sum@Set union@Set zip |@Set",
      "Hash" => "%for &@Set +@Set -@Set ^@Set all? collect collect_concat count cycle detect difference@Set drop drop_while each_cons each_entry each_slice each_with_index each_with_object entries filter_map find find_all find_index first flat_map grep grep_v group_by inject intersection@Set map max max_by merge@Set min min_by minmax minmax_by new none? one? partition pp reduce replace@Set reverse_each sort sort_by subtract@Set sum take take_while tally to_set union@Set uniq zip |@Set",
      "NilClass" => "%for &@Set +@Set -@Set ^@Set difference@Set intersection@Set merge@Set replace@Set subtract@Set sum@Set union@Set zip |@Set",
      "Object" => "%for %rescue %splat &@Set +@Set -@Set Array ^@Set all? any? collect collect_concat compact count cycle detect difference@Set disjoint?@Set drop drop_while each_cons each_entry each_slice each_with_index each_with_object entries filter filter_map find find_all find_index first flat_map grep grep_v group_by include? inject intersect?@Set intersection@Set map max max_by member? merge@Set min min_by minmax minmax_by new none? one? partition reduce reject replace@Set reverse_each select sort sort_by subtract@Set sum take take_while tally to_a to_h to_set union@Set uniq zip |@Set",
      "Range" => "%for %rescue %splat &@Set +@Set -@Set Array ^@Set all? any? collect collect_concat compact count cycle detect difference@Set disjoint?@Set drop drop_while each@Enumerator each_cons each_entry each_slice each_with_index each_with_object entries filter filter_map find find_all find_index first flat_map grep grep_v group_by include?@Enumerator inject intersect?@Set intersection@Set last map max max_by member?@Enumerator merge@Set min min_by minmax minmax_by new next@Enumerator next_values@Enumerator none? one? partition peek@Enumerator peek_values@Enumerator pp reduce reject replace@Set reverse_each select sort sort_by subtract@Set sum take take_while tally to_a to_h to_set union@Set uniq with_index@Enumerator with_object@Enumerator zip |@Set",
      "Rational" => "%for@Rational &@Rational +@Rational -@Rational ^@Rational difference@Rational intersection@Rational merge@Rational new@Rational replace@Rational subtract@Rational union@Rational zip@Rational |@Rational",
      "Set" => "%for@Set all?@Set any?@Set collect@Set collect_concat@Set compact@Set count@Set cycle@Set detect@Set drop@Set drop_while@Set each_cons@Set each_entry@Set each_slice@Set each_with_index@Set each_with_object@Set entries@Set filter@Set filter_map@Set find@Set find_all@Set find_index@Set first@Set flat_map@Set grep@Set grep_v@Set group_by@Set inject@Set map@Set max@Set max_by@Set min@Set min_by@Set minmax@Set minmax_by@Set new@Set none?@Set one?@Set partition@Set pp@Set reduce@Set reject@Set reverse_each@Set select@Set sort@Set sort_by@Set sum@Set take@Set take_while@Set tally@Set to_h@Set to_set@Set uniq@Set zip@Set",
      "Struct" => "%for &@Set +@Set -@Set ^@Set all? any? collect collect_concat compact count cycle detect difference@Set disjoint?@Set drop drop_while each_cons each_entry each_slice each_with_index each_with_object entries filter_map find find_all find_index first flat_map grep grep_v group_by include? inject intersect?@Set intersection@Set map max max_by member? merge@Set min min_by minmax minmax_by new none? one? partition reduce reject replace@Set reverse_each sort sort_by subtract@Set sum take take_while tally to_set union@Set uniq zip |@Set",
      "Time" => "%for@Time &@Set +@Set -@Set ^@Set difference@Set intersection@Set merge@Set new@Time replace@Set subtract@Set union@Set zip@Time |@Set"
    },
    "each_cons" => {
      "Range" => "%for@Enumerator %rescue@Enumerator %splat@Enumerator &@Enumerator +@Enumerator -@Enumerator Array@Enumerator ^@Enumerator all?@Enumerator any?@Enumerator collect@Enumerator collect_concat@Enumerator compact@Enumerator count@Enumerator cycle@Enumerator detect@Enumerator difference@Enumerator disjoint?@Enumerator drop@Enumerator drop_while@Enumerator each@Enumerator each_cons@Enumerator each_entry@Enumerator each_slice@Enumerator each_with_index@Enumerator each_with_object@Enumerator entries@Enumerator filter@Enumerator filter_map@Enumerator find@Enumerator find_all@Enumerator find_index@Enumerator first@Enumerator flat_map@Enumerator grep@Enumerator grep_v@Enumerator group_by@Enumerator include?@Enumerator inject@Enumerator intersect?@Enumerator intersection@Enumerator map@Enumerator max@Enumerator max_by@Enumerator member?@Enumerator merge@Enumerator min@Enumerator min_by@Enumerator minmax@Enumerator minmax_by@Enumerator new@Enumerator next@Enumerator next_values@Enumerator none?@Enumerator one?@Enumerator partition@Enumerator peek@Enumerator peek_values@Enumerator reduce@Enumerator reject@Enumerator replace@Enumerator reverse_each@Enumerator select@Enumerator sort@Enumerator sort_by@Enumerator subtract@Enumerator sum@Enumerator take@Enumerator take_while@Enumerator tally@Enumerator to_a@Enumerator to_h@Enumerator to_set@Enumerator union@Enumerator uniq@Enumerator with_index@Enumerator with_object@Enumerator zip@Enumerator |@Enumerator"
    },
    "each_entry" => {
      "Array" => "&@Set -@Set difference@Set intersection@Set subtract@Set",
      "Complex" => "&@Complex +@Complex -@Complex ^@Complex difference@Complex intersection@Complex merge@Complex new@Complex replace@Complex subtract@Complex union@Complex |@Complex",
      "Enumerator" => "&@Enumerator +@Enumerator -@Enumerator ^@Enumerator difference@Enumerator intersection@Enumerator merge@Enumerator new@Enumerator replace@Enumerator subtract@Enumerator to_set@Enumerator union@Enumerator |@Enumerator",
      "Exception FalseClass MatchData Proc Regexp" => "&@Set +@Set -@Set ^@Set difference@Set intersection@Set merge@Set new replace@Set subtract@Set union@Set |@Set",
      "Float Integer String Symbol TrueClass" => "&@Set +@Set -@Set ^@Set difference@Set intersection@Set merge@Set new replace@Set subtract@Set sum@Set union@Set |@Set",
      "Hash Range" => "&@Set +@Set -@Set ^@Set difference@Set intersection@Set merge@Set new replace@Set subtract@Set sum@Set to_set union@Set |@Set",
      "NilClass" => "&@Set +@Set -@Set ^@Set difference@Set intersection@Set merge@Set replace@Set subtract@Set sum@Set union@Set |@Set",
      "Object Struct" => "&@Set +@Set -@Set ^@Set difference@Set intersection@Set merge@Set new replace@Set subtract@Set to_set union@Set |@Set",
      "Rational" => "&@Rational +@Rational -@Rational ^@Rational difference@Rational intersection@Rational merge@Rational new@Rational replace@Rational subtract@Rational union@Rational |@Rational",
      "Set" => "new@Set to_set@Set",
      "Time" => "&@Set +@Set -@Set ^@Set difference@Set intersection@Set merge@Set new@Time replace@Set subtract@Set union@Set |@Set"
    },
    "each_pair" => {
      "Hash" => "pp"
    },
    "each_slice" => {
      "Range" => "%for@Enumerator %rescue@Enumerator %splat@Enumerator &@Enumerator +@Enumerator -@Enumerator Array@Enumerator ^@Enumerator all?@Enumerator any?@Enumerator collect@Enumerator collect_concat@Enumerator compact@Enumerator count@Enumerator cycle@Enumerator detect@Enumerator difference@Enumerator disjoint?@Enumerator drop@Enumerator drop_while@Enumerator each@Enumerator each_cons@Enumerator each_entry@Enumerator each_slice@Enumerator each_with_index@Enumerator each_with_object@Enumerator entries@Enumerator filter@Enumerator filter_map@Enumerator find@Enumerator find_all@Enumerator find_index@Enumerator first@Enumerator flat_map@Enumerator grep@Enumerator grep_v@Enumerator group_by@Enumerator include?@Enumerator inject@Enumerator intersect?@Enumerator intersection@Enumerator map@Enumerator max@Enumerator max_by@Enumerator member?@Enumerator merge@Enumerator min@Enumerator min_by@Enumerator minmax@Enumerator minmax_by@Enumerator new@Enumerator next@Enumerator next_values@Enumerator none?@Enumerator one?@Enumerator partition@Enumerator peek@Enumerator peek_values@Enumerator reduce@Enumerator reject@Enumerator replace@Enumerator reverse_each@Enumerator select@Enumerator sort@Enumerator sort_by@Enumerator subtract@Enumerator sum@Enumerator take@Enumerator take_while@Enumerator tally@Enumerator to_a@Enumerator to_h@Enumerator to_set@Enumerator union@Enumerator uniq@Enumerator with_index@Enumerator with_object@Enumerator zip@Enumerator |@Enumerator"
    },
    "each_with_index" => {
      "Array" => "pp"
    },
    "empty?" => {
      "Array" => "pp to_set",
      "Hash" => "pp"
    },
    "encoding" => {
      "String" => "unicode_normalize unicode_normalized?"
    },
    "end" => {
      "Range" => "pp"
    },
    "eql?" => {
      "Array" => "!=@Set %hash %range@Set & +@Set - <=>@Set <=@Set ==@Set >=@Set [] ^@Set all?@Set any?@Set delete difference dig disjoint?@Set eql? except fetch fetch_values grep@Set grep_v@Set has_key? include? intersect? intersection key? member? merge@Set new@Set none?@Set one?@Set slice subset?@Set subtract@Set sum@Set superset?@Set union values_at |",
      "Complex" => "%hash@Complex []@Complex",
      "Enumerator" => "member?@Enumerator",
      "Exception Regexp" => "%hash",
      "FalseClass" => "%hash@Complex %hash@Rational",
      "Float" => "& - difference eql? intersect? intersection union |",
      "Hash" => "%hash & - [] delete difference dig eql? except fetch fetch_values group_by has_key? include? intersect? intersection key? member? slice tally union uniq uniq! values_at |",
      "Integer" => "%hash & - [] difference eql? intersect? intersection union |",
      "MatchData Struct" => "%hash []",
      "NilClass Symbol TrueClass" => "%hash & - difference intersect? intersection union |",
      "Object" => "%hash include?",
      "Proc" => "%hash dig except fetch values_at",
      "Range" => "%hash & - [] difference intersect? intersection union |",
      "Rational" => "%hash@Rational []@Rational",
      "Set" => "%hash@Set []@Set divide@Set",
      "String" => "%hash & - [] delete difference dig eql? except fetch fetch_values has_key? include? intersect? intersection key? member? slice union values_at |",
      "Time" => "%hash@Time []@Time"
    },
    "exclude_end?" => {
      "Range" => "pp"
    },
    "fdiv" => {
      "Complex Float" => "fdiv@Complex",
      "Integer" => "%@Time -@Time /@Complex Float@Time coerce@Time fdiv@Complex format@Time printf@Time quo sum@Time to_f@Time",
      "Rational" => "fdiv@Rational"
    },
    "fetch" => {
      "Array" => "fetch_values",
      "Hash" => "pp"
    },
    "find" => {
      "Array" => "pp"
    },
    "find_all" => {
      "Array" => "pp"
    },
    "first" => {
      "Array" => "pp"
    },
    "flat_map" => {
      "Array" => "pp"
    },
    "flatten" => {
      "Array" => "pp"
    },
    "flatten!" => {
      "Array" => "flatten"
    },
    "floor" => {
      "Complex" => "%@Complex div@Complex divmod@Complex modulo@Complex remainder@Complex",
      "Float" => "%@Rational div divmod@Rational modulo@Rational remainder@Rational",
      "Rational" => "%@Rational ceil@Time ceildiv@Rational div@Rational divmod@Rational floor@Time getlocal@Time localtime@Time modulo@Rational remainder@Rational round@Time"
    },
    "full_message" => {
      "Exception" => "full_message"
    },
    "gsub" => {
      "String" => "unicode_normalize"
    },
    "hash" => {
      "Array" => "!=@Set %case@Set %hash %in@Set %range@Set &@Set +@Set -@Set <<@Set <=>@Set <=@Set ===@Set ==@Set >=@Set [] []= ^@Set add?@Set add@Set all?@Set any?@Set classify@Set delete delete?@Set difference@Set dig disjoint?@Set divide@Set eql?@Set except fetch fetch_values filter!@Set flatten@Set grep@Set grep_v@Set group_by has_key? hash include? intersect?@Set intersection@Set invert keep_if@Set key? member? merge@Set new none?@Set one?@Set replace@Set reset@Set select!@Set slice store subset?@Set subtract@Set sum@Set superset?@Set tally to_set transform_keys transform_keys! union@Set uniq uniq! values_at |@Set",
      "Complex" => "%case@Complex %hash@Complex %in@Complex <<@Complex ===@Complex []@Complex add?@Complex add@Complex delete?@Complex delete@Complex dig@Complex except@Complex fetch@Complex fetch_values@Complex has_key?@Complex include?@Complex key?@Complex member?@Complex slice@Complex values_at@Complex",
      "Enumerator" => "%case@Enumerator %hash@Enumerator %in@Enumerator <<@Enumerator ===@Enumerator []@Enumerator add?@Enumerator add@Enumerator delete?@Enumerator delete@Enumerator dig@Enumerator except@Enumerator fetch@Enumerator fetch_values@Enumerator has_key?@Enumerator include?@Enumerator key?@Enumerator member?@Enumerator slice@Enumerator values_at@Enumerator",
      "Exception MatchData Object Regexp Struct" => "%case@Set %hash %in@Set <<@Set ===@Set [] add?@Set add@Set delete delete?@Set dig except fetch fetch_values has_key? include? key? member? slice values_at",
      "Hash" => "%case@Set %hash %in@Set &@Set +@Set -@Set <<@Set ===@Set [] []= ^@Set add?@Set add@Set all?@Set any?@Set delete delete?@Set difference@Set dig disjoint?@Set except fetch fetch_values grep@Set grep_v@Set group_by has_key? hash include? intersect?@Set intersection@Set invert key? member? merge@Set new none?@Set one?@Set replace@Set slice store subtract@Set sum@Set tally to_set transform_keys transform_keys! union@Set uniq uniq! values_at |@Set",
      "Proc" => "%case@Set %hash %in@Set <<@Set ===@Set [] []= add?@Set add@Set delete delete?@Set dig except fetch fetch_values has_key? include? key? member? slice store values_at",
      "Range" => "%case@Set %hash %in@Set &@Set +@Set -@Set <<@Set ===@Set [] []= ^@Set add?@Set add@Set any?@Set delete delete?@Set difference@Set dig disjoint?@Set except fetch fetch_values grep@Set grep_v@Set group_by has_key? hash include? intersect?@Set intersection@Set key? member? merge@Set new none?@Set one?@Set replace@Set slice store subtract@Set tally to_set union@Set uniq uniq! values_at |@Set",
      "Rational" => "%case@Rational %hash@Rational %in@Rational <<@Rational ===@Rational []@Rational add?@Rational add@Rational delete?@Rational delete@Rational dig@Rational except@Rational fetch@Rational fetch_values@Rational has_key?@Rational include?@Rational key?@Rational member?@Rational slice@Rational values_at@Rational",
      "Set" => "%case@Set %hash@Set %in@Set <<@Set ===@Set []@Set add?@Set add@Set delete?@Set delete@Set dig@Set divide@Set except@Set fetch@Set fetch_values@Set has_key?@Set include?@Set key?@Set member?@Set slice@Set values_at@Set",
      "Time" => "%case@Set %hash@Time %in@Set <<@Set ===@Set []@Time add?@Set add@Set delete?@Set delete@Time dig@Time except@Time fetch@Time fetch_values@Time has_key?@Time include?@Time key?@Time member?@Time slice@Time values_at@Time"
    },
    "include?" => {
      "Array Hash" => "pp"
    },
    "inspect" => {
      "Array Hash" => "% %interp String autoload? class_variable_defined? class_variable_get enum_for fetch fetch_values format full_message inject inspect instance_method instance_variable_defined? instance_variable_get message method_defined? new p print printf private_method_defined? protected_method_defined? public_constant public_instance_method public_method_defined? puts reduce respond_to? singleton_method_added to_enum to_s unicode_normalize unicode_normalized?",
      "Complex" => "%@Complex String@Complex autoload?@Complex class_variable_defined?@Complex class_variable_get@Complex enum_for@Complex fetch@Complex fetch_values@Complex format@Complex inject@Complex instance_method@Complex instance_variable_defined?@Complex instance_variable_get@Complex method_defined?@Complex new@Complex p@Complex pp@Complex print@Complex printf@Complex private_method_defined?@Complex protected_method_defined?@Complex public_constant@Complex public_instance_method@Complex public_method_defined?@Complex reduce@Complex respond_to?@Complex singleton_method_added@Complex to_enum@Complex",
      "Enumerator" => "%@Enumerator String@Enumerator autoload?@Enumerator class_variable_defined?@Enumerator class_variable_get@Enumerator enum_for@Enumerator fetch@Enumerator fetch_values@Enumerator format@Enumerator inject@Enumerator instance_method@Enumerator instance_variable_defined?@Enumerator instance_variable_get@Enumerator method_defined?@Enumerator new@Enumerator p@Enumerator pp@Enumerator print@Enumerator printf@Enumerator private_method_defined?@Enumerator protected_method_defined?@Enumerator public_constant@Enumerator public_instance_method@Enumerator public_method_defined?@Enumerator reduce@Enumerator respond_to?@Enumerator singleton_method_added@Enumerator to_enum@Enumerator",
      "Exception" => "% String autoload? class_variable_defined? class_variable_get enum_for fetch fetch_values format inject inspect instance_method instance_variable_defined? instance_variable_get method_defined? new p pp print printf private_method_defined? protected_method_defined? public_constant public_instance_method public_method_defined? reduce respond_to? singleton_method_added to_enum",
      "FalseClass" => "% %interp & * ** + - / < <= > >= String ^ autoload? ceildiv class_variable_defined? class_variable_get div divmod enum_for fdiv fetch fetch_values format full_message inject inspect instance_method instance_variable_defined? instance_variable_get message method_defined? modulo new p pow pp print printf private_method_defined? protected_method_defined? public_constant public_instance_method public_method_defined? puts quo reduce remainder respond_to? singleton_method_added to_enum to_s unicode_normalize unicode_normalized? |",
      "Float" => "% %interp & < <= > >= String ^ autoload? between? clamp class_variable_defined? class_variable_get enum_for fetch fetch_values format full_message inject inspect instance_method instance_variable_defined? instance_variable_get max@Enumerator message method_defined? min@Enumerator minmax@Enumerator minmax_by new p pp print printf private_method_defined? protected_method_defined? public_constant public_instance_method public_method_defined? puts reduce respond_to? singleton_method_added sort@Enumerator sort_by to_enum to_s unicode_normalize unicode_normalized? |",
      "Integer" => "% %interp * < <= > >= String []= []@Enumerator autoload? between? bytesplice clamp class_variable_defined? class_variable_get enum_for fetch fetch_values format full_message inject inspect instance_method instance_variable_defined? instance_variable_get join max max_by message method_defined? min min_by minmax new p pp print printf private_method_defined? protected_method_defined? public_constant public_instance_method public_method_defined? puts reduce respond_to? singleton_method_added slice@Enumerator sort sort! to_enum to_s unicode_normalize unicode_normalized?",
      "MatchData Struct" => "% String autoload? class_variable_defined? class_variable_get enum_for fetch fetch_values format inject instance_method instance_variable_defined? instance_variable_get method_defined? new p print printf private_method_defined? protected_method_defined? public_constant public_instance_method public_method_defined? reduce respond_to? singleton_method_added to_enum",
      "NilClass" => "% %interp & * ** + - / < <= > >= String ^ autoload? between? ceildiv class_variable_defined? class_variable_get div divmod downto enum_for fdiv fetch fetch_values format full_message inject inspect instance_method instance_variable_defined? instance_variable_get join max max_by message method_defined? min min_by minmax minmax_by modulo new p pow pp print printf private_method_defined? protected_method_defined? public_constant public_instance_method public_method_defined? puts quo reduce remainder respond_to? singleton_method_added sort sort_by step sum to_enum to_s unicode_normalize unicode_normalized? upto |",
      "Object Proc Regexp" => "% String autoload? class_variable_defined? class_variable_get enum_for fetch fetch_values format inject instance_method instance_variable_defined? instance_variable_get method_defined? new p pp print printf private_method_defined? protected_method_defined? public_constant public_instance_method public_method_defined? reduce respond_to? singleton_method_added to_enum",
      "Range" => "% %interp String []= autoload? bytesplice class_variable_defined? class_variable_get enum_for fetch fetch_values format full_message inject inspect instance_method instance_variable_defined? instance_variable_get message method_defined? new p print printf private_method_defined? protected_method_defined? public_constant public_instance_method public_method_defined? reduce respond_to? singleton_method_added to_enum to_s unicode_normalize unicode_normalized?",
      "Rational" => "%@Rational String@Rational autoload?@Rational class_variable_defined?@Rational class_variable_get@Rational enum_for@Rational fetch@Rational fetch_values@Rational format@Rational inject@Rational instance_method@Rational instance_variable_defined?@Rational instance_variable_get@Rational method_defined?@Rational new@Rational p@Rational pp@Rational print@Rational printf@Rational private_method_defined?@Rational protected_method_defined?@Rational public_constant@Rational public_instance_method@Rational public_method_defined?@Rational reduce@Rational respond_to?@Rational singleton_method_added@Rational to_enum@Rational",
      "Set" => "%@Set String@Set autoload?@Set class_variable_defined?@Set class_variable_get@Set enum_for@Set fetch@Set fetch_values@Set format@Set inject@Set instance_method@Set instance_variable_defined?@Set instance_variable_get@Set method_defined?@Set new@Set p@Set print@Set printf@Set private_method_defined?@Set protected_method_defined?@Set public_constant@Set public_instance_method@Set public_method_defined?@Set reduce@Set respond_to?@Set singleton_method_added@Set to_enum@Set",
      "String" => "% %interp Complex Float Integer Rational String autoload? class_variable_defined? class_variable_get coerce enum_for fetch fetch_values format full_message inject inspect instance_method instance_variable_defined? instance_variable_get message method_defined? new p pp print printf private_method_defined? protected_method_defined? public_constant public_instance_method public_method_defined? puts reduce respond_to? singleton_method_added sum to_enum to_s unicode_normalize unicode_normalized?",
      "Symbol" => "% %interp & * ** + - / < <= > >= String ^ autoload? ceildiv class_variable_defined? class_variable_get div divmod enum_for fdiv fetch fetch_values format full_message inject inspect instance_method instance_variable_defined? instance_variable_get max max_by message method_defined? min min_by minmax minmax_by modulo new p pow pp print printf private_method_defined? protected_method_defined? public_constant public_instance_method public_method_defined? puts quo reduce remainder respond_to? singleton_method_added sort sort! sort_by sort_by! sum to_enum to_s unicode_normalize unicode_normalized? |",
      "Time" => "%@Time String@Time autoload?@Time class_variable_defined?@Time class_variable_get@Time enum_for@Time fetch@Time fetch_values@Time format@Time inject@Time instance_method@Time instance_variable_defined?@Time instance_variable_get@Time method_defined?@Time new@Time p@Time pp@Time print@Time printf@Time private_method_defined?@Time protected_method_defined?@Time public_constant@Time public_instance_method@Time public_method_defined?@Time reduce@Time respond_to?@Time singleton_method_added@Time to_enum@Time",
      "TrueClass" => "% %interp & * ** + - / < <= > >= String ^ autoload? ceildiv class_variable_defined? class_variable_get div divmod enum_for fdiv fetch fetch_values format full_message inject inspect instance_method instance_variable_defined? instance_variable_get message method_defined? modulo new p pow pp print printf private_method_defined? protected_method_defined? public_constant public_instance_method public_method_defined? quo reduce remainder respond_to? singleton_method_added to_enum to_s unicode_normalize unicode_normalized? |"
    },
    "instance_variable_defined?" => {
      "String" => "pp"
    },
    "instance_variables" => {
      "Object" => "pp"
    },
    "integer?" => {
      "Float" => "count",
      "String" => "bsearch count"
    },
    "is_a?" => {
      "String" => "pp"
    },
    "key?" => {
      "Hash" => "%in pp"
    },
    "last" => {
      "Array" => "pp"
    },
    "length" => {
      "Array" => "%in pp",
      "String" => "pp"
    },
    "lines" => {
      "String" => "pp"
    },
    "map" => {
      "Array" => "pp"
    },
    "map!" => {
      "Array" => "fetch_values pp"
    },
    "match" => {
      "Regexp" => "match"
    },
    "match?" => {
      "Regexp String" => "pp"
    },
    "max" => {
      "Range" => "cover? minmax"
    },
    "message" => {
      "Exception" => "detailed_message full_message message"
    },
    "min" => {
      "Range" => "minmax"
    },
    "named_captures" => {
      "Regexp" => "pp"
    },
    "next" => {
      "Enumerator" => "zip"
    },
    "nil?" => {
      "NilClass String" => "pp"
    },
    "object_id" => {
      "Array Exception FalseClass Float Hash Integer MatchData Object Proc Range Regexp String Struct Symbol TrueClass" => "%safe",
      "Complex" => "%safe@Complex",
      "Enumerator" => "%safe@Enumerator",
      "Rational" => "%safe@Rational",
      "Set" => "%safe@Set",
      "Time" => "%safe@Time"
    },
    "pop" => {
      "Array" => "pp"
    },
    "push" => {
      "Array" => "pp"
    },
    "regexp" => {
      "MatchData" => "pp"
    },
    "reject" => {
      "Array" => "pp"
    },
    "reject!" => {
      "Array" => "pp"
    },
    "remainder" => {
      "Complex" => "remainder@Complex",
      "Float" => "remainder",
      "Rational" => "remainder@Rational"
    },
    "reverse_each" => {
      "Range" => "max"
    },
    "rewind" => {
      "Array Integer Range" => "rewind@Enumerator"
    },
    "round" => {
      "Integer" => "%@Time %interp@Time String@Time autoload?@Time class_variable_defined?@Time class_variable_get@Time enum_for@Time fetch@Time fetch_values@Time format@Time full_message@Time inject@Time inspect@Time instance_method@Time instance_variable_defined?@Time instance_variable_get@Time message@Time method_defined?@Time new@Time p@Time pp@Time print@Time printf@Time private_method_defined?@Time protected_method_defined?@Time public_constant@Time public_instance_method@Time public_method_defined?@Time puts@Time reduce@Time respond_to?@Time singleton_method_added@Time to_enum@Time to_s@Time unicode_normalize@Time unicode_normalized?@Time"
    },
    "scan" => {
      "String" => "unicode_normalized?"
    },
    "select" => {
      "Array" => "pp"
    },
    "select!" => {
      "Array" => "pp"
    },
    "set_backtrace" => {
      "Exception" => "! != !~ % %block_arg %dsplat %for %interp %range %rescue %splat & * ** + +@ - -@ / < << <= <=> == === =~ > >= >> Array Complex Float Hash Integer Rational String [] []= ^ __id__ abs2 abs@Complex abs@Rational add?@Set add@Set all? allbits? allocate ancestors angle any? anybits? append_as_bytes arg arity ascii_only? asctime@Time assoc at atan2 attached_object autoload? b backtrace backtrace_locations begin between? binding bsearch bsearch_index bytebegin byteend byteindex byteoffset byterindex bytes bytesize byteslice bytesplice capitalize capitalize! captures casecmp casecmp? casefold? catch cause cbrt ceil ceildiv center chars chomp chomp! chop chop! chr chunk chunk_while clamp class_variable_defined? class_variable_get class_variables classify@Set clear clone codepoints coerce collect collect! collect_concat combination compact compact! compare_by_identity compare_by_identity? compile concat conj@Complex conjugate@Complex const_defined? const_get const_missing const_source_location constants count cover? ctime@Time curry cycle day@Time deconstruct deconstruct_keys dedup default default= default_proc default_proc= delete delete! delete?@Set delete_at delete_if delete_prefix delete_prefix! delete_suffix delete_suffix! denominator detailed_message detect difference dig digits disjoint?@Set div divide@Set divmod downcase downcase! downto drop drop_while dst?@Time dump dup each each_byte each_char each_codepoint each_cons each_entry each_grapheme_cluster each_index each_key each_line each_pair each_slice each_value each_with_index each_with_object empty? encode encode! encoding end end_with? entries enum_for eql? equal? escape exception exclude_end? exp fdiv feed@Enumerator fetch fetch_values fill filter filter! filter_map find find_all find_index finite? first fixed_encoding? flat_map flatten flatten! floor force_encoding format friday?@Time full_message gcd gcdlcm getbyte getgm@Time getlocal@Time getutc@Time gmt?@Time gmt_offset@Time gmtime@Time gmtoff@Time grapheme_clusters grep grep_v group_by gsub gsub! has_key? has_value? hash hex hour@Time hypot i imag@Complex imaginary@Complex include? included_modules index infinite? inject insert inspect instance_method instance_methods instance_of? instance_variable_defined? instance_variable_get instance_variables intern intersect? intersection invert is_a? isdst@Time iso8601@Time itself join keep_if key key? keys kind_of? lambda? last lazy lcm length lines ljust localtime@Time log loop lstrip lstrip! magnitude@Complex magnitude@Rational map map! match match? match_length max max_by mday@Time member? members merge merge! message method_defined? methods min min_by minmax minmax_by modulo mon@Time monday?@Time month@Time name named_captures names nan? negative? new next next! next_float next_values@Enumerator nil? nobits? none? nonzero? nsec@Time numerator object_id oct offset one? options ord overlap? pack parameters partition peek@Enumerator peek_values@Enumerator permutation phase polar pop positive? post_match pow pp pre_match pred prev_float printf private_instance_methods private_method_defined? private_methods product proper_subset?@Set proper_superset?@Set protected_instance_methods protected_method_defined? protected_methods public_constant public_instance_method public_instance_methods public_method_defined? public_methods putc quo raise rand rassoc rationalize real?@Complex real@Complex rect rectangular reduce refinements regexp rehash reject reject! remainder repeated_combination repeated_permutation replace reset@Set respond_to? reverse reverse! reverse_each rewind@Enumerator rfind rindex rjust rotate rotate! round rpartition rstrip rstrip! ruby2_keywords sample saturday?@Time scan scrub scrub! sec@Time select select! set_backtrace setbyte shift sin singleton_class? singleton_method_added singleton_methods size slice slice! slice_after slice_before slice_when sort sort! sort_by sort_by! source source_location split sprintf sqrt squeeze squeeze! srand start_with? step store strftime@Time string strip strip! sub sub! subclasses subsec@Time subset?@Set subtract@Set succ succ! sum sunday?@Time superclass superset?@Set swapcase swapcase! take take_while tally tap throw thursday?@Time timeout to_a to_ary to_c to_enum to_f to_h to_hash to_i to_int to_proc to_r to_s to_set to_str to_sym tr tr! tr_s tr_s! transform_keys transform_keys! transform_values transform_values! transpose truncate try_convert tuesday?@Time tv_nsec@Time tv_sec@Time tv_usec@Time undefined_instance_methods undump unicode_normalize unicode_normalized? union uniq uniq! unpack unpack1 upcase upcase! update upto usec@Time utc?@Time utc@Time utc_offset@Time valid_encoding? value? values values_at wday@Time wednesday?@Time with_index@Enumerator with_object@Enumerator xmlschema@Time yday@Time year@Time zero?@Complex zero?@Rational zip zone@Time | ~"
    },
    "shift" => {
      "Array" => "pp to_set"
    },
    "size" => {
      "Array" => "each_cons each_slice pp",
      "Enumerator" => "each_cons@Enumerator each_slice@Enumerator",
      "Hash Object Struct" => "each_cons each_slice",
      "MatchData" => "pp",
      "Range" => "%for@Enumerator %rescue@Enumerator %splat@Enumerator &@Enumerator +@Enumerator -@Enumerator Array@Enumerator ^@Enumerator all?@Enumerator any?@Enumerator collect@Enumerator collect_concat@Enumerator compact@Enumerator count@Enumerator cycle@Enumerator detect@Enumerator difference@Enumerator disjoint?@Enumerator drop@Enumerator drop_while@Enumerator each@Enumerator each_cons each_entry@Enumerator each_slice each_with_index@Enumerator each_with_object@Enumerator entries@Enumerator filter@Enumerator filter_map@Enumerator find@Enumerator find_all@Enumerator find_index@Enumerator first@Enumerator flat_map@Enumerator grep@Enumerator grep_v@Enumerator group_by@Enumerator include?@Enumerator inject@Enumerator intersect?@Enumerator intersection@Enumerator map@Enumerator max@Enumerator max_by@Enumerator member?@Enumerator merge@Enumerator min@Enumerator min_by@Enumerator minmax@Enumerator minmax_by@Enumerator new@Enumerator next@Enumerator next_values@Enumerator none?@Enumerator one?@Enumerator partition@Enumerator peek@Enumerator peek_values@Enumerator reduce@Enumerator reject@Enumerator replace@Enumerator reverse_each@Enumerator select@Enumerator size@Enumerator sort@Enumerator sort_by@Enumerator subtract@Enumerator sum@Enumerator take@Enumerator take_while@Enumerator tally@Enumerator to_a@Enumerator to_h@Enumerator to_set@Enumerator union@Enumerator uniq@Enumerator with_index@Enumerator with_object@Enumerator zip@Enumerator |@Enumerator",
      "Set" => "each_cons@Set each_slice@Set"
    },
    "slice!" => {
      "Array" => "pp"
    },
    "sort" => {
      "Array" => "pp"
    },
    "sort!" => {
      "Array" => "pp"
    },
    "sort_by" => {
      "Array" => "sort_by!"
    },
    "split" => {
      "String" => "pp"
    },
    "start_with?" => {
      "String" => "pp"
    },
    "step" => {
      "Integer Range" => "each_with_index@Enumerator each_with_object@Enumerator with_index@Enumerator with_object@Enumerator"
    },
    "succ" => {
      "Float" => "%for %rescue %splat &@Set +@Set -@Set Array ^@Set all? any? collect collect_concat compact count cycle detect difference@Set disjoint?@Set drop drop_while each each_cons each_entry each_slice each_with_index each_with_object entries filter filter_map find find_all find_index first flat_map grep grep_v group_by inject intersect?@Set intersection@Set last map max max_by merge@Set min min_by minmax minmax_by new none? one? partition reduce reject replace@Set reverse_each select sort sort_by subtract@Set sum take take_while tally to_a to_set union@Set uniq zip |@Set",
      "Integer" => "times",
      "String" => "upto"
    },
    "to_a" => {
      "Complex" => "%rescue@Complex %splat@Complex Array@Complex",
      "Enumerator" => "%rescue@Enumerator %splat@Enumerator Array@Enumerator",
      "Exception FalseClass Float Hash Integer MatchData Object Proc Regexp String Struct Symbol TrueClass" => "%rescue %splat Array",
      "NilClass" => "Array",
      "Range" => "%rescue %splat Array last",
      "Rational" => "%rescue@Rational %splat@Rational Array@Rational",
      "Set" => "%rescue@Set %splat@Set Array@Set",
      "Time" => "%rescue@Time %splat@Time Array@Time"
    },
    "to_ary" => {
      "Complex" => "%@Complex %masgn@Complex %params@Complex %range@Complex &@Complex +@Complex -@Complex <=>@Complex Array@Complex []@Complex concat@Complex difference@Complex intersect?@Complex intersection@Complex new@Complex product@Complex puts@Complex replace@Complex tap@Complex then@Complex try_convert@Complex union@Complex yield_self@Complex zip@Complex |@Complex",
      "Enumerator" => "%@Enumerator %masgn@Enumerator %params@Enumerator %range@Enumerator &@Enumerator +@Enumerator -@Enumerator <=>@Enumerator Array@Enumerator []@Enumerator concat@Enumerator difference@Enumerator intersect?@Enumerator intersection@Enumerator new@Enumerator product@Enumerator puts@Enumerator replace@Enumerator tap@Enumerator then@Enumerator to_set@Enumerator try_convert@Enumerator union@Enumerator yield_self@Enumerator zip@Enumerator |@Enumerator",
      "Exception Regexp" => "% %masgn %params %range & + - <=> Array [] concat difference intersect? intersection new product puts replace tap then try_convert union yield_self zip |",
      "FalseClass" => "% %masgn %params %range & + - <=> Array [] concat difference each_value flatten intersect? intersection new product puts replace tap then transform_values transform_values! try_convert union yield_self zip |",
      "Float" => "% %masgn %params %range & * + - <=> Array [] []= all? any? assoc bsearch bsearch_index clamp collect collect! collect_concat concat count cycle delete delete_if detect difference drop_while each each_entry each_key fetch fetch_values filter filter! filter_map find find_all find_index flat_map flatten flatten! grep grep_v group_by index intersect? intersection join keep_if map map! max_by min_by minmax_by new none? one? partition product puts rassoc reject reject! replace reverse_each rfind rindex select select! sort_by sort_by! step sum take_while tap then to_h@Enumerator to_set transform_keys transform_keys! transpose try_convert union uniq uniq! yield_self zip |",
      "Hash" => "% %masgn %params %range & * + - <=> Array [] []= all? any? assoc bsearch bsearch_index clamp collect collect! collect_concat concat count cycle delete delete_if detect difference drop_while each each_entry each_value fetch fetch_values filter filter! filter_map find find_all find_index flat_map flatten flatten! grep_v group_by index intersect? intersection join keep_if map map! max max_by min min_by minmax minmax_by new none? one? partition product puts rassoc reject reject! replace reverse_each rfind rindex select select! sort_by sort_by! sum take_while tap then to_h to_set transform_values transform_values! transpose try_convert union uniq uniq! yield_self zip |",
      "Integer" => "% %masgn %params %range & * + - <=> Array [] []= all? any? assoc bsearch bsearch_index bytes clamp classify@Set codepoints collect collect! collect_concat concat count cycle deconstruct_keys delete delete_if detect difference divide@Set downto drop_while each each_byte each_codepoint each_entry each_index each_key each_value fetch fetch_values fill filter filter! filter_map find find_all find_index flat_map flatten flatten! grep grep_v group_by index intersect? intersection join keep_if map map! max_by min_by minmax_by new none? one? partition product puts rassoc reject reject! replace reverse_each rfind rindex select select! sort_by sort_by! step sum take_while tap then times to_h to_set transform_keys transform_keys! transform_values transform_values! transpose try_convert union uniq uniq! upto yield_self zip |",
      "MatchData" => "% %masgn %params %range & + - <=> Array [] concat difference intersect? intersection match new product puts replace tap then try_convert union yield_self zip |",
      "NilClass" => "% %masgn %params %range & * + - <=> Array [] []= all? any? assoc collect collect! collect_concat concat count cycle delete delete_if detect difference drop_while each each_entry each_key fetch fetch_values filter filter! filter_map find find_all find_index flat_map flatten flatten! grep grep_v group_by index intersect? intersection join keep_if map map! max max_by min min_by minmax minmax_by new none? one? partition product puts rassoc reject reject! replace reverse_each rfind rindex select select! sort sort_by sort_by! sum take_while tap then to_h to_set transform_keys transform_keys! transpose try_convert union uniq uniq! yield_self zip |",
      "Object Struct" => "% %masgn %params %range & + - <=> Array [] concat difference intersect? intersection new product puts replace tap then to_set try_convert union yield_self zip |",
      "Proc" => "% %masgn %params %range & + - <=> Array [] []= clamp concat difference intersect? intersection new product puts replace tap then try_convert union yield_self zip |",
      "Range" => "% %masgn %params %range & * + - <=> Array [] []= all? any? assoc bsearch bsearch_index clamp collect collect! collect_concat concat count cycle delete delete_if detect difference drop_while each each_entry fetch fetch_values filter filter! filter_map find find_all find_index flat_map flatten flatten! grep_v group_by index intersect? intersection join keep_if last map map! max max_by min_by minmax minmax_by new none? one? partition product puts rassoc reject reject! replace reverse_each rfind rindex select select! sort_by sort_by! sum take_while tap then to_set try_convert union uniq uniq! yield_self zip |",
      "Rational" => "%@Rational %masgn@Rational %params@Rational %range@Rational &@Rational +@Rational -@Rational <=>@Rational Array@Rational []@Rational concat@Rational difference@Rational intersect?@Rational intersection@Rational new@Rational product@Rational puts@Rational replace@Rational step@Rational tap@Rational then@Rational try_convert@Rational union@Rational yield_self@Rational zip@Rational |@Rational",
      "Set" => "%@Set %masgn@Set %params@Set %range@Set &@Set +@Set -@Set <=>@Set Array@Set []@Set concat@Set difference@Set intersect?@Set intersection@Set new@Set product@Set puts@Set replace@Set tap@Set then@Set to_set@Set try_convert@Set union@Set yield_self@Set zip@Set |@Set",
      "String" => "% %case %in %masgn %params %range & + - < <= <=> === > >= Array [] []= all? any? assoc between? bsearch bsearch_index chars clamp classify@Set collect collect! collect_concat concat count cover? cycle delete delete_if detect difference divide@Set drop_while each each_char each_entry each_grapheme_cluster each_key each_line fetch fetch_values filter filter! filter_map find find_all find_index flat_map flatten flatten! grapheme_clusters grep grep_v group_by gsub gsub! index intersect? intersection keep_if lines map map! max@Set max_by min@Set min_by minmax@Set minmax_by new none? one? partition pp product rassoc reject reject! replace reverse_each rfind rindex scan select select! sort@Set sort_by sort_by! split step sub sub! sum take_while tap then to_h to_set transform_keys transform_keys! transpose try_convert union uniq uniq! upto yield_self zip |",
      "Symbol" => "% %masgn %params %range & * + - <=> Array [] all? any? assoc collect collect! collect_concat concat count cycle delete_if detect difference drop_while each each_entry each_key each_value filter filter! filter_map find find_all find_index flat_map flatten flatten! grep_v group_by index intersect? intersection join keep_if map map! max_by min_by minmax_by new none? one? partition product puts rassoc reject reject! replace reverse_each rfind rindex select select! sort_by sort_by! sum take_while tap then to_h to_set transform_keys transform_keys! transform_values transform_values! transpose try_convert union uniq uniq! yield_self zip |",
      "Time" => "!=@Time %@Time %case@Time %in@Time %masgn@Time %params@Time %range@Time &@Time +@Time -@Time <=>@Time <=@Time <@Time ===@Time ==@Time >=@Time >@Time Array@Time []@Time all?@Time any?@Time between?@Time clamp@Time concat@Time count@Time delete@Time difference@Time find_index@Time grep@Time grep_v@Time has_value?@Time include?@Time index@Time intersect?@Time intersection@Time key@Time member?@Time new@Time none?@Time one?@Time product@Time puts@Time rassoc@Time replace@Time rindex@Time tap@Time then@Time try_convert@Time union@Time value?@Time yield_self@Time zip@Time |@Time",
      "TrueClass" => "% %masgn %params %range & * + - <=> Array [] all? any? assoc bsearch bsearch_index collect collect! collect_concat concat count cycle delete_if detect difference drop_while each each_entry filter filter! filter_map find find_all find_index flat_map flatten flatten! grep_v group_by index intersect? intersection join keep_if map map! max_by min_by minmax_by new none? one? partition product puts rassoc reject reject! replace reverse_each rfind rindex select select! sort_by sort_by! sum take_while tap then to_set transpose try_convert union uniq uniq! yield_self zip |"
    },
    "to_c" => {
      "Array Exception FalseClass Hash MatchData Object Proc Range Regexp Struct Symbol TrueClass" => "Complex",
      "Enumerator" => "Complex@Enumerator",
      "Set" => "Complex@Set",
      "Time" => "Complex@Time"
    },
    "to_enum" => {
      "Array Hash Object Range Struct" => "zip",
      "Enumerator" => "zip@Enumerator",
      "Set" => "zip@Set"
    },
    "to_f" => {
      "Array Hash Range" => "% Float coerce format printf step sum",
      "Complex" => "%@Complex Float@Complex atan2@Complex cbrt@Complex coerce@Complex exp@Complex fdiv@Complex format@Complex hypot@Complex log@Complex printf@Complex sin@Complex sum@Complex",
      "Enumerator" => "%@Enumerator Float@Enumerator coerce@Enumerator format@Enumerator printf@Enumerator sum@Enumerator",
      "Exception MatchData Object Proc Regexp Struct Symbol" => "% Float coerce format printf sum",
      "Integer" => "**@Complex abs@Complex angle@Complex arg@Complex atan2 cbrt exp hypot log magnitude@Complex phase@Complex polar@Complex pow@Complex rationalize@Complex sin sqrt",
      "Rational" => "**@Complex atan2@Rational cbrt@Rational exp@Rational hypot@Rational log@Rational sin@Rational sqrt@Rational",
      "Set" => "%@Set Float@Set coerce@Set format@Set printf@Set sum@Set",
      "Time" => "%@Time Float@Time coerce@Time format@Time printf@Time sum@Time"
    },
    "to_hash" => {
      "Array Float Proc Range String" => "%dsplat < <= > >= Hash [] gsub gsub! merge merge! replace sub sub! tally transform_keys transform_keys! try_convert update",
      "Complex" => "%dsplat@Complex <=@Complex <@Complex >=@Complex >@Complex Hash@Complex []@Complex merge!@Complex merge@Complex replace@Complex tally@Complex transform_keys!@Complex transform_keys@Complex try_convert@Complex update@Complex",
      "Enumerator" => "%dsplat@Enumerator <=@Enumerator <@Enumerator >=@Enumerator >@Enumerator Hash@Enumerator []@Enumerator merge!@Enumerator merge@Enumerator replace@Enumerator tally@Enumerator transform_keys!@Enumerator transform_keys@Enumerator try_convert@Enumerator update@Enumerator",
      "Exception FalseClass MatchData Object Regexp Struct Symbol TrueClass" => "%dsplat < <= > >= Hash [] merge merge! replace tally transform_keys transform_keys! try_convert update",
      "Integer" => "%dsplat < <= > >= Hash [] gsub gsub! max merge merge! min minmax replace sort sort! sub sub! tally transform_keys transform_keys! try_convert update",
      "NilClass" => "< <= > >= [] gsub gsub! merge merge! replace sub sub! tally transform_keys transform_keys! try_convert update",
      "Rational" => "%dsplat@Rational <=@Rational <@Rational >=@Rational >@Rational Hash@Rational []@Rational merge!@Rational merge@Rational replace@Rational tally@Rational transform_keys!@Rational transform_keys@Rational try_convert@Rational update@Rational",
      "Set" => "%dsplat@Set <=@Set <@Set >=@Set >@Set Hash@Set []@Set merge!@Set merge@Set replace@Set tally@Set transform_keys!@Set transform_keys@Set try_convert@Set update@Set",
      "Time" => "%dsplat@Time <=@Time <@Time >=@Time >@Time Hash@Time []@Time merge!@Time merge@Time replace@Time tally@Time transform_keys!@Time transform_keys@Time try_convert@Time update@Time"
    },
    "to_i" => {
      "Array Exception FalseClass Hash MatchData Object Proc Range Regexp Struct Symbol TrueClass" => "% Integer format printf",
      "Complex" => "%@Complex *@Complex <<@Complex >>@Complex Integer@Complex []@Complex allbits?@Complex anybits?@Complex at@Complex begin@Complex bytebegin@Complex byteend@Complex byteoffset@Complex byteslice@Complex ceil@Complex center@Complex combination@Complex curry@Complex delete_at@Complex dig@Complex digits@Complex drop@Complex each_cons@Complex each_slice@Complex end@Complex fetch@Complex fetch_values@Complex first@Complex flatten!@Complex flatten@Complex floor@Complex format@Complex getbyte@Complex insert@Complex inspect@Complex iso8601@Complex last@Complex ljust@Complex match@Complex match_length@Complex max@Complex min@Complex new@Complex nobits?@Complex offset@Complex pop@Complex printf@Complex putc@Complex rand@Complex repeated_combination@Complex rjust@Complex rotate!@Complex rotate@Complex round@Complex sample@Complex shift@Complex slice!@Complex slice@Complex sqrt@Complex srand@Complex sum@Complex take@Complex to_i@Complex to_int@Complex to_s@Complex truncate@Complex try_convert@Complex values_at@Complex xmlschema@Complex",
      "Enumerator" => "%@Enumerator Integer@Enumerator format@Enumerator printf@Enumerator",
      "Rational" => "%@Rational *@Rational <<@Rational >>@Rational Integer@Rational []@Rational allbits?@Rational anybits?@Rational at@Rational begin@Rational bytebegin@Rational byteend@Rational byteoffset@Rational byteslice@Rational ceil@Rational center@Rational combination@Rational curry@Rational delete_at@Rational dig@Rational digits@Rational drop@Rational each_cons@Rational each_slice@Rational end@Rational fetch@Rational fetch_values@Rational first@Rational flatten!@Rational flatten@Rational floor@Rational format@Rational getbyte@Rational insert@Rational inspect@Rational iso8601@Rational last@Rational ljust@Rational match@Rational match_length@Rational max@Rational min@Rational new@Rational nobits?@Rational offset@Rational pop@Rational printf@Rational putc@Rational rand@Rational repeated_combination@Rational rjust@Rational rotate!@Rational rotate@Rational round@Rational sample@Rational shift@Rational slice!@Rational slice@Rational sqrt@Rational srand@Rational sum@Rational take@Rational to_i@Rational to_int@Rational to_s@Rational truncate@Rational try_convert@Rational values_at@Rational xmlschema@Rational",
      "Set" => "%@Set Integer@Set format@Set printf@Set",
      "Time" => "%@Time Integer@Time format@Time printf@Time"
    },
    "to_proc" => {
      "Array Exception FalseClass Float Hash Integer MatchData Object Range Regexp String Struct TrueClass" => "%block_arg default_proc=",
      "Complex" => "%block_arg@Complex default_proc=@Complex",
      "Enumerator" => "%block_arg@Enumerator default_proc=@Enumerator",
      "Proc" => "default_proc=",
      "Rational" => "%block_arg@Rational default_proc=@Rational",
      "Set" => "%block_arg@Set default_proc=@Set",
      "Symbol" => "%block_arg default_proc= pp",
      "Time" => "%block_arg@Time default_proc=@Time"
    },
    "to_r" => {
      "Array" => "+@Time -@Time Rational at getlocal@Time localtime@Time sum@Time",
      "Complex" => "+@Complex -@Complex Rational@Complex at@Complex getlocal@Complex localtime@Complex",
      "Enumerator" => "+@Enumerator -@Enumerator Rational@Enumerator at@Enumerator getlocal@Enumerator localtime@Enumerator",
      "Exception FalseClass Hash MatchData Object Proc Range Regexp Struct Symbol TrueClass" => "+@Time -@Time Rational at getlocal@Time localtime@Time",
      "Float" => "+@Time -@Time at getlocal@Time localtime@Time sum@Enumerator",
      "Integer" => "%@Complex **@Complex +@Complex -@Complex /@Complex Rational@Complex at div@Complex divmod@Complex fdiv@Complex getlocal@Complex localtime@Complex modulo@Complex quo remainder@Complex round@Time to_r@Complex",
      "Set" => "+@Set -@Set Rational@Set at@Set getlocal@Set localtime@Set",
      "Time" => "Rational@Time at@Time getlocal@Time localtime@Time"
    },
    "to_s" => {
      "Array" => "% %interp String format full_message inspect message print printf unicode_normalize unicode_normalized?",
      "Complex" => "%@Complex %interp@Complex *@Complex +@Complex -@Complex <<@Complex >>@Complex Float@Complex Integer@Complex Rational@Complex String@Complex []@Complex allbits?@Complex anybits?@Complex at@Complex atan2@Complex begin@Complex bytebegin@Complex byteend@Complex byteoffset@Complex byteslice@Complex cbrt@Complex ceil@Complex center@Complex coerce@Complex combination@Complex curry@Complex delete_at@Complex dig@Complex digits@Complex drop@Complex each_cons@Complex each_slice@Complex end@Complex exp@Complex fdiv@Complex fetch@Complex fetch_values@Complex first@Complex flatten!@Complex flatten@Complex floor@Complex format@Complex full_message@Complex getbyte@Complex getlocal@Complex hypot@Complex insert@Complex inspect@Complex iso8601@Complex last@Complex ljust@Complex localtime@Complex log@Complex match@Complex match_length@Complex max@Complex message@Complex min@Complex new@Complex nobits?@Complex offset@Complex pop@Complex print@Complex printf@Complex putc@Complex puts@Complex rand@Complex rationalize@Complex repeated_combination@Complex rjust@Complex rotate!@Complex rotate@Complex round@Complex sample@Complex shift@Complex sin@Complex slice!@Complex slice@Complex sqrt@Complex srand@Complex sum@Complex take@Complex to_f@Complex to_i@Complex to_int@Complex to_r@Complex to_s@Complex truncate@Complex try_convert@Complex unicode_normalize@Complex unicode_normalized?@Complex values_at@Complex xmlschema@Complex",
      "Enumerator" => "%@Enumerator %interp@Enumerator String@Enumerator format@Enumerator full_message@Enumerator inspect@Enumerator message@Enumerator print@Enumerator printf@Enumerator puts@Enumerator unicode_normalize@Enumerator unicode_normalized?@Enumerator",
      "Exception" => "% %interp String autoload? class_variable_defined? class_variable_get detailed_message enum_for fetch fetch_values format full_message inject inspect instance_method instance_variable_defined? instance_variable_get message method_defined? new p pp print printf private_method_defined? protected_method_defined? public_constant public_instance_method public_method_defined? puts reduce respond_to? singleton_method_added to_enum unicode_normalize unicode_normalized?",
      "FalseClass MatchData Object Proc Regexp Struct" => "% %interp String format full_message inspect message print printf puts unicode_normalize unicode_normalized?",
      "Float" => "% %interp * String autoload?@Enumerator class_variable_defined?@Enumerator class_variable_get@Enumerator enum_for@Enumerator fdiv@Complex fetch@Enumerator fetch_values@Enumerator format full_message inject@Enumerator inspect instance_method@Enumerator instance_variable_defined?@Enumerator instance_variable_get@Enumerator join message method_defined?@Enumerator new@Enumerator p@Enumerator pp@Enumerator print printf private_method_defined?@Enumerator protected_method_defined?@Enumerator public_constant@Enumerator public_instance_method@Enumerator public_method_defined?@Enumerator puts reduce@Enumerator respond_to?@Enumerator singleton_method_added@Enumerator to_enum@Enumerator to_s unicode_normalize unicode_normalized?",
      "Hash TrueClass" => "% %interp * String format full_message inspect join message print printf puts unicode_normalize unicode_normalized?",
      "Integer" => "% %interp * +@Complex -@Complex <<@Complex >>@Complex Float@Complex Integer@Complex Rational@Complex String []@Complex []@Enumerator allbits?@Complex anybits?@Complex at@Complex atan2@Complex autoload?@Enumerator begin@Complex bytebegin@Complex byteend@Complex byteoffset@Complex byteslice@Complex cbrt@Complex ceil@Complex center@Complex class_variable_defined?@Enumerator class_variable_get@Enumerator coerce@Complex combination@Complex curry@Complex delete_at@Complex dig@Complex digits@Complex drop@Complex each_cons@Complex each_slice@Complex end@Complex enum_for@Enumerator exp@Complex fdiv@Complex fetch@Complex fetch@Enumerator fetch_values@Complex fetch_values@Enumerator first@Complex flatten!@Complex flatten@Complex floor@Complex format full_message getbyte@Complex getlocal@Complex gsub gsub! hypot@Complex inject@Enumerator insert@Complex inspect instance_method@Enumerator instance_variable_defined?@Enumerator instance_variable_get@Enumerator iso8601@Complex join last@Complex ljust@Complex localtime@Complex log@Complex match@Complex match_length@Complex max@Complex message method_defined?@Enumerator min@Complex new@Complex new@Enumerator nobits?@Complex offset@Complex p@Enumerator pop@Complex pp@Enumerator print printf private_method_defined?@Enumerator protected_method_defined?@Enumerator public_constant@Enumerator public_instance_method@Enumerator public_method_defined?@Enumerator putc@Complex puts rand@Complex rationalize@Complex reduce@Enumerator repeated_combination@Complex respond_to?@Enumerator rjust@Complex rotate!@Complex rotate@Complex round@Complex sample@Complex shift@Complex sin@Complex singleton_method_added@Enumerator slice!@Complex slice@Complex slice@Enumerator sqrt@Complex srand@Complex sub sub! sum@Complex take@Complex to_enum@Enumerator to_f@Complex to_i@Complex to_int@Complex to_r@Complex to_s truncate@Complex try_convert@Complex unicode_normalize unicode_normalized? values_at@Complex xmlschema@Complex",
      "NilClass" => "% %interp * String format gsub gsub! join print printf puts sub sub! unicode_normalize unicode_normalized?",
      "Range" => "% %interp * String autoload?@Enumerator class_variable_defined?@Enumerator class_variable_get@Enumerator enum_for@Enumerator fetch@Enumerator fetch_values@Enumerator format full_message inject@Enumerator inspect instance_method@Enumerator instance_variable_defined?@Enumerator instance_variable_get@Enumerator join message method_defined?@Enumerator new@Enumerator p@Enumerator pp@Enumerator print printf private_method_defined?@Enumerator protected_method_defined?@Enumerator public_constant@Enumerator public_instance_method@Enumerator public_method_defined?@Enumerator puts reduce@Enumerator respond_to?@Enumerator singleton_method_added@Enumerator to_enum@Enumerator unicode_normalize unicode_normalized?",
      "Rational" => "%@Rational %interp@Rational String@Rational fdiv@Complex format@Rational full_message@Rational inspect@Rational message@Rational print@Rational printf@Rational puts@Rational unicode_normalize@Rational unicode_normalized?@Rational",
      "Set" => "%@Set %interp@Set String@Set format@Set full_message@Set inspect@Set message@Set print@Set printf@Set puts@Set unicode_normalize@Set unicode_normalized?@Set",
      "String" => "pp",
      "Symbol" => "% %interp * String format full_message inspect join message pp print printf puts unicode_normalize unicode_normalized?",
      "Time" => "%@Time %interp@Time String@Time format@Time full_message@Time inspect@Time message@Time print@Time printf@Time puts@Time unicode_normalize@Time unicode_normalized?@Time"
    },
    "uniq!" => {
      "Array" => "pp"
    },
    "upcase" => {
      "String" => "pp"
    },
    "zero?" => {
      "Complex" => "nonzero?@Complex",
      "Float Integer" => "nonzero?",
      "Rational" => "nonzero?@Rational"
    },
    "|" => {
      "Complex" => "|@Complex",
      "Float" => "|",
      "Rational" => "|@Rational"
    }
  }.freeze
end
