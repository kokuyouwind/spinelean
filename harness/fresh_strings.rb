# frozen_string_literal: true

# 計算で作った文字列を、値がしまわれる位置で書き換えできる String にする（docs/decisions/2026-12-07-fresh-strings.md）。
#
# 式展開 `"a#{b}"` と、片方の辺が文字列の `+`・`*`（`name + "="`・`"-" * 3`）、`format` の結果は、いつも新しい String で、
# ほかのどこからも指されていない。意味論は書き換えのない値 `.str` を書き換えさせないので、そのままでは `line = name + "="; line << "x"`
# が意味論の対象外になる。そこで、こうした式が値をしまう位置（代入・引数・配列の要素など）にあるとき、
# リテラルに書いた `+"..."` と同じ内部のメソッド `%str_new`（同じ中身の新しい書き換えできる String）で包む。
#
# 包んでよい理由: 包む式の値は、成功すればいつも `.str` で、ほかから指されていない新しい String なので、
# 複製を作っても Ruby のプログラムからは区別できない（`+`・`*` は意味論ではユーザーのメソッドを呼ばない。
# 片方が文字列のリテラルなら、成功したときの値は String だけ）。
# 包まない位置（puts・p の引数、式展開の部分、二項演算の辺、条件など）は、値をすぐ読んで捨てるので、書き換えは見えない。
# メソッドの戻り値とブロックの値も包まない（`to_s`・`show` のような文字列を返すメソッドの仕様を、ヒープを使わずに書けるように。
# また意味論の sort・uniq などはまだ書き換えできる String を受け付けない）。包まない値は書き換えのない `.str` のままなので、
# それを書き換えるプログラムは、これまでどおり意味論の対象外になる。
module FreshStrings
  module_function

  # レシーバを書き換える String のメソッド。レシーバの位置の計算した文字列（`"k#{x}" << y`）も包む
  MUTATORS = %w[<< concat prepend replace clear insert upcase! downcase!].freeze
  # 引数をしまう組み込みのメソッド（Array の push・unshift・append）。`<<` は String では引数を読むだけなので包まない
  # （包むと、ループで `s << "#{x}"` と足すたびにヒープが伸びる。Array#<< でしまった計算した文字列は書き換えのない `.str` のまま）
  STORING = %w[push unshift append].freeze

  # program: ast.rb の JSON（Hash と Array の木）。user_methods: このファイルで定義したメソッドの名前
  def mark(program, user_methods)
    # String を書き換えるメソッドの呼び出しがなければ、どの String の同一性も見えないので包まない
    # （包むとヒープが伸び、ループで計算した文字列を作るプログラムが遅くなる）
    return program unless mutates?(program)

    @user = user_methods
    begin
      walk(program)
    rescue SystemStackError
      # bootstraptest には数千段に入れ子の式がある。読めないものとして知らせる
      raise SpinelAst::Unsupported, "an expression nested too deeply to read computed strings"
    end
  end

  # 入れ子の深い AST でもスタックを使わないように、手で積んで調べる
  def mutates?(root)
    stack = [root]
    until stack.empty?
      n = stack.pop
      case n
      when Array then stack.concat(n)
      when Hash
        return true if n[:t] == "send" && MUTATORS.include?(n[:name])

        stack.concat(n.values)
      end
    end
    false
  end

  # 成功すればいつも新しい String になる式
  def producer?(n)
    return false unless n.is_a?(Hash)

    case n[:t]
    when "interp" then true
    when "binop" then %w[+ *].include?(n[:op]) && (stringish?(n[:lhs]) || stringish?(n[:rhs]))
    when "send" then n[:name] == "%format"
    else false
    end
  end

  def stringish?(n) = n.is_a?(Hash) && (n[:t] == "str" || producer?(n) || (n[:t] == "send" && n[:name] == "%str_new"))

  def wrap(n) = producer?(n) ? { t: "send", recv: n, name: "%str_new", args: [] } : n

  def walk(n)
    return n.map { walk(_1) } if n.is_a?(Array)
    return n unless n.is_a?(Hash)

    n = n.transform_values { walk(_1) }
    case n[:t]
    when "assign", "ivar_set" then n.merge(value: wrap(n[:value]))
    when "yield", "call", "new", "call_proc", "call_block" then n.merge(args: n[:args].map { wrap(_1) })
    when "array" then n.merge(elems: n[:elems].map { wrap(_1) })
    # Hash のリテラルの要素は [既定値, キー, 値, キー, 値, ...]。値だけを包む
    when "hash" then n.merge(elems: n[:elems].each_with_index.map { |e, i| i >= 2 && i.even? ? wrap(e) : e })
    when "send", "send_block", "send_proc" then send_node(n)
    else n
    end
  end

  def send_node(n)
    args = n[:args]
    args =
      if n[:name] == "[]=" then args[0..-2] + [wrap(args[-1])]
      elsif STORING.include?(n[:name]) || @user.include?(n[:name]) then args.map { wrap(_1) }
      else args
      end
    n = n.merge(args:)
    MUTATORS.include?(n[:name]) ? n.merge(recv: wrap(n[:recv])) : n
  end
end
