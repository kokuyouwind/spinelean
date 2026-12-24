# `require "json"` の JSON.generate・JSON.pretty_generate・JSON.parse を、spinelean の Ruby で書いたもの
# （docs/decisions/2026-12-23-library-rewrite.md）。JSON として読めない文字列と、文字にできない値は意味論の対象外。1行に1つの文だけを書く。
module JSON
  def self.__sr_string(s)
    __sr_out_of_model("JSON.generate of a String that is not valid UTF-8") unless s.valid_encoding?
    out = s.gsub("\\") { "\\\\" }.gsub("\"") { "\\\"" }
    return "\"" + out + "\"" if out.chars.all? { |c| c.ord >= 32 }
    out = out.gsub("\n") { "\\n" }.gsub("\r") { "\\r" }.gsub("\t") { "\\t" }.gsub("\f") { "\\f" }.gsub("\b") { "\\b" }
    "\"" + out.chars.map { |c| c.ord >= 32 ? c : format("\\u%04x", c.ord) }.join + "\""
  end
  def self.__sr_scalar(x)
    return "null" if x.nil?
    return x.to_s if x == true || x == false || x.is_a?(Integer)
    return __sr_string(x) if x.is_a?(String)
    return __sr_string(x.to_s) unless x.is_a?(Float)
    s = x.to_s
    __sr_out_of_model("JSON.generate of this Float") if x.nan? || x.infinite? || s.include?("e-")
    s.sub(".0e", "e")
  end
  def self.__sr_key(k) = __sr_string(k.is_a?(String) ? k : k.to_s)
  def self.__sr_generate(x, depth)
    __sr_out_of_model("JSON nested more than 100 levels") if depth > 100
    return "[" + x.map { |v| __sr_to_json(v, depth + 1) }.join(",") + "]" if x.is_a?(Array)
    return "{" + x.map { |k, v| __sr_key(k) + ":" + __sr_to_json(v, depth + 1) }.join(",") + "}" if x.is_a?(Hash)
    __sr_scalar(x)
  end
  def self.__sr_own(text)
    __sr_out_of_model("to_json that does not return a String") unless text.is_a?(String)
    text
  end
  def self.generate(x) = __sr_to_json(x, 1)
  def self.dump(x) = __sr_to_json(x, 1)
  def self.pretty_generate(x) = __sr_pretty(x, "", 1)
  def self.__sr_pretty(x, indent, depth)
    __sr_out_of_model("JSON nested more than 100 levels") if depth > 100
    return __sr_to_json(x, depth) unless x.is_a?(Array) || x.is_a?(Hash)
    return x.is_a?(Array) ? "[]" : "{}" if x.empty?
    inner = indent + "  "
    return "[\n" + x.map { |v| inner + __sr_pretty(v, inner, depth + 1) }.join(",\n") + "\n" + indent + "]" if x.is_a?(Array)
    "{\n" + x.map { |k, v| inner + __sr_key(k) + ": " + __sr_pretty(v, inner, depth + 1) }.join(",\n") + "\n" + indent + "}"
  end
  def self.parse(source, symbolize = false)
    __sr_out_of_model("JSON.parse of a value other than String") unless source.is_a?(String)
    chars = source.chars
    value, at = __sr_value(chars, __sr_space(chars, 0), symbolize, 1)
    __sr_bad unless __sr_space(chars, at) == chars.size
    value
  end
  def self.__sr_bad = __sr_out_of_model("JSON.parse of a text that is not plain JSON")
  def self.__sr_space(chars, at)
    at += 1 while at < chars.size && (chars[at] == " " || chars[at] == "\n" || chars[at] == "\t" || chars[at] == "\r")
    at
  end
  def self.__sr_value(chars, at, symbolize, depth)
    c = chars[at]
    case c
    when "{" then __sr_object(chars, at, symbolize, depth)
    when "[" then __sr_array(chars, at, symbolize, depth)
    when "\"" then __sr_parse_text(chars, at)
    when "t" then __sr_word(chars, at, "true", true)
    when "f" then __sr_word(chars, at, "false", false)
    when "n" then __sr_word(chars, at, "null", nil)
    else __sr_number(chars, at)
    end
  end
  def self.__sr_word(chars, at, word, value)
    __sr_bad unless chars[at, word.size].join == word
    [value, at + word.size]
  end
  def self.__sr_number(chars, at)
    from = at
    at += 1 while at < chars.size && "+-.0123456789eE".include?(chars[at])
    text = chars[from, at - from].join
    parts = text.delete_prefix("-").downcase.split("e", -1)
    mantissa = (parts[0] || "").split(".", -1)
    whole = mantissa[0] || ""
    __sr_bad unless __sr_digits?(whole) && (whole == "0" || !whole.start_with?("0"))
    return [text.to_i, at] if parts.size == 1 && mantissa.size == 1
    __sr_bad if parts.size > 2 || mantissa.size > 2
    __sr_bad if mantissa.size == 2 && !__sr_digits?(mantissa[1])
    __sr_bad if parts.size == 2 && !__sr_digits?(parts[1].start_with?("+") || parts[1].start_with?("-") ? parts[1][1, parts[1].size] : parts[1])
    [text.to_f, at]
  end
  def self.__sr_digits?(s) = s != "" && s.chars.all? { |c| "0123456789".include?(c) }
  def self.__sr_parse_text(chars, at)
    out = []
    at += 1
    while chars[at] != "\""
      c = chars[at]
      __sr_bad if c.nil? || c.ord < 32
      if c == "\\"
        at += 1
        c = chars[at]
        case c
        when "n" then out << "\n"
        when "t" then out << "\t"
        when "r" then out << "\r"
        when "b" then out << "\b"
        when "f" then out << "\f"
        when "\"", "\\", "/" then out << c
        when "u"
          code = __sr_hex(chars, at)
          at += 4
          __sr_out_of_model("JSON.parse of a \\u escape of a non-ASCII character") if code > 127
          out << code.chr
        else __sr_bad
        end
      else
        out << c
      end
      at += 1
    end
    [out.join, at + 1]
  end
  def self.__sr_hex(chars, at)
    text = (chars[at + 1, 4] || []).join
    __sr_bad unless text.size == 4 && text.chars.all? { |c| "0123456789abcdefABCDEF".include?(c) }
    text.to_i(16)
  end
  def self.__sr_array(chars, at, symbolize, depth)
    __sr_bad if depth > 100
    out = []
    at = __sr_space(chars, at + 1)
    return [out, at + 1] if chars[at] == "]"
    while true
      value, at = __sr_value(chars, at, symbolize, depth + 1)
      out << value
      at = __sr_space(chars, at)
      return [out, at + 1] if chars[at] == "]"
      __sr_bad unless chars[at] == ","
      at = __sr_space(chars, at + 1)
    end
  end
  def self.__sr_object(chars, at, symbolize, depth)
    __sr_bad if depth > 100
    out = {}
    at = __sr_space(chars, at + 1)
    return [out, at + 1] if chars[at] == "}"
    while true
      __sr_bad unless chars[at] == "\""
      key, at = __sr_parse_text(chars, at)
      at = __sr_space(chars, at)
      __sr_bad unless chars[at] == ":"
      value, at = __sr_value(chars, __sr_space(chars, at + 1), symbolize, depth + 1)
      out[symbolize ? key.to_sym : key] = value
      at = __sr_space(chars, at)
      return [out, at + 1] if chars[at] == "}"
      __sr_bad unless chars[at] == ","
      at = __sr_space(chars, at + 1)
    end
  end
end
