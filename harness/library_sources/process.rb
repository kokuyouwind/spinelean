# 時計の番号・単位を動かすときに決める `Process.clock_gettime(id, unit)` などと、Signal の番号の表（docs/decisions/2026-12-29-file-streams.md）。
# Linux の CRuby 4.0.4 の値。1行に1つの文だけを書く。

def __sr_clock_next
  n = __sr_clock.shift
  __sr_out_of_model("more readings of the clock than the input has") if n.nil?
  n
end

def __sr_clock_as(n, unit)
  __sr_out_of_model("the unit of a clock that is an object of the program") unless unit.is_a?(NilClass) || unit.is_a?(FalseClass) || unit.is_a?(TrueClass) || unit.is_a?(Symbol) || unit.is_a?(String) || unit.is_a?(Integer) || unit.is_a?(Array) || unit.is_a?(Hash)
  return n / 1000000000.0 if unit.is_a?(NilClass) || unit == :float_second
  return n / 1000000.0 if unit == :float_millisecond
  return n / 1000.0 if unit == :float_microsecond
  return n.div(1000000000) if unit == :second
  return n.div(1000000) if unit == :millisecond
  return n.div(1000) if unit == :microsecond
  return n if unit == :nanosecond
  __sr_out_of_model("the unit :hertz of a clock") if unit == :hertz
  raise(ArgumentError, "unexpected unit: #{unit}")
end

def __sr_int_arg(x)
  return x if x.is_a?(Integer) && x >= -2147483648 && x <= 2147483647
  raise(TypeError, "no implicit conversion from nil to integer") if x.is_a?(NilClass)
  raise(TypeError, "no implicit conversion of true into Integer") if true == x
  raise(TypeError, "no implicit conversion of false into Integer") if false == x
  raise(TypeError, "no implicit conversion of #{x.class} into Integer") if x.is_a?(String) || x.is_a?(Symbol) || x.is_a?(Array) || x.is_a?(Hash)
  raise(RangeError, "float #{x.nan? ? "NaN" : x > 0.0 ? "Inf" : "-Inf"} out of range of integer") if x.is_a?(Float) && !x.finite?
  __sr_out_of_model("an integer argument of this kind") unless x.is_a?(Float) && x > -2147483648.0 && x < 2147483647.0
  x.to_i
end

def __sr_clock_id(id, name)
  if id.is_a?(Symbol)
    return 0 if id == :CLOCK_REALTIME
    return 1 if id == :CLOCK_MONOTONIC
    return 2 if id == :CLOCK_PROCESS_CPUTIME_ID
    return 3 if id == :CLOCK_THREAD_CPUTIME_ID
    __sr_out_of_model("a clock that is made from another clock") if id.to_s.include?("_BASED_")
    raise(Errno::EINVAL, "#{name}(#{id.inspect})")
  end
  i = __sr_int_arg(id)
  __sr_out_of_model("a clock that the system may not have") if i < 0 || i == 8 || i == 9
  raise(Errno::EINVAL, "#{name}(#{id.inspect})") if i == 10 || i > 11
  i
end

def __sr_clock_read(id, unit = nil)
  __sr_clock_id(id, "clock_gettime")
  # 単位が正しくなければ、時計を読む前に止まる
  __sr_clock_as(0, unit)
  __sr_clock_as(__sr_clock_next, unit)
end

def __sr_clock_step(id, unit = nil)
  __sr_clock_id(id, "clock_getres")
  # 単位が正しくなければ、時計を読む前に止まる
  __sr_clock_as(0, unit)
  __sr_clock_as(__sr_clock_next, unit)
end

def __sr_seconds
  n = __sr_clock_next
  n.div(1000000) + n.modulo(1000000) / 1000000.0
end

def __sr_process_times
  u = __sr_seconds
  s = __sr_seconds
  cu = __sr_seconds
  cs = __sr_seconds
  Process::Tms.new(u, s, cu, cs)
end

def __sr_process_id(n)
  __sr_out_of_model("the process number") if n.nil? || n < 1
  n
end

def __sr_parent_id
  __sr_clock_next
end

def __sr_signal_names
  { "EXIT" => 0, "HUP" => 1, "INT" => 2, "QUIT" => 3, "ILL" => 4, "TRAP" => 5, "ABRT" => 6, "IOT" => 6, "FPE" => 8, "KILL" => 9, "BUS" => 7, "SEGV" => 11, "SYS" => 31, "PIPE" => 13, "ALRM" => 14, "TERM" => 15, "URG" => 23, "STOP" => 19, "TSTP" => 20, "CONT" => 18, "CHLD" => 17, "CLD" => 17, "TTIN" => 21, "TTOU" => 22, "IO" => 29, "XCPU" => 24, "XFSZ" => 25, "VTALRM" => 26, "PROF" => 27, "WINCH" => 28, "USR1" => 10, "USR2" => 12, "PWR" => 30, "POLL" => 29 }
end

def __sr_signal_name(n)
  i = __sr_int_arg(n)
  s = __sr_signal_names.key(i)
  s.nil? ? nil : +"#{s}"
end
