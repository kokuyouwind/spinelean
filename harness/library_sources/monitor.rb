# `require "monitor"` の Monitor を、spinelean の Ruby で書いたもの（docs/decisions/2026-12-23-library-rewrite.md）。
# 意味論にはスレッドが1つしかないので、入った回数だけを数える。1行に1つの文だけを書く。
class Monitor
  def __sr_library = nil
  def initialize
    @count = 0
  end
  def enter
    @count += 1
    nil
  end
  def exit
    raise(ThreadError, "current thread not owner") if @count == 0
    @count -= 1
    nil
  end
  def try_enter
    @count += 1
    true
  end
  def synchronize
    @count += 1
    begin
      yield
    ensure
      @count -= 1
    end
  end
  def mon_enter = enter
  def mon_exit = self.exit
  def mon_try_enter = try_enter
  def try_mon_enter = try_enter
  def mon_synchronize
    @count += 1
    begin
      yield
    ensure
      @count -= 1
    end
  end
  def mon_locked? = @count > 0
  def mon_owned? = @count > 0
  def mon_check_owner
    raise(ThreadError, "current thread not owner") if @count == 0
    nil
  end
end
