# 自作の instance_exec を、文字列の名前の send で呼ぶ（docs/decisions/2026-12-27-runtime-calls.md）。
class A
  def instance_exec = :own
end
p A.new.send("instance_exec") { :builtin }
