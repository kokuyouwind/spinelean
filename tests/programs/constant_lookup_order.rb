# 再び include したモジュールの並びと、まだないクラスへの const_get・const_defined?（docs/decisions/2026-12-27-constant-lookups.md）
# 再び include したモジュールは、上のクラスとの並びを変えない
module Deep
  LEVEL = 1
  ONLY = 4
end
class Upper
  include Deep
  LEVEL = 3
end
class Lower < Upper
  include Deep
end
p Lower.const_get(:LEVEL), Lower.const_get("ONLY")

# まだないクラスに聞くと、受け手で NameError になる
begin
  p Later.const_defined?(:String)
rescue NameError => e
  puts e.message
end
class Later
end
p Later.const_defined?(:String), Object.const_defined?(:NIL)
