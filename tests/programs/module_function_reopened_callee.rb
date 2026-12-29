# 開き直したクラスの関数を呼ぶ module_function の写しと、まとめて渡す public_send（docs/decisions/2026-12-30-hook-and-body-stops.md）。
# 形は Spinel の test/（コミット 3e1072e301、MIT） の module_function_copy_body_calls_redefined.rb・send_splat_runtime_length_into_builtin_optional_args.rb から
class K
  def self.v = 1
end
module U
  module_function
  def b = K.v
end
p U.b
def K.v = 2
p U.b

# 見えないメソッドに、まとめた引数を渡す
class Foo
  def first(n = 1) = [:f, n]
  private :first
end
def pub(o, *a) = o.public_send(:first, *a)
begin
  pub(Foo.new, 2)
rescue NoMethodError => e
  puts e.message
end
p pub([1, 2, 3], 2)
