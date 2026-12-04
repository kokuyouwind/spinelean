# harness/implicit_calls_probe.rb の補いの実験（make check では流さない。docs/decisions/2026-12-04-receiverless-calls.md）。
#
# プローブは「持っていない名前への問い合わせ」を respond_to_missing? と method_missing で見るので、メソッドの表を直接引く
# 問い合わせ（`&obj` の `to_proc` など）は見えない。ここでは、組み込みのクラスのどれかが持つメソッドの名前を全部、
# Object の private メソッドとして定義し、総当たりの中から実際に呼ばれたものを記録する。呼ばれたら NoMethodError を投げるので、
# 同じ操作の後ろの問い合わせは隠れる。見つけた名前を PROBE_SKIP のファイルに足して（その名前はここでは定義しなくなり、
# プローブの respond_to_missing? が記録して先へ進む）、新しい名前が出なくなるまで繰り返す。
#
#   : > build/probe-skip.txt
#   PROBE_PRELUDE=harness/implicit_calls_define.rb PROBE_SKIP=build/probe-skip.txt \
#     $CRUBY harness/implicit_calls_probe.rb $($CRUBY -e 'require "./harness/ast"; puts SpinelAst::RECEIVER_SENDS') | tee -a build/probe-found.txt
#   cut -f1 build/probe-found.txt | sort -u > build/probe-skip.txt   # これを、新しい名前が出なくなるまで繰り返す
#
# 2026-12-04（CRuby 4.0.4）は2回で止まり、プローブだけで見つかる 18 個のほかには何も出なかった。

skip = ENV["PROBE_SKIP"] && File.exist?(ENV["PROBE_SKIP"]) ? File.read(ENV["PROBE_SKIP"]).split : []
name_ok = /\A[a-z_][A-Za-z0-9_]*[?!]?\z/
cands = []
ObjectSpace.each_object(Module) { |m| cands.concat(m.instance_methods(false) + m.private_instance_methods(false)) }
have = (Object.instance_methods + Object.private_instance_methods).map(&:to_s)
cands = (cands.map(&:to_s).grep(name_ok) + %w[to_open to_regexp marshal_dump _dump exclude_end?]).uniq - have - skip
src = +"class Object\n  private\n"
cands.each { |n| src << "  def #{n}(*_a, &_b)\n    $probed[:\"#{n}\"] ||= $op if $op\n    raise NoMethodError, \"zz\"\n  end\n" }
src << "end\n"
eval(src) # rubocop:disable Security/Eval
