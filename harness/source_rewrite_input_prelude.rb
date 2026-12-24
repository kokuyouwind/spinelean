# frozen_string_literal: true

# source_rewrite_check.rb が、書き換えた後の文面を CRuby で動かすときに読み込む。意味論では harness/ast.rb が定数に置く、
# 起動したときの標準入力の行と環境変数。対象外の印を通ったら、rescue されないように、そこで終える。
module Kernel
  private

  def __sr_stdin = ($__sr_stdin ||= STDIN.each_line.to_a)
  def __sr_env = ($__sr_env ||= ENV.to_h)

  def __sr_out_of_model(*)
    $stdout.flush
    $stderr.puts "source-rewrite-check: out of model"
    exit!(3)
  end
end

# Method の値の代わりに置くオブジェクト（harness/source_rewrite_methods.rb）の `==`・`hash` は、意味論では対象外で止まる
%w[Method__sr_object Unbound__sr_object].each do |name|
  c = Object.const_set(name, Class.new)
  %i[== eql? hash].each { |m| c.define_method(m) { |*| __sr_out_of_model("Method##{m}") } }
end
