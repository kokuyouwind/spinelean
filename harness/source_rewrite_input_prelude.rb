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
