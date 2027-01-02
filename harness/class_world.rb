# frozen_string_literal: true

require_relative "world_reader"
require_relative "program_input"
require_relative "ast"

# いまの読み方（ast.rb と source_rewrite*.rb）で最後まで動かないプログラムを、クラスの表を使う読み方（world_reader.rb）で読み直す
# （docs/decisions/2027-01-01-class-world-reader.md）。
#
# 使うのは、いまの読み方で読めないか、意味論の対象外で止まるプログラムだけ。いま最後まで動くプログラムの読み方は変わらない。
module ClassWorld
  # 新しい読み方の AST。読めないものと、起動するときの引数があるものは nil。標準入力・時刻などを使うプログラムは、
  # 新しい読み方では読めないか対象外で止まるので、それらが渡されていても結果は変わらない。環境変数（ENV）と処理系の名前（RUBY_ENGINE など）は、値を入れる。
  # `file` は起動するときの名前（`require_relative` の先の `__FILE__` と `__LINE__` は、required_files.rb が値に直してある）
  def self.program(source, input = ProgramInput.new, file: nil)
    return unless input.args.empty?

    SpinelAst.with_input(WorldReader.program(source.dup.force_encoding("UTF-8"), file:), input)
  rescue WorldReader::Unsupported, SystemStackError
    nil
  end
end
