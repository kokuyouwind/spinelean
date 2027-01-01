# frozen_string_literal: true

require_relative "world_reader"
require_relative "program_input"

# いまの読み方（ast.rb と source_rewrite*.rb）で最後まで動かないプログラムを、クラスの表を使う読み方（world_reader.rb）で読み直す
# （docs/decisions/2027-01-01-class-world-reader.md）。
#
# 使うのは、いまの読み方で読めないか、意味論の対象外で止まるプログラムだけ。いま最後まで動くプログラムの読み方は変わらない。
module ClassWorld
  # 新しい読み方の AST。読めないものと、起動するときの入力があるものは nil
  def self.program(source, input = ProgramInput.new)
    return unless input == ProgramInput.new || input.none?

    WorldReader.program(source.dup.force_encoding("UTF-8"))
  rescue WorldReader::Unsupported, SystemStackError
    nil
  end
end
