# Spinel の Integer#ceildiv・bit_length・digits の実証（2026-12-15）

docs/roadmap.md の実証の候補のうち、Spinel の `builtins/integer.rb`（2026.10.25、2814693f6）が Ruby で書いている
`Integer#ceildiv`・`bit_length`・`digits` を、`Integer#gcd`・`lcm`（`tests/programs/int_gcd_open.rb`）と同じく
`class Integer` を開く形のまま写して証明した。Integer だけの題材なので、並行で広げている Float・Range・Symbol・String とはぶつからない。

## 写し方

- `bit_length`・`ceildiv` は意味論が組み込みとして扱う名前（`intSendMore`）で、`harness/ast.rb` は定義し直す形を断る。
  意味論の根っこ（`dispatchO` の Integer の枝）を変えるより、名前を `bit_length_r`・`ceildiv_r` に変えて写し、
  「組み込みの `bit_length`・`ceildiv` と同じ結果」を定理にした（`Integer#times` の実証と同じ考え）
- `digits` は意味論の組み込みでも表のメソッド（`enumMethod`）なので、`class Integer` の `def digits` がそのまま上書きする
- `digits` の Float の基数を `to_int` で切り捨てる行と、TypeError のメッセージに基数のクラス名を入れるところは外した
  （`base.class` と Float の `to_int` の組み合わせは今回の範囲の外。メッセージは固定した TypeError にした）
- `ceildiv` は Integer の引数の枝だけを残した（Float・Rational の枝は外し、ほかは TypeError のまま）

## `raise Math::DomainError` と `rescue Math::DomainError`

意味論は例外クラスの名前 `Math::DomainError` を前から持っていた（`excParent`、組み込みの `digits`）が、`harness/ast.rb` は
`raise`・`rescue` に `A::B` の形の定数を書けなかった。`exc_const_path` で、外側がこのファイルで定義したモジュール・クラス・定数でない
`Math::DomainError` だけを読むようにした（`EXC_CLASSES` にある `A::B` の形の名前だけ）。

## 示したこと（`lean/SpinelSem/Specs/IntDigitsOpen.lean`）

- `ceildiv_r`: 0 でない y で `-((-x).fdiv y)` を返し、組み込みの `ceildiv` と同じ。正の y なら `(q - 1)·y < x ≤ q·y`。
  0 では ZeroDivisionError、Integer でない引数では TypeError
- `bit_length_r`: 組み込みの `bit_length` と同じ `intBitLength x`。正の x なら `2^(r-1) ≤ x < 2^r`
- `digits`: 0 以上の x と 2 以上の基数 B で、新しい配列（下の桁から）を返す。各桁は B 未満で、桁から元の数に戻る。
  0 は `[0]`、負の x は Math::DomainError

組み込みの `digits` の本体（`intDigitsE`）との一致は示していない（表のメソッドどうしの比較になり、得るものが小さい）。
