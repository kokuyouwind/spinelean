# 段階276: Spinel の Integer#ceildiv・bit_length・digits の実証

docs/decisions/2026-12-15-int-digits-open.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`ceildiv_send`**・**`ceildiv_send_builtin`** | `x.ceildiv_r(y)`（0 でない y）は `-((-x).fdiv y)` を返し、組み込みの `x.ceildiv(y)` と同じ（tests/programs/int_digits_open.rb） |
| **`ceildiv_send_spec`** | 正の y で、結果 q は `(q - 1)·y < x ≤ q·y` |
| **`ceildiv_send_zero`**・**`ceildiv_send_type_error`** | 0 で割ると ZeroDivisionError、Integer でない引数は TypeError |
| **`bit_length_send`**・**`bit_length_send_builtin`** | `x.bit_length_r` は組み込みの `x.bit_length` と同じ `intBitLength x` |
| **`bit_length_send_bounds`** | 正の x で、結果 r は `2^(r-1) ≤ x < 2^r` |
| **`digits_send`**・**`digits_send_zero`** | 0 以上の x と 2 以上の B で、`x.digits(B)` は新しい配列 `digitsOf B x`（0 なら `[0]`） |
| **`digitsOf_lt`**・**`digitsOf_value`** | 各桁は B 未満で、`d₀ + B·(d₁ + B·(…))` が元の数 |
| **`digits_send_domain_error`** | 負の x は Math::DomainError「out of domain」 |

補題: `fdiv_neg_right`、`natBitLength_shift`・`intBitLength_shift`・`intBitLength_small`・`intBitLength_le`・`intBitLength_neg`、
while と if の段の `bit_loop`・`ifShift_run`・`dig_loop`（いずれも `Specs/IntDigitsOpen.lean`）。

## 主張の変更

凍結した定理の主張・既存の補題の主張は変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/int_digits_open.rb`（CRuby・Spinel・意味論で一致）。

## 信頼する基盤

`harness/ast.rb` が `raise Math::DomainError, m` と `rescue Math::DomainError` を読む分だけ増えた（`exc_const_path`。
意味論の例外クラスの名前の文字列 `"Math::DomainError"` にするだけ）。
