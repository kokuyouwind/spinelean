# ブロック・proc の外へ抜ける break・return でも、途中の呼び出しの変数を戻す（2026-12-07）

## 背景

`make coverage` で、Spinel のテスト `test/inlined_setjmp_string_alias.rb` だけが意味論と食い違った。
ブロックつきで呼んだメソッドの `ensure` の中で変数を読む形で、ブロックの `break` が途中のメソッドを1つ以上またいで抜けると、
意味論は途中のメソッドの `ensure` を、そのメソッドではなく外のメソッドの変数で実行していた。

```ruby
def guard(x)
  begin; x = x + 1; yield; 0; ensure; puts x; end   # CRuby は guard の x を出す
end
def outer(x)
  begin; x = x * 10; guard(x + 5) { yield }; 0; ensure; puts x; end
end
outer(1) { break 7 }   # CRuby・Spinel: 16, 10。直す前の意味論: 10, 10
```

原因は、呼び出しやブロックを抜けるときに変数を戻す `excFix` が例外（`.exc`）だけを見ていたこと。ブロックの `break`・`return` は
`yieldBlkO` で `brkOut`・`retOut` になって外へ伝わるが、`brkOut` は `yield` したその場所でしか変数を戻さず、`retOut` はどこでも戻さなかった。
そのため、外のブロックの `break` が途中の `yield` を抜けるとき、状態の変数は外のメソッドのままで、途中のメソッドの `ensure` がそれを読んだ。
`frames`（ブロックを渡した呼び出し元の変数の積み）も積んだまま残っていた。`return` で抜ける形と、proc の `return`・`break`
（`retHome`・`retProc`・`brkProc`）が `p.call` を抜ける形も同じ誤りだった。

## 決めたこと

- `excFix` は、例外に加えて、ブロック・proc の外へ抜ける `brkOut`・`retOut`・`brkProc`・`retProc`・`retHome` でも状態を戻す。
  Ruby では、これらはどれも途中の呼び出しを巻き戻しながら外へ伝わり、途中の `ensure` はそれぞれの呼び出しの中で動く。
  その場で受け止める `next`・`break`・`return`・`retry` と、fuel 切れ・意味論の対象外は今までどおり戻さない
- `yieldBlkO` は、本体の `break` を `brkOut` にするときに自分では変数を戻さず、外側の `excO` に戻させる（2回戻さないため）。
  本体から伝わってきた外のブロックの `brkOut` と、`retOut` も同じ `excO` が戻す
- `callBlockO` は、受け止めない `brkOut`・`retOut` で抜けるときも、例外と同じに積んだ呼び出し元の変数を戻す（`popFrameSt`）。
  受け止める `retOut`（`.ret v` にして、ブロックを書いたメソッドから戻す）も積んだ分を戻してから伝える

凍結した主張（`DenoteCorrect` など）は変えていない。評価器と翻訳の一致の証明は、評価器の定義の変更に合わせて直した。

## テスト

- `tests/programs/ensure_unwind_break.rb`: ブロックの `break`・`return` が途中のメソッドを1つ・2つまたいで抜けるとき、
  組み込みの `each` のブロックの `ensure`、ブロックが書き換えた呼び出し元の変数
- `tests/programs/ensure_unwind_proc.rb`: proc の `return`、lambda の `return`、`&b` で受けたブロックの `break` が `p.call` を抜けるとき
