# 下書き: 値が nil になりうる Integer の Hash で、nil になりうる既定値の fetch が C のコンパイルエラーになる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階17（2026-12-01）で Hash をランダム差分テストに足したところ、シード 41 の 33 番で
> Spinel の C コンパイルエラーが出た。手で縮めると、Hash の値の型と `fetch` の既定値の型がどちらも nil になりうる Integer のときに起きる。
> テスト: `tests/programs/hash_fetch_nilable_default.rb`（`# spinel-bug:`）。ランダム差分テストは `harness/fuzz.rb` の
> `explain_compile_error` が、`fetch` の既定値を `0` に置き換えるとコンパイルできるものをこのバグに分類する。
> 束: T6・優先度: A

---

## `Hash#fetch` with a nilable Integer default breaks the C build

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
x = (1 > 0 ? 7 : nil)
h = {1 => x}
puts(h.fetch(1, 5))
puts(h.fetch(3, 5))
puts(h.fetch(3, x))
# CRuby:  7, 5, 7
# Spinel: C compilation fails
#   error: incompatible type for argument 1 of 'sp_box_int'
#   note: expected 'sp_int' {aka 'long int'} but argument is of type 'sp_RbVal'
```

The hash becomes a poly hash because its values are nilable Integers. For `h.fetch(3, x)` the default is boxed
once and then passed to `sp_box_int` again:

```c
sp_RbVal _t5 = sp_box_oint(lv_x);
sp_RbVal _t3 = sp_box_int(_t5);
switch (_gcf.v[0].cls_id) { default: _t3 = sp_poly_fetch(_gcf.v[0], sp_box_int(_t4), 1, _t5); break; } _t3;
```

With an `Integer` default (`h.fetch(3, 5)`) the program compiles and prints the same as CRuby. The same error
appears when the result is assigned instead of printed (`y = h.fetch(3, x)`).

Expected: the same output as CRuby (the already boxed default should not be boxed again).
