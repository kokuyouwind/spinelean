# 差分テストの道具の名前と、読むプログラムの名前を分ける

決定の記録は [2026-12-26-harness-names.md](../../decisions/2026-12-26-harness-names.md)。

## 補題と定理

なし。乱数の部品を変えたので、それを含む `FromRuby/RandomDeal.lean`・`FromRuby/NewestBackup.lean` を作り直した。`Specs/` の証明はそのまま通る。

## 主張の変更

なし。

## 意味論の範囲

- `Eval.lean` は変えていない
- トップレベルの `def self.run` と、下のクラスだけが定義する `run` を上のクラスから呼ぶ形が読める。前は、道具の側の `run` と取り違えて読めなかった
- 直した誤り: Spinel モードで、64ビットに収まらない Float を種にした `Random.new`・`srand` が、いつも RangeError になっていた。Spinel は種の型の
  決まり方で変わるので、対象外で止める

テストは own_run_function.rb、own_run_method.rb。

## 信頼する基盤

- `harness/library_sources/random.rb`: 種の Float を整数にできないとき（Spinel モードだけ）は対象外で止める
- 読む側は、組み込みのメソッドかどうかを、動いている CRuby の Object に尋ねる。`harness/runners.rb` のトップレベルの def の名前は、組み込みの名前に見える
