# gem の公開を GitHub Actions から行う

docs/decisions/2026-12-20-gem-publish-actions.md

## 主張の変更

変えていない。

## 信頼する基盤

gem を RubyGems に出す経路が、ユーザーの手元から、公開リポジトリのタグの push で動く GitHub Actions（Trusted Publishing）に加わった。
gem には Lean の意味論は入らないので、証明の信頼には関わらない。
