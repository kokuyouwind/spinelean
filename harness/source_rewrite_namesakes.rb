# frozen_string_literal: true

# ライブラリや Thread のクラスと同じ名前の、入れ子のクラスがあるファイル（docs/decisions/2026-12-28-namespace-stops.md）
require_relative "source_rewrite_libraries"
require_relative "source_rewrite_sync"

module SourceRewrite
  # 入れ子のクラスが外に出て、ライブラリや Thread のクラスと同じ名前でなくなったときだけ、もう一度使う段。ほかの書き換えが足した文面は、
  # はじめの段が断る語（`clock_gettime` など）を隠すので、名前の重なりで止まっていたファイルに限る
  module AfterNamesakes
    SHADOWED = /#{PREFIX}(?:OpenStruct|StringScanner|JSON|Date|DateTime|Monitor|MonitorMixin|Mutex|Queue|SizedQueue|ConditionVariable)\z/

    private

    def plan
      super if @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |c| c.name.match?(SHADOWED) && !c.name.start_with?("Thread#{PREFIX}") } && !@src.match?(/__sr_clock|Time__sr/n)
    end
  end

  class NestedLibraryPass < LibraryPass
    prepend AfterNamesakes
  end

  class NestedSyncPass < SyncPass
    prepend AfterNamesakes
  end
end
