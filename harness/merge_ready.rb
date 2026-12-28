#!/usr/bin/env ruby
# frozen_string_literal: true

# PR をマージする直前に流し、読み落としがあれば理由を出して止める（docs/decisions/2026-12-28-merge-ready.md）。GitHub には何も書かない。
#
#   ruby harness/merge_ready.rb 123
#   ruby harness/merge_ready.rb 123 --accept 'hold:456=Only waited for local-ci, which has passed'
#
# 止まるのは次のどれか。止まる理由には名前（キー）が付く。
#   thread:<番号>      解決済みになっていない、行への指摘
#   review:<番号>      レビューの本文だけに書かれた指摘（スレッドがないので、解決済みにできない）
#   coderabbit:<SHA>   CodeRabbit が先頭のコミットをレビュー中か、まだ始めていない
#   hold:<番号>        オーナーのアカウントの定期レビューの、最新の判定が「マージする」でない
# 確かめたうえで通すときは --accept 'キー=理由' を付ける（キーはコンマで並べられる）。キーは指摘や判定の1つずつを指すので、
# 後から付いた別の指摘や判定までは通さない。
# 通ったら、理由を書いたマージのメッセージを build/merge-ready/ に置き、いま確かめた先頭のコミットだけをマージする命令を出す。
#
# いくつかの PR をまとめたときに元の PR で付けた理由は、まとめた PR のメッセージには入らない。まとめた PR の説明に書く。
# 枠の上限・休止・ファイル数の上限で CodeRabbit が見なかったときは止めず、「未レビュー」と出す。

require "cgi/escape"
require "digest"
require "fileutils"
require "json"
require "open3"
Encoding.default_external = Encoding::UTF_8

module MergeReady
  CODERABBIT = "coderabbitai[bot]"
  LAYOUT = "<!-- actionable-findings-layout:v1 -->"
  # 判定を書いたコメントの書き出し。「定期レビューの保留の理由は済ませました」のような、スレッドからの返事は除く
  VERDICT = /\A\s*(?:定期レビュー(?!の)|訂正|保留(?!の)|マージしません|マージ不可)/
  PASS = /通過|合格|マージ(?:します|可(?!否))/
  HOLD = /保留|マージしません|マージ不可/
  # GitHub から読んだもの。pr のほかは配列
  Facts = Data.define(:pr, :runs, :threads, :comments, :reviews, :posts)
  Stop = Data.define(:key, :text)

  module_function

  def stops(facts) = [*thread_stops(facts), *body_stops(facts), *coderabbit_stop(facts), *verdict_stop(facts)]

  def thread_stops(facts)
    bodies = facts.comments.to_h { [_1["id"], _1["body"]] }
    facts.threads.reject { _1["resolved"] }.map do |t|
      id = t["comment_ids"].first
      title = bodies[id].to_s.scan(/^\*\*(.+)\*\*$/).flatten.map { plain(_1) }.last || plain(bodies[id].to_s)
      Stop["thread:#{id}", "未対応の指摘 #{[t["path"], t["line"]].compact.join(":")} #{clip(title)}"]
    end
  end

  def body_stops(facts)
    posted = facts.comments.select { _1["user"]["login"] == CODERABBIT }.filter_map { _1["body"][/cr-comment:v1:(\h+)/, 1] }
    facts.reviews.filter_map do |r|
      next if r["body"].to_s.empty? || r["user"]["login"] == owner(facts) || (r["state"] == "APPROVED" && !r["body"].include?(LAYOUT))

      found = body_findings(r["body"], posted)
      next if found.empty?

      Stop["review:#{r["id"]}", "#{r["commit_id"][0, 8]} へのレビューの本文だけにある指摘 #{found.size} 件（#{r["html_url"]}）" \
                                "#{found.map { "\n      - #{clip(_1)}" }.join}"]
    end
  end

  # レビューの本文の指摘のうち、行へのコメント（posted はその目印）になっていないもの
  def body_findings(body, posted)
    return [] if body.include?("**Review continued from previous batch...**")

    unread = ["本文の形が読み取れない: #{plain(body)}"]
    return unread unless body.include?(LAYOUT)

    listed = body.split("<!-- autofix_checkbox_start -->").first
    architecture = listed[/^#### Architecture Findings$.*?(?=^#### |\z)/m].to_s
                         .scan(/<!-- actionable-architecture-row:start -->(.*?)<!-- actionable-architecture-row:end -->/m).flatten
    inline = listed.scan(/#finding-(\h+)">(.*?)<\/a><!-- actionable-inline:/m)
    body_only = listed.split(/<li>(?=<div><(?:strong|code)>)/).drop(1).filter_map { _1[/\A.*?(?=<!-- cr-comment:v1:)/m] }
    return unread if (architecture + inline + body_only).empty? || listed.scan("<!-- cr-comment:v1:").size != body_only.size ||
                     listed.scan("<!-- actionable-inline:").size != inline.size

    (architecture + inline.reject { |id, _| posted.include?(id) }.map(&:last) + body_only).map { plain(_1) }
  end

  # 先頭のコミットへの CodeRabbit のレビュー: [:reviewed | :unreviewed | :reviewing | :missing, 説明]
  def coderabbit(facts)
    run = facts.runs.select { _1.dig("app", "slug") == "coderabbitai" }.max_by { _1["id"] }
    return [:missing, "まだ始めていない"] unless run

    title = run.dig("output", "title")
    return [:reviewing, "レビュー中（#{title}）"] unless run["status"] == "completed"

    run["conclusion"] == "success" ? [:reviewed, "レビュー済み"] : [:unreviewed, "未レビュー（#{title}）"]
  end

  def coderabbit_stop(facts)
    state, label = coderabbit(facts)
    return unless %i[missing reviewing].include?(state)

    Stop["coderabbit:#{head(facts)}", "CodeRabbit が先頭のコミットを#{label}#{"。draft の間は始まらない" if facts.pr["draft"]}"]
  end

  def verdict_stop(facts)
    # オーナーのアカウントのレビューで本文のあるものは、書き出しが違っても判定とみなす。読めなければ止まる
    last = (facts.reviews.reject { _1["body"].to_s.strip.empty? } + facts.posts.select { _1["body"].to_s.match?(VERDICT) })
           .select { _1["user"]["login"] == owner(facts) }.max_by { at(_1) }
    line = last && last["body"].strip.lines.first.strip
    return if line.nil? || (line.match?(PASS) && !line.match?(HOLD))

    reasons = last["body"].strip.lines.drop(1).map(&:strip).reject(&:empty?).map { "\n      #{_1}" }.join
    Stop["hold:#{last["id"]}", "定期レビューの最新の判定（#{at(last)}、いまの先頭は #{head(facts)}）が「マージする」でない\n      #{line}#{reasons}"]
  end

  def at(post) = post["submitted_at"] || post["created_at"]
  def head(facts) = facts.pr["head"]["sha"][0, 8]
  def owner(facts) = facts.pr["base"]["repo"]["owner"]["login"]
  def plain(html) = CGI.unescapeHTML(html.gsub(/<!--.*?-->/m, "").gsub(/<[^>]+>/, "")).gsub(/\s+/, " ").strip
  def clip(text) = text.size > 140 ? "#{text[0, 140]}…" : text

  # "キー,キー=理由" の並びを { キー => 理由 } にする
  def accepted(args)
    args.each_with_object({}) do |arg, h|
      keys, reason = arg.split("=", 2)
      abort "merge-ready: --accept は 'キー=理由' と書く: #{arg}" if reason.to_s.strip.empty?
      keys.split(",").each { h[_1.strip] = reason.strip }
    end
  end

  def message(facts, reasons)
    notes = reasons.map { |key, reason| "- #{key}: #{reason}" }
    notes << "- CodeRabbit did not review #{head(facts)}" unless coderabbit(facts).first == :reviewed
    [facts.pr["title"], ("Merge-ready notes:\n#{notes.join("\n")}" if notes.any?)].compact.join("\n\n")
  end

  def api(path)
    out, err, st = Open3.capture3("gh", "api", path)
    abort "merge-ready: gh api #{path} が失敗した\n#{err}" unless st.success?
    JSON.parse(out)
  end

  def pages(path)
    (1..).each_with_object([]) do |n, all|
      page = api("#{path}?per_page=100&page=#{n}")
      all.concat(page)
      return all if page.size < 100
    end
  end

  def fetch(repo, number)
    pr = api("repos/#{repo}/pulls/#{number}")
    abort "merge-ready: ##{number} は開いていない" unless pr["state"] == "open"
    facts = Facts.new(pr:, runs: api("repos/#{repo}/commits/#{pr["head"]["sha"]}/check-runs?check_name=CodeRabbit&per_page=100")["check_runs"],
                      threads: api("repos/#{repo}/pulls/#{number}/ccr/review_threads"), comments: pages("repos/#{repo}/pulls/#{number}/comments"),
                      reviews: pages("repos/#{repo}/pulls/#{number}/reviews"), posts: pages("repos/#{repo}/issues/#{number}/comments"))
    # スレッドの一覧はページを分けて読めない。欠けていたら、未対応の指摘を見落とすので進めない
    lost = facts.comments.map { _1["id"] } - facts.threads.flat_map { _1["comment_ids"] }
    abort "merge-ready: どのスレッドにもない、行へのコメントがある（#{lost.join(", ")}）。もう一度流す" if lost.any?
    facts
  end

  def run(number, accepts)
    reasons = accepted(accepts)
    repo = Open3.capture2("git", "remote", "get-url", "origin").first[%r{([\w.-]+/[\w.-]+?)(?:\.git)?\s*\z}, 1] ||
           abort("merge-ready: リモート origin からリポジトリの名前を読めない")
    facts = fetch(repo, number)
    open, passed = stops(facts).partition { !reasons.key?(_1.key) }
    puts "merge-ready: ##{number} #{head(facts)} CodeRabbit: #{coderabbit(facts).last}"
    passed.each { puts "  通す  #{_1.key}: #{reasons[_1.key]}" }
    (reasons.keys - passed.map(&:key)).each { puts "  （#{_1} で止まる理由は、いまはない）" }
    open.each { puts "  止める #{_1.key}: #{_1.text}" }
    if open.any?
      puts "merge-ready: #{open.size} 件あるので、まだマージしない。直すか、確かめて --accept 'キー=理由' を付ける"
      exit 1
    end

    text = message(facts, reasons.slice(*passed.map(&:key)))
    # 名前に中身のハッシュを入れる。後から別の理由で流しても、先に出した命令の理由は変わらない
    file = "build/merge-ready/#{number}-#{Digest::SHA256.hexdigest(text)[0, 8]}.txt"
    FileUtils.mkdir_p(File.dirname(file))
    File.write(file, text)
    puts "merge-ready: 止まる理由はない。続けて次を流す（先頭のコミットが変わっていたら GitHub が断る）",
         "  gh api -X PUT repos/#{repo}/pulls/#{number}/merge -f sha=#{facts.pr["head"]["sha"]} -F commit_message=@#{file}"
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.chdir(File.expand_path("..", __dir__))
  usage = "使い方: ruby harness/merge_ready.rb <PR の番号> [--accept 'キー=理由']..."
  number, *rest = ARGV.map { _1.dup.force_encoding("UTF-8") }
  abort usage unless number&.match?(/\A\d+\z/) && rest.each_slice(2).all? { |flag, value| flag == "--accept" && value }
  MergeReady.run(number, rest.each_slice(2).map(&:last))
end
