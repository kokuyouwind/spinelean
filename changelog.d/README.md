# Unreleased changes

Write one file per pull request, named like its change record (for example `2026-12-24-module-body.md`), instead of editing [`CHANGELOG.md`](../CHANGELOG.md). Two pull requests that both add a line to `CHANGELOG.md` always conflict.

Use the headings of `CHANGELOG.md`, such as `### Language and semantics`, and write the entries as a list. Skip the file when a user of the gem would not notice the change.

A release moves the entries into the section of the new version in `CHANGELOG.md` and deletes the files here, except this one.
