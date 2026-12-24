# Rewriting of source text before parsing (up to 2026-12-24)

This page holds the two long entries about `harness/source_rewrite.rb` that used to be in [trust-boundary.en.md](../trust-boundary.en.md). It is a closed record. Later changes are in [changes/](changes/) (Japanese), one file per change.

## Rewritten forms

- keyword arguments
- operator methods
- `require` of small standard libraries
- classes and `include` inside modules
- reopened and inherited built-in classes
- splat arguments
- multiple assignment to elements
- `Hash.new` with a block
- optional and keyword parameters of blocks and procs
- keyword arguments of built-in methods
- `Enumerator.new` with a block
- `to_enum` and `enum_for`
- statements in module bodies
- `Object.new`, and similar forms

## As part of the trusted computing base

- Replaces `require` of strscan, ostruct, json, and monitor with definitions written in Ruby in `harness/library_sources/`.
- Moves a class `M::C` to the top level as `M__sr_C`.
- Turns a method added to a built-in class into a function `__sr_Array_f(x)` with a dispatcher on the value's class.
- Represents an instance of `class S < Array` as a plain array recorded in a global table.
- Turns statements in a module body into functions such as `__sr_1` called in order after the definition of the module, and refuses the file when a later definition might be visible to them.

How `ARGV`, standard input, and `ENV` are read, and what the theorems assume about them, is in [trust-boundary.en.md](../trust-boundary.en.md).

## Checks

- `namespace-check`, `core-class-check`, `splat-check`, `helper-check`, `builtin-keyword-check`, and `proc-check` compare random programs.
- `generator-check` compares the semantics on random rewritten `Enumerator.new` and `to_enum` programs with CRuby on the original.
- `body-check` compares random module bodies on CRuby and in the semantics, because `harness/ast.rb` runs the statements after the definition of the module.
