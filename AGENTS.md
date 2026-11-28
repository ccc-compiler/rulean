# AGENTS.md

## What this is

`rulean` — a small Lean-like dependently typed proof engine in Rust (kernel + elaborator + tactics), no external dependencies. Pipeline: `lexer.rs` → `parser.rs`/`ast.rs` → `elab.rs` → `core.rs` (NbE kernel; the trusted core) → `pretty.rs`. `lib.rs` is the command driver, `main.rs` the CLI.

## Commands

- `cargo test` — the whole verification story. One test: `cargo test rewriting_works`.
- `cargo fmt` — code is rustfmt-clean; keep it that way (`cargo fmt --check` is expected to pass).
- Run a file through the engine: `cargo run --release -- examples/nat.lean` (debug build is fine for quick checks; release uses LTO and is only for speed).
- No CI, no clippy config.

## Testing gotchas

- `tests/examples.rs` **typechecks every `.lean` file in `examples/`** and every ```` ```lean ```` fenced block in `doc/*.md`. Editing either means `cargo test` will verify it — doc snippets can silently break the build.
- A doc snippet is skipped only if it contains the literal marker `expect-error`.
- Most tests are inline source strings passed to `rulean::run_source(...)` (asserting accept/reject and `#eval` output), not Rust logic — to test a new language feature, write `.lean` source snippets.
- Dropping a new `.lean` file into `examples/` automatically adds it to the typecheck test; broken examples fail CI-less `cargo test`.

## Gotchas

- `src/prelude.lean` is `include_str!`'d into every run (src/lib.rs:17) — it is loaded before every file, so a change to it affects all examples, tests, and doc snippets. Rebuild before judging its effect. It now also carries the derived Nat AC laws (`Nat.add_comm` etc.) and `Quot.lift₂`.
- `src/prelude.lag` is an unused empty file; the real prelude is `src/prelude.lean`.
- `doc/roadmap.md` is partially stale and written in Traditional Chinese — it still lists e.g. "Nat recursor missing" though Nat induction/recursors now exist (v0.7.0). Trust the code, README, and tests over it.
- Language is intentionally restricted (no recursive defs, no overloaded notation, no universe polymorphism; recursors come in `Name.rec` (Prop) / `Name.recType` (Type) pairs). Don't "fix" this; it's by design — see README "Notable restrictions".
- `simp` uses **ordered rewriting**: a permutative rule (both sides equal up to renaming variables, e.g. commutativity) is applied only when the goal strictly decreases in the term order, and the rule is retried at each occurrence. This is why `simp [Nat.add_comm, ...]` terminates instead of hitting the step budget.
- The term order is *not* substitution-stable, so AC rules can oscillate on **compound** atoms (`Pair.fst` applications); `simp` detects the cycle (repeated goal) and stops, but such goals need an explicit `calc`. See `examples/quotient.lean`'s `intAdd_respects`.
- Typeclasses: a class is a `structure`, an `instance` is a registered constant, and an implicit binder whose type is a class is an obligation. The class's type parameter **must be implicit** (`{α : Type}`) — otherwise the search cannot determine it. See `examples/typeclass.lean`.

## Conventions

- Feature commits bump the version in `Cargo.toml` (e.g. "Add the calc tactic ... bump to 0.7.0"). Follow this pattern.
- Docs live in `doc/` (`language.md`, `engine.md`, `tutorial.md`, `theorems.md`); the headline demos are `examples/pythagoras.lean`, `ftc.lean`, `fta.lean`, which are asserted in tests — keep them typechecking when touching the kernel.
