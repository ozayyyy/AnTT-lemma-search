# AnTT Lemma Search: search AnTT & Mathlib theorems by name and type

[![License](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)
[![Python](https://img.shields.io/badge/python-3.10%2B-3776AB.svg?logo=python&logoColor=white)](https://www.python.org/)
[![Tests](https://img.shields.io/badge/tests-12_passing-brightgreen.svg)](#install)
[![Anthropic Rattle](https://img.shields.io/badge/Anthropic-Rattle%20%2F%20AnTT-orange.svg)](https://github.com/anthropics/rattle)
[![Mathlib](https://img.shields.io/badge/Mathlib-230k_theorems-purple.svg)](#search-the-antt-mathlib-translation-230k-theorems)
[![Search](https://img.shields.io/badge/search-name%20%7C%20type%20%7C%20conclusion-teal.svg)](#query-syntax)

Hoogle/Loogle-style lemma search for AnTT, the proof assistant of Anthropic's Rattle.

**AnTT Lemma Search** is a Hoogle/Loogle-style **theorem search and lemma
search tool for AnTT**, the dependent-type proof assistant shipped with
[Anthropic's Rattle](https://github.com/anthropics/rattle) verified Rust-like
language. Search AnTT's standard library, and optionally its 230,000-theorem
**Mathlib translation**: by lemma name, by type pattern, or by conclusion,
from the command line or a single-file web page. No AnTT build required:
Python 3 standard library only.

Upstream AnTT has no search. Its tooling doc says it plainly:
*"`antt search` and `antt around` do not exist"* (`antt/docs/tooling.md`),
and the primer adds *"There is no search by name or by statement"*, use
ripgrep (`antt/docs/primer.md` §3). Grep finds text; this finds lemmas.

## Install

Install with pip:

```console
$ pip install git+https://github.com/ozayyyy/AnTT-lemma-search
```

This provides the `antt-lemma-search` command. Python 3.10 or newer is
required, and there are no other dependencies.

## Quickstart: index AnTT's library and search for a lemma

```console
$ git clone https://github.com/anthropics/rattle
$ cd rattle/antt
$ antt-lemma-search index lib -o index.json
indexed 7643 declarations from 293 files in 1.0s -> index.json (1957 KiB)

$ antt-lemma-search search add_comm
std.Nat.add_comm  [theorem]  lib/src/Nat.antt:88
    (n m : ℕ) → n + m ≡ m + n
Int.add_comm  [theorem]  lib/solver/examples/src/Int.antt:64
    (a b : Z) → add a b ≡ add b a
native.Nat.add_comm  [theorem]  lib/native/src/Nat.antt:412
    (n m : ℕ) → n + m ≡ m + n
```

## Search AnTT theorems by type pattern (Loogle-style)

Use `_` as a wildcard token. The pattern is matched against declaration
signatures, preferring contiguous matches in the conclusion:

```console
$ antt-lemma-search search "_ + _ ≡ _ + _" --limit 3
std.Nat.add_comm  [theorem]  lib/src/Nat.antt:88
    (n m : ℕ) → n + m ≡ m + n
native.Nat.add_comm  [theorem]  lib/native/src/Nat.antt:412
    (n m : ℕ) → n + m ≡ m + n
native.Int.Ring.add_comm  [theorem]  lib/native/src/Int/Ring.antt:19
    (a b : ℤ) → a + b ≡ b + a

$ antt-lemma-search search "List A → List A" --limit 3
std.List.Base.tail  [def]  lib/src/List/Base.antt:39
    List A → List A
std.List.drop_last  [def]  lib/src/List.antt:514
    List A → List A
std.List.pw_filter  [def]  lib/src/List.antt:375
    List A → List A
```

## Query syntax

| Query | Meaning |
|---|---|
| `add_comm` | exact / substring / fuzzy lemma-name search (`add-comm` also works, `-` and `_` are normalised, since AnTT ports spell Lean's `length_drop` as `length-drop`) |
| `comm` | name-segment search: finds `add_comm`, `mul_comm`, … |
| `_ + _ ≡ _ + _` | type-pattern search with `_` wildcards |
| `ℕ → ℕ → ℕ` | signature-shape search (exact signature matches rank first: `std.Nat.max`, `std.Nat.min`, `std.Nat.◌%◌`) |
| `IsSet` | conclusion-head search: lemmas concluding in `IsSet …` |
| `length-append` | qualified hits show module, kind, `file:line`, signature |

Options: `--limit N`, `--format json` for tooling/agents, `--index PATH`.

## Search the AnTT Mathlib translation (230k theorems)

Mathlib is opt-in: it is 344 MB of source and not indexed by default:

```console
$ antt-lemma-search index lib mathlib/src -o index.json
```

Measured on the pinned Rattle commit `3237c149` (2026-12-17): indexing
`mathlib/src` alone takes ~66 s and yields 281,088 declarations (theorems
plus definitions, constructors and record fields) in a 119 MB JSON index;
a search over it takes ~15 s, mostly JSON loading. The standard library
index above searches in ~0.4 s.

## Export a searchable web page

```console
$ antt-lemma-search html --index index.json -o antt-lemma-search.html
```

Exports one self-contained HTML page (2.1 MB for the standard library) with
client-side lemma search. Host it anywhere static, e.g. GitHub Pages.

## How it works

A text-level indexer parses AnTT declaration heads: no elaboration, no
AnTT/Rattle build (which needs ~32 GiB RAM upstream):

- signatures `[marks] name {levels} : type`, marks `instance`, `pattern`,
  `unfoldable`, `abbrev`, `axiom`, `pub`, including multi-line signatures and
  several names sharing one signature (`false true : Bool`);
- `data` / `record` declarations with their indented constructors and fields;
- nested `mod Name … where` blocks, so names come out qualified
  (`std.Nat.add_comm`, `native.Nat.add_comm`, the `lib/` tree is AnTT's
  `std` library);
- preceding `--` doc comments.

Each index entry carries name, qualified name, kind
(`theorem`/`def`/`data`/`record`/`constructor`/`field`/`instance`/`axiom`),
signature text, module, `file:line`, marks and doc comment. `theorem` vs
`def` is a documented heuristic (conclusion mentions `≡`, `≤`, `↔`, …),
since AnTT itself does not distinguish them syntactically.

## FAQ

### How do I find a lemma in AnTT?
Index the library once (`antt-lemma-search index lib`), then search by name
or by the shape of its statement. Upstream's own answer is ripgrep
(`docs/primer.md` §3); this tool ranks declaration heads instead of text hits.

### Is there a Hoogle or Loogle for AnTT / Rattle?
Not upstream: `antt search` explicitly does not exist. This project is the
community Hoogle-style equivalent for AnTT and its Mathlib port.

### Can I search Mathlib theorems in AnTT?
Yes: add `mathlib/src` to the index command (see above for measured cost).

### Does it need the Rattle compiler or AnTT binary?
No. It parses `.antt` source text with Python 3.10+ standard library only.

### Which Rattle/AnTT version is supported?
Developed and measured against `anthropics/rattle` commit `3237c149`
(2026-12-17, the initial research-preview release). Rattle is explicitly
not maintained upstream, so the index format is pinned to that snapshot.

## Limitations

- Text-parse index: signatures are source text, not elaborated types. Names
  generated by macros/tactics, and declarations inside proof bodies, are not
  indexed. Local `let` helpers are deliberately excluded.
- Type-pattern search is token matching, not unification: `_ + _ ≡ _ + _`
  does not check that the two sides share variables the way Loogle does.
- Mathlib-scale search is ~15 s per query due to JSON index loading.
- Not affiliated with Anthropic. Rattle/AnTT are research-preview software;
  this is an independent community tool.

## Related Rattle and AnTT tools

- [SpecGuard](https://github.com/ozayyyy/SpecGuard): lint misleading and vacuous Rattle contracts before they reach a verdict.
- [Rattle-Attest](https://github.com/ozayyyy/Rattle-Attest): audit the verdict axioms and trust base of a verified Rattle program in CI.

## License

Apache-2.0.
