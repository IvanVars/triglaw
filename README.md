# [Triglaw](https://github.com/IvanVars/triglaw)

Every Slovenian national act in force on `2026-12-30` (1,989 acts, from the Ustava to laws and decrees) turned into Lean 4 data: its structure and its cross-references. The Lean 4 proof kernel (`v4.36.0`, core Lean only, `by decide +kernel`, no Mathlib, no `native_decide`, no `sorry`, no axioms) mechanically checks every extracted reference and proves, per act, the exact list of references that point to missing or repealed articles.

Inspired by the Dutch project we found on X.com. Follows the methodology of [`degrootruben/lean-dutch-law`](https://github.com/degrootruben/lean-dutch-law), [`richardsondx/lean-canadian-law`](https://github.com/richardsondx/lean-canadian-law), and [`lexifina/lean-us-law`](https://github.com/lexifina/lean-us-law).

> **Disclaimer:** This is **not** an official version of Slovenian law. It is an open-source research project built from public unofficial consolidated texts (NPB), and it can contain parser errors. For authoritative legal text, always consult [Uradni list Republike Slovenije](https://www.uradni-list.si) and [PISRS](https://pisrs.si).

## In one minute (`2026-12-30`)

Every figure below comes directly from [`results/counts.json`](results/counts.json):

- **1,989** in-force Slovenian national acts formalised across **40** data shards (`SiLaw/D/`) and **14** proof shards (`SiLaw/C/`).
- **76,129** articles parsed (**72,793** active, **3,336** repealed placeholders).
- **37,900** cross-references mechanically verified by Lean 4 (**36,273** internal, **1,627** external across acts), plus **238** EU law citations detected separately.
- **236** kernel-proved reference faults (**99.38%** valid):
  - **177** internal references to repealed articles (`črtan` / `prenehal veljati` / `razveljavljen`)
  - **7** internal references to non-existent article numbers
  - **52** external references to repealed articles in another act
  - **0** external references to non-existent article numbers in another act
- Full build verified locally (`LEAN_NUM_THREADS=4 lake build`, 116 jobs, 0 forbidden constructs).

Full fault list: [`results/dangling-refs.md`](results/dangling-refs.md) and [`results/dangling-refs.csv`](results/dangling-refs.csv).
Public visual explorer: [`site/index.html`](site/index.html).

## What Lean proves and does not prove

**What Lean proves:**
- Given the extracted structure of every act (stored in heap-coded balanced binary trees `T Node` in [`SiLaw/Basic.lean`](SiLaw/Basic.lean)) and the extracted reference lists (`IRef`, `ERef`), the Lean 4 kernel proves that every fault list in `SiLaw/C/` is exact. If even one fault is added or omitted, `lake build` fails.

**What Lean does not prove:**
- Legal interpretation, case law, or open-textured terms ("razumen rok").
- Parser completeness on natural-language Slovenian citations, or word-for-word equivalence between unofficial consolidated texts (NPB) and the Uradni list. See [`CORRECTIONS.md`](CORRECTIONS.md).

## Verify locally

```sh
python3 tools/check_lean_source.py   # 57 Lean files, 0 sorry / native_decide / axioms
LEAN_NUM_THREADS=4 lake build        # kernel-verifies all 1,989 acts
```

Full reproduction steps with zero API keys: [`REPRODUCE.md`](REPRODUCE.md).

## Licence and attribution

- **Code (`SiLaw/Basic.lean`, `tools/`, `site/`):** MIT License ([`LICENSE`](LICENSE)).
- **Legal text provenance:** Derived from public Slovenian legislation originally published by **PISRS** (*Pravno-informacijski sistem Republike Slovenije*, Služba Vlade RS za zakonodajo, [pisrs.si](https://pisrs.si), CC BY 4.0) via the public-domain (CC0 1.0) Markdown archive [`lexifina/slovenia-law`](https://github.com/lexifina/slovenia-law). Official legislative texts in Slovenia are exempt from copyright under Article 9(1)(2) ZASP.
