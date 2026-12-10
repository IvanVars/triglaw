# lean-slovenian-law

Every Slovenian national act in force on `2026-12-10` (1,975 acts, from the Ustava to laws and decrees) turned into Lean 4 data: its structure and its cross-references. The Lean 4 proof kernel (`v4.36.0`, core Lean only, `by decide +kernel`, no Mathlib, no `native_decide`, no `sorry`, no axioms) mechanically checks every extracted reference and proves, per act, the exact list of references that point to missing or repealed articles.

Follows the methodology of [`degrootruben/lean-dutch-law`](https://github.com/degrootruben/lean-dutch-law), [`richardsondx/lean-canadian-law`](https://github.com/richardsondx/lean-canadian-law), and [`lexifina/lean-us-law`](https://github.com/lexifina/lean-us-law).

> **Disclaimer:** This is **not** an official version of Slovenian law. It is an open-source research project built from public unofficial consolidated texts (NPB), and it can contain parser errors. For authoritative legal text, always consult [Uradni list Republike Slovenije](https://www.uradni-list.si) and [PISRS](https://pisrs.si).

## In one minute (`2026-12-10`)

Every figure below comes directly from [`results/counts.json`](results/counts.json):

- **1,975** in-force Slovenian national acts formalised across **40** data shards (`SiLaw/D/`) and **14** proof shards (`SiLaw/C/`).
- **74,238** articles parsed (**70,970** active, **3,268** repealed placeholders).
- **37,244** cross-references mechanically verified by Lean 4 (**35,653** internal, **1,591** external across acts), plus **235** EU law citations detected separately.
- **336** kernel-proved reference faults:
  - **172** internal references to repealed articles (`črtan` / `prenehal veljati` / `razveljavljen`)
  - **91** internal references to non-existent article numbers
  - **49** external references to repealed articles in another act
  - **24** external references to non-existent article numbers in another act
- Full build verified locally in **45 seconds** (`LEAN_NUM_THREADS=4 lake build`, 116 jobs, 0 forbidden constructs).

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
LEAN_NUM_THREADS=4 lake build        # kernel-verifies all 1,975 acts (~45s)
```

Full reproduction steps with zero API keys: [`REPRODUCE.md`](REPRODUCE.md).

## Licence and attribution

- **Code (`SiLaw/Basic.lean`, `tools/`, `site/`):** MIT License ([`LICENSE`](LICENSE)).
- **Legal text provenance:** Derived from public Slovenian legislation originally published by **PISRS** (*Pravno-informacijski sistem Republike Slovenije*, Služba Vlade RS za zakonodajo, [pisrs.si](https://pisrs.si), CC BY 4.0) via the public-domain (CC0 1.0) Markdown archive [`lexifina/slovenia-law`](https://github.com/lexifina/slovenia-law). Official legislative texts in Slovenia are exempt from copyright under Article 9(1)(2) ZASP.
