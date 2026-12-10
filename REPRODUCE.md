# Reproduce from scratch

Everything in `SiLaw/Index.lean`, `SiLaw/D/`, `SiLaw/C/`, and `results/` is generated deterministically from public Slovenian legislation with **no API key or access request required**.

## Requirements

- macOS or Linux
- Python 3.9+ (standard library only, zero pip packages)
- Git
- Lean 4 via `elan` (version pinned in `lean-toolchain`: `leanprover/lean4:v4.36.0`). No Mathlib.

## 1. Install Lean 4

On macOS with Homebrew:

```sh
brew install elan-init
elan toolchain install "$(cat lean-toolchain)"
```

## 2. Verify committed proofs (offline)

```sh
python3 tools/check_lean_source.py
lake build
```

`lake build` succeeds only if every `by decide +kernel` theorem in `SiLaw/C/` matches the exact fault list.

## 3. Regenerate from public Slovenian law data

Clone the public CC0 mirror of PISRS legislation (no token required):

```sh
git clone --depth 1 https://github.com/lexifina/slovenia-law.git .cache/slovenia-law
```

Run the generator for the 7 flagship pilot acts:

```sh
python3 tools/generate.py --corpus .cache/slovenia-law
python3 tools/check_lean_source.py
lake build
```

To target a different set of PISRS act IDs, pass `--ids`:

```sh
python3 tools/generate.py --corpus .cache/slovenia-law --ids USTA1 ZAKO4291 ZAKO1263 ZAKO7959
```

SHA-256 checksums of every input article file used in the current snapshot are recorded in `results/input-manifest.json`.
