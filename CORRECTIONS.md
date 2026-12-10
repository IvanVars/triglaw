# Corrections and false positives

Because Slovenian legislation is parsed from natural-language consolidated texts rather than pre-tagged XML cross-references, some apparent faults are parser artefacts rather than legislative defects. Every known class of false positive is logged here.

## Filtered historical-predecessor citations

1. **ZDR-1 (`ZAKO5944`), Article 229(2):**
   - Text: `... se določbe 218., 219., 220., 221., 222. in 223. člena Zakona o delovnih razmerjih (Uradni list RS, št. 42/02 in 103/07) ...`
   - Why not a fault: This transitional clause refers to the *previous* Employment Relationships Act (ZDR from 2002), not ZDR-1 itself. Filtered by detecting `(Uradni list ...)` immediately following a self-matching title.
2. **KZ-1 (`ZAKO5050`), Article 377:**
   - Text: `Določba 392. člena Kazenskega zakonika se uporablja le za kazni ...`
   - Why not a fault: Transitional provision referring to Article 392 of the predecessor Penal Code (KZ from 1994), not KZ-1.

## Embedded articles in source Markdown

In the `lexifina/slovenia-law` snapshot, articles lettered `č`, `š`, `ž` (such as `217.č člen` in ZDR-1) and unspaced repealed headings (`222. člen(prenehal veljati)`) appear at the bottom of the preceding article file. `tools/generate.py` splits these via `EMBEDDED_ARTICLE_HEADER` so they are indexed as first-class `Node` entries.

## Reporting a false positive

Open an issue with the act ID, citing article, target article, and the exact wording from PISRS or Uradni list.
