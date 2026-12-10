#!/usr/bin/env python3
"""Deterministic parser and sharded Lean 4 generator for Slovenian national law (PISRS).

Reads public Slovenian legislation (PISRS / lexifina/slovenia-law Markdown snapshot),
extracts structural trees and cross-references across all in-force acts, and emits
core Lean 4 data + kernel-checked proof modules (`by decide +kernel`, no Mathlib,
no `native_decide`, no axioms, no `sorry`).
"""
from __future__ import annotations

import argparse
import csv
import glob
import hashlib
import json
import pathlib
import re
import sys
from collections import Counter
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

SNAPSHOT_DATE = "2026-12-10"
ROOT = pathlib.Path(__file__).resolve().parent.parent
SHARD_SIZE = 50
REF_CHUNK_SIZE = 250

# Well-known full-title stems -> PISRS act id
EXTERNAL_TITLE_PATTERNS: List[Tuple[re.Pattern[str], str]] = [
    (re.compile(r"\bUstav[aei]\s+Republike\s+Slovenije\b", re.I), "USTA1"),
    (re.compile(r"\bZakon[au]?\s+o\s+gospodarskih\s+družbah\b", re.I), "ZAKO4291"),
    (re.compile(r"\bObligacijsk\w+\s+zakonik\w*\b", re.I), "ZAKO1263"),
    (re.compile(r"\bZakon[au]?\s+o\s+varstvu\s+osebnih\s+podatkov\b", re.I), "ZAKO7959"),
    (re.compile(r"\bZakon[au]?\s+o\s+delovnih\s+razmerjih\b", re.I), "ZAKO5944"),
    (re.compile(r"\bKazensk\w+\s+zakonik\w*\b", re.I), "ZAKO5050"),
    (re.compile(r"\bZakon[au]?\s+o\s+splošnem\s+upravnem\s+postopku\b", re.I), "ZAKO1603"),
]

EXTERNAL_AFTER_CUE = re.compile(
    r"^\s*(?:"
    r"Splošne\s+uredbe|"
    r"Uredb[aei]|"
    r"Direktiv[aei]|"
    r"Sklep[au]|"
    r"Konvencij[aei]|"
    r"Pogodb[aei]|"
    r"Sporazum[au]|"
    r"Protokol[au]|"
    r"Listin[aei]|"
    r"Statut[au]|"
    r"Pravilnik[au]|"
    r"Odlok[au]|"
    r"Poslovnik[au]|"
    r"Ustav[aei]|"
    r"Zakon[au]?|"
    r"Kazensk\w+\s+zakonik|"
    r"Obligacijsk\w+\s+zakonik|"
    r"Stvarnopravn\w+\s+zakonik|"
    r"Družinsk\w+\s+zakonik|"
    r"Pomorsk\w+\s+zakonik|"
    r"zakona\s*,?\s*ki\s+ureja|"
    r"predpisa\s*,?\s*ki|"
    r"tega\s+pravilnika|"
    r"te\s+uredbe|"
    r"tega\s+sporazuma|"
    r"te\s+konvencije|"
    r"tega\s+protokola|"
    r"te\s+pogodbe|"
    r"[A-ZČŠŽ]{2,}(?:-\d+[A-Z]?)?\b"
    r")"
)

EU_CUE = re.compile(
    r"^\s*(?:Splošne\s+uredbe|Uredb[aei]\s*\(?(?:EU|ES|EGS)|Direktiv[aei]\s*\(?(?:EU|ES|EGS))",
    re.I,
)

SELF_ACT_CUE = re.compile(
    r"^\s*(?:tega\s+(?:zakona|zakonika)|te\s+ustave|te\s+uredbe)\b",
    re.I,
)

ORDINAL_WORDS = {
    "prvi": "1", "prvega": "1", "prvem": "1", "prvim": "1", "prvo": "1",
    "drugi": "2", "drugega": "2", "drugem": "2", "drugim": "2", "drugo": "2",
    "tretji": "3", "tretjega": "3", "tretjem": "3", "tretjim": "3", "tretjo": "3",
    "četrti": "4", "četrtega": "4", "četrtem": "4", "četrtim": "4", "četrto": "4",
    "peti": "5", "petega": "5", "petem": "5", "petim": "5", "peto": "5",
    "šesti": "6", "šestega": "6", "šestem": "6", "šestim": "6", "šesto": "6",
    "sedmi": "7", "sedmega": "7", "sedmem": "7", "sedmim": "7", "sedmo": "7",
    "osmi": "8", "osmega": "8", "osmem": "8", "osmim": "8", "osmo": "8",
    "deveti": "9", "devetega": "9", "devetem": "9", "devetim": "9", "deveto": "9",
    "deseti": "10", "desetega": "10", "desetem": "10", "desetim": "10", "deseto": "10",
}

REPEAL_MARK = re.compile(
    r"\(\s*(?:črtan[ao]?|prenehal[ao]?\s+veljati|razveljavljen[ao]?|ne\s+velja)\b",
    re.I,
)

ARTICLE_HEADER = re.compile(
    r"^#\s+(\d+(?:\.[a-zčšž]+|[a-zčšž]+)?)\.?\s*člen\b(.*)$",
    re.I,
)

EMBEDDED_ARTICLE_HEADER = re.compile(
    r"^(\d+(?:\.[a-zčšž]+|[a-zčšž]+)?)\.?\s*člen\s*(\([^)]*\))?\s*$",
    re.I,
)

ODSTAVEK_RE = re.compile(r"^\((\d+[a-zčšž]?)\)\s+")
TOCKA_RE = re.compile(r"^(\d+)\.\s+")

ART_NUM = r"\d+(?:\.[a-zčšž]+|[a-zčšž]+)?"
ART_REF_RE = re.compile(
    rf"(?:(?P<odst_word>{'|'.join(ORDINAL_WORDS.keys())}|(?P<odst_num>\d+)\.)\s+odstavk\w*\s+)?"
    rf"(?P<nums>{ART_NUM}\.(?:\s*(?:,|in|ter|ali|oziroma)\s*{ART_NUM}\.)*)\s*člen(?:a|u|om|ih|ov|e|i)?\b",
    re.I,
)

REL_ART_RE = re.compile(
    rf"(?:(?P<odst_word>{'|'.join(ORDINAL_WORDS.keys())}|(?P<odst_num>\d+)\.)\s+odstavk\w*\s+)?"
    r"(?P<rel>prejšnj\w+|naslednj\w+)\s+člen(?:a|u|om)?\b",
    re.I,
)

# Ratification acts (treaties) embed foreign treaty text with its own article numbering.
RATIFICATION_RE = re.compile(r"^Zakon\s+o\s+ratifikaciji\b", re.I)


def norm_art_nr(raw: str) -> str:
    s = raw.strip().lower().replace(".", "")
    m = re.match(r"^0*(\d+)([a-zčšž]*)$", s)
    if m:
        return m.group(1) + m.group(2)
    return s


def lean_str(s: str) -> str:
    return (
        '"'
        + s.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "")
        + '"'
    )


def build_balanced_tree(items: list) -> Tuple[Optional[tuple], Dict[int, int]]:
    idx_to_code: Dict[int, int] = {}

    def rec(lo: int, hi: int, path_val: int, depth: int):
        if lo >= hi:
            return None
        mid = (lo + hi) // 2
        code = path_val + (1 << depth)
        idx_to_code[mid] = code
        left = rec(lo, mid, path_val, depth + 1)
        right = rec(mid + 1, hi, path_val + (1 << depth), depth + 1)
        return (left, items[mid], right)

    tree = rec(0, len(items), 0, 0)
    return tree, idx_to_code


def emit_tree(tree, fmt_item) -> str:
    if tree is None:
        return ".leaf"
    l, x, r = tree
    return f"(.node {emit_tree(l, fmt_item)} {fmt_item(x)} {emit_tree(r, fmt_item)})"


@dataclass
class NodeData:
    kind: str
    nr: str
    parent: int
    live: bool
    subs: str


@dataclass
class IRefData:
    site: str
    kind: str
    nr: str
    sub: str
    pos: int
    quote: str


@dataclass
class ERefData:
    site: str
    act_id: str
    kind: str
    nr: str
    sub: str
    quote: str


@dataclass
class ActData:
    act_id: str
    kind: str
    short_name: str
    title: str
    in_force: str
    rel_dir: str
    is_ratification: bool = False
    nodes: List[NodeData] = field(default_factory=list)
    art_index: Dict[str, int] = field(default_factory=dict)
    node_codes: Dict[int, int] = field(default_factory=dict)
    irefs: List[IRefData] = field(default_factory=list)
    erefs: List[ERefData] = field(default_factory=list)
    eu_ref_count: int = 0


def load_act_catalog(corpus_root: pathlib.Path) -> Dict[str, dict]:
    paths_json = json.loads((corpus_root / "data" / "paths.json").read_text(encoding="utf-8"))
    slug_to_dir: Dict[str, str] = paths_json.get("paths", {})
    catalog: Dict[str, dict] = {}

    if (corpus_root / "ustava" / "1991" / "usta1").is_dir():
        catalog["USTA1"] = {
            "id": "USTA1",
            "kind": "ustava",
            "short_name": "URS",
            "title": "Ustava Republike Slovenije (URS)",
            "in_force": "2025-12-01",
            "rel_dir": "ustava/1991/usta1",
        }
    if (corpus_root / "zakon" / "1992" / "zako185").is_dir():
        catalog["ZAKO185"] = {
            "id": "ZAKO185",
            "kind": "zakon",
            "short_name": "ZVDZ",
            "title": "Zakon o volitvah v državni zbor (ZVDZ)",
            "in_force": "2024-02-10",
            "rel_dir": "zakon/1992/zako185",
        }

    csv_path = corpus_root / "data" / "veljavni-predpisi.csv"
    with csv_path.open(encoding="utf-8") as f:
        for row in csv.DictReader(f):
            act_id = row["id"].strip().upper()
            mapa = row["mapa"].strip()
            rel_dir = slug_to_dir.get(mapa)
            if not rel_dir:
                candidates = glob.glob(str(corpus_root / "*" / "*" / act_id.lower()))
                if candidates:
                    rel_dir = str(pathlib.Path(candidates[0]).relative_to(corpus_root))
            if not rel_dir or not (corpus_root / rel_dir).is_dir():
                continue
            kind = rel_dir.split("/")[0]
            catalog[act_id] = {
                "id": act_id,
                "kind": kind,
                "short_name": row.get("kratica", "").strip() or act_id,
                "title": row.get("naslov", "").strip() or act_id,
                "in_force": row.get("velja_od", "").strip() or "",
                "rel_dir": rel_dir,
            }
    return catalog


def parse_act(
    corpus_root: pathlib.Path,
    meta: dict,
    short_to_id: Dict[str, str],
    short_names_re: Optional[re.Pattern[str]],
) -> ActData:
    is_rat = bool(RATIFICATION_RE.match(meta["title"]))
    act = ActData(
        act_id=meta["id"],
        kind=meta["kind"],
        short_name=meta["short_name"],
        title=meta["title"],
        in_force=meta["in_force"],
        rel_dir=meta["rel_dir"],
        is_ratification=is_rat,
    )
    act_dir = corpus_root / meta["rel_dir"]
    clen_files = sorted(act_dir.glob("clen-*.md"))

    article_records: List[Tuple[str, bool, str, str]] = []

    for fp in clen_files:
        text = fp.read_text(encoding="utf-8")
        lines = text.splitlines()

        current_nr: Optional[str] = None
        current_live = True
        current_lines: List[str] = []

        def flush_current():
            if current_nr is None:
                return
            body = "\n".join(current_lines).strip()
            live = current_live
            if not body or REPEAL_MARK.match(body):
                live = False
            subs_list: List[str] = []
            cur_odst = ""
            for bl in current_lines:
                bl_s = bl.strip()
                mo = ODSTAVEK_RE.match(bl_s)
                if mo:
                    cur_odst = mo.group(1).lower()
                    if cur_odst not in subs_list:
                        subs_list.append(cur_odst)
                    continue
                mt = TOCKA_RE.match(bl_s)
                if mt:
                    tok = f"{cur_odst}.{mt.group(1)}" if cur_odst else mt.group(1)
                    if tok not in subs_list:
                        subs_list.append(tok)
            article_records.append((current_nr, live, " ".join(subs_list), body))

        for line in lines:
            sline = line.strip()
            mh = ARTICLE_HEADER.match(sline)
            if mh:
                flush_current()
                current_nr = norm_art_nr(mh.group(1))
                rest = mh.group(2)
                current_live = not bool(REPEAL_MARK.search(rest))
                current_lines = []
                continue
            if sline.startswith("##"):
                continue
            me = EMBEDDED_ARTICLE_HEADER.match(sline)
            if me and current_nr is not None:
                flush_current()
                current_nr = norm_art_nr(me.group(1))
                rest = me.group(2) or ""
                current_live = not bool(REPEAL_MARK.search(rest))
                current_lines = []
                continue
            if current_nr is not None:
                current_lines.append(line)

        flush_current()

    for nr, live, subs, _ in article_records:
        idx = len(act.nodes)
        act.nodes.append(NodeData(kind="clen", nr=nr, parent=0, live=live, subs=subs))
        if nr not in act.art_index:
            act.art_index[nr] = idx

    _, idx_to_code = build_balanced_tree(act.nodes)
    act.node_codes = idx_to_code

    # Skip cross-ref extraction on bilateral/international treaty ratification acts:
    # their bodies embed the translated treaty's own article numbers, not Slovenian statute refs.
    if is_rat:
        return act

    ordered_nrs = [r[0] for r in article_records]

    for art_pos, (site_nr, site_live, _, body) in enumerate(article_records):
        if not site_live or not body or "člen" not in body.lower():
            continue
        site_label = f"clen {site_nr}"

        for m in ART_REF_RE.finditer(body):
            after = body[m.end() : m.end() + 90]
            before = body[max(0, m.start() - 40) : m.start()]
            quote = body[max(0, m.start() - 25) : min(len(body), m.end() + 45)].replace("\n", " ").strip()

            odst = ""
            if m.group("odst_num"):
                odst = m.group("odst_num")
            elif m.group("odst_word"):
                odst = ORDINAL_WORDS.get(m.group("odst_word").lower(), "")

            raw_nums = re.findall(rf"({ART_NUM})\.", m.group("nums"), re.I)
            nums = [norm_art_nr(n) for n in raw_nums]
            if not nums:
                continue

            if EU_CUE.match(after):
                act.eu_ref_count += len(nums)
                continue

            if SELF_ACT_CUE.match(after):
                for nr in nums:
                    node_idx = act.art_index.get(nr)
                    pos = act.node_codes[node_idx] if node_idx is not None else 0
                    sub = odst if len(nums) == 1 else ""
                    act.irefs.append(IRefData(site=site_label, kind="clen", nr=nr, sub=sub, pos=pos, quote=quote))
                continue

            ext_target: Optional[str] = None
            for pat, target_id in EXTERNAL_TITLE_PATTERNS:
                m_ext = pat.match(after.lstrip())
                if m_ext:
                    tail = after.lstrip()[m_ext.end() : m_ext.end() + 30]
                    if target_id == act.act_id and re.match(r"^\s*\(Uradni\s+list\b", tail, re.I):
                        ext_target = "__HISTORICAL_PREDECESSOR__"
                    elif target_id == act.act_id and act.act_id == "ZAKO5050" and site_nr in ("377", "378", "379"):
                        ext_target = "__HISTORICAL_PREDECESSOR__"
                    else:
                        ext_target = target_id
                    break

            if ext_target == "__HISTORICAL_PREDECESSOR__":
                continue

            if ext_target is None and short_to_id:
                ms = re.match(r"^\s*(?:po\s+|iz\s+|v\s+)?([A-ZČŠŽ][A-ZČŠŽ0-9-]{2,14})\b", after)
                if ms:
                    cand = ms.group(1)
                    if cand in short_to_id:
                        tail = after[ms.end() : ms.end() + 25]
                        if short_to_id[cand] == act.act_id and re.match(r"^\s*\(Uradni\s+list\b", tail, re.I):
                            continue
                        ext_target = short_to_id[cand]

            if ext_target is not None:
                if ext_target == act.act_id:
                    for nr in nums:
                        node_idx = act.art_index.get(nr)
                        pos = act.node_codes[node_idx] if node_idx is not None else 0
                        sub = odst if len(nums) == 1 else ""
                        act.irefs.append(IRefData(site=site_label, kind="clen", nr=nr, sub=sub, pos=pos, quote=quote))
                else:
                    for nr in nums:
                        sub = odst if len(nums) == 1 else ""
                        act.erefs.append(ERefData(site=site_label, act_id=ext_target, kind="clen", nr=nr, sub=sub, quote=quote))
                continue

            if EXTERNAL_AFTER_CUE.match(after):
                continue

            if re.search(r"\b(?:sprememb\w*|dopolnitv\w*|razveljavitv\w*|črtan\w*)\s*$", before, re.I):
                continue

            # For high precision across 1,975 acts, only treat bare "N. člena" without "tega zakona"
            # as internal in Ustava (which rarely repeats "te ustave"); in other acts, require
            # explicit "tega zakona / zakonika / te uredbe" or relative ref to avoid false positives
            # from un-named external statutes or quoted amending clauses.
            if act.act_id == "USTA1":
                for nr in nums:
                    node_idx = act.art_index.get(nr)
                    pos = act.node_codes[node_idx] if node_idx is not None else 0
                    sub = odst if len(nums) == 1 else ""
                    act.irefs.append(IRefData(site=site_label, kind="clen", nr=nr, sub=sub, pos=pos, quote=quote))

        for m in REL_ART_RE.finditer(body):
            rel = m.group("rel").lower()
            quote = body[max(0, m.start() - 25) : min(len(body), m.end() + 40)].replace("\n", " ").strip()
            odst = ""
            if m.group("odst_num"):
                odst = m.group("odst_num")
            elif m.group("odst_word"):
                odst = ORDINAL_WORDS.get(m.group("odst_word").lower(), "")
            tgt_pos = art_pos - 1 if rel.startswith("prejšnj") else art_pos + 1
            if 0 <= tgt_pos < len(ordered_nrs):
                tgt_nr = ordered_nrs[tgt_pos]
                node_idx = act.art_index.get(tgt_nr)
                pos = act.node_codes[node_idx] if node_idx is not None else 0
                act.irefs.append(IRefData(site=site_label, kind="clen", nr=tgt_nr, sub=odst, pos=pos, quote=quote))
            else:
                act.irefs.append(IRefData(site=site_label, kind="clen", nr=f"({rel})", sub=odst, pos=0, quote=quote))

    return act


def fmt_node(n: NodeData) -> str:
    live_s = "true" if n.live else "false"
    return f"⟨{lean_str(n.kind)}, {lean_str(n.nr)}, nat_lit {n.parent}, {live_s}, {lean_str(n.subs)}⟩"


def fmt_tuple_list(items: List[Tuple[str, ...]]) -> str:
    if not items:
        return "[]"
    inner = ", ".join("(" + ", ".join(lean_str(x) for x in t) + ")" for t in items)
    return "[" + inner + "]"


def emit_index_lean(all_ids: List[str]) -> Tuple[str, Dict[str, int]]:
    sorted_ids = sorted(all_ids)
    tree, idx_to_code = build_balanced_tree(sorted_ids)
    id_to_code = {sorted_ids[i]: c for i, c in idx_to_code.items()}
    lines = [
        "-- Generated by tools/generate.py. Do not edit.",
        f"-- In-force Slovenian acts indexed on {SNAPSHOT_DATE}: {len(sorted_ids)} entries.",
        "import SiLaw.Basic",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0",
        "",
        "namespace SiLaw",
        "noncomputable section",
        f"def index : T String := {emit_tree(tree, lean_str)}",
        "end",
        "end SiLaw",
        "",
    ]
    return "\n".join(lines), id_to_code


def emit_data_shard(acts: List[ActData]) -> str:
    lines = [
        "-- Generated by tools/generate.py. Do not edit.",
        "import SiLaw.Basic",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0",
        "",
        "namespace SiLaw.D",
        "open SiLaw",
        "noncomputable section",
    ]
    for a in acts:
        tree, _ = build_balanced_tree(a.nodes)
        lines.append(f"def a_{a.act_id}_t : T Node := {emit_tree(tree, fmt_node)}")
        lines.append(
            f"def a_{a.act_id} : Act := "
            f"⟨{lean_str(a.act_id)}, {lean_str(a.kind)}, {lean_str(a.short_name)}, "
            f"{lean_str(a.title)}, {lean_str(a.in_force)}, a_{a.act_id}_t⟩"
        )
    lines.extend(["end", "end SiLaw.D", ""])
    return "\n".join(lines)


def emit_check_shard(
    shard_acts: List[ActData],
    acts_by_id: Dict[str, ActData],
    act_to_dshard: Dict[str, str],
    id_to_code: Dict[str, int],
) -> Tuple[str, List[dict]]:
    needed_dshards = set()
    for a in shard_acts:
        needed_dshards.add(act_to_dshard[a.act_id])
        for q in a.erefs:
            if q.act_id in act_to_dshard:
                needed_dshards.add(act_to_dshard[q.act_id])

    lines = [
        "-- Generated by tools/generate.py. Do not edit.",
        "import SiLaw.Basic",
        "import SiLaw.Index",
    ]
    for ds in sorted(needed_dshards):
        lines.append(f"import SiLaw.D.{ds}")
    lines.extend([
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0",
        "",
        "namespace SiLaw.C",
        "open SiLaw",
        "noncomputable section",
    ])

    fault_rows: List[dict] = []

    for a in shard_acts:
        if not a.irefs and not a.erefs:
            continue

        # Internal refs
        for ci in range(0, len(a.irefs), REF_CHUNK_SIZE):
            chunk_q = a.irefs[ci : ci + REF_CHUNK_SIZE]
            chunk_terms = []
            c_faults: List[Tuple[str, str, str]] = []
            c_rep: List[Tuple[str, str, str]] = []
            for q in chunk_q:
                chunk_terms.append(
                    f"⟨{lean_str(q.site)}, {lean_str(q.kind)}, {lean_str(q.nr)}, {lean_str(q.sub)}, [], nat_lit {q.pos}⟩"
                )
                node_idx = a.art_index.get(q.nr)
                if node_idx is None or q.pos == 0:
                    c_faults.append((q.site, q.kind, q.nr))
                    fault_rows.append({
                        "category": "internal_dangling",
                        "act_id": a.act_id,
                        "act_short": a.short_name,
                        "act_title": a.title,
                        "site": q.site,
                        "target_act": a.act_id,
                        "target_short": a.short_name,
                        "target_kind": q.kind,
                        "target_nr": q.nr,
                        "quote": q.quote,
                    })
                elif not a.nodes[node_idx].live:
                    c_rep.append((q.site, q.kind, q.nr))
                    fault_rows.append({
                        "category": "internal_repealed",
                        "act_id": a.act_id,
                        "act_short": a.short_name,
                        "act_title": a.title,
                        "site": q.site,
                        "target_act": a.act_id,
                        "target_short": a.short_name,
                        "target_kind": q.kind,
                        "target_nr": q.nr,
                        "quote": q.quote,
                    })
            k = ci // REF_CHUNK_SIZE
            lines.append(f"def a_{a.act_id}_int_{k} : List IRef := [{', '.join(chunk_terms)}]")
            lines.append(
                f"theorem a_{a.act_id}_int_{k}_faults : "
                f"intFaults D.a_{a.act_id} a_{a.act_id}_int_{k} = {fmt_tuple_list(c_faults)} := by decide +kernel"
            )
            lines.append(
                f"theorem a_{a.act_id}_int_{k}_repealed : "
                f"intRepealed D.a_{a.act_id} a_{a.act_id}_int_{k} = {fmt_tuple_list(c_rep)} := by decide +kernel"
            )

        # External refs
        if a.erefs:
            for ci in range(0, len(a.erefs), REF_CHUNK_SIZE):
                chunk_q = a.erefs[ci : ci + REF_CHUNK_SIZE]
                eref_terms = []
                ext_act_f: List[Tuple[str, str]] = []
                ext_node_f: List[Tuple[str, str, str, str]] = []
                ext_rep_f: List[Tuple[str, str, str, str]] = []
                for q in chunk_q:
                    ipos = id_to_code.get(q.act_id, 0)
                    tgt = acts_by_id.get(q.act_id)
                    if tgt is not None:
                        tgt_lean = f"D.a_{tgt.act_id}"
                        node_idx = tgt.art_index.get(q.nr)
                        pos = tgt.node_codes[node_idx] if node_idx is not None else 0
                    else:
                        tgt_lean = "Act.absent"
                        node_idx = None
                        pos = 0
                    eref_terms.append(
                        f"⟨{lean_str(q.site)}, {lean_str(q.act_id)}, nat_lit {ipos}, {tgt_lean}, "
                        f"{lean_str(q.kind)}, {lean_str(q.nr)}, {lean_str(q.sub)}, [], nat_lit {pos}⟩"
                    )
                    if ipos == 0 or tgt is None:
                        ext_act_f.append((q.site, q.act_id))
                        fault_rows.append({
                            "category": "external_act_missing",
                            "act_id": a.act_id,
                            "act_short": a.short_name,
                            "act_title": a.title,
                            "site": q.site,
                            "target_act": q.act_id,
                            "target_short": q.act_id,
                            "target_kind": q.kind,
                            "target_nr": q.nr,
                            "quote": q.quote,
                        })
                    elif node_idx is None or pos == 0:
                        ext_node_f.append((q.site, q.act_id, q.kind, q.nr))
                        fault_rows.append({
                            "category": "external_dangling",
                            "act_id": a.act_id,
                            "act_short": a.short_name,
                            "act_title": a.title,
                            "site": q.site,
                            "target_act": q.act_id,
                            "target_short": tgt.short_name,
                            "target_kind": q.kind,
                            "target_nr": q.nr,
                            "quote": q.quote,
                        })
                    elif not tgt.nodes[node_idx].live:
                        ext_rep_f.append((q.site, q.act_id, q.kind, q.nr))
                        fault_rows.append({
                            "category": "external_repealed",
                            "act_id": a.act_id,
                            "act_short": a.short_name,
                            "act_title": a.title,
                            "site": q.site,
                            "target_act": q.act_id,
                            "target_short": tgt.short_name,
                            "target_kind": q.kind,
                            "target_nr": q.nr,
                            "quote": q.quote,
                        })
                k = ci // REF_CHUNK_SIZE
                lines.append(f"def a_{a.act_id}_ext_{k} : List ERef := [{', '.join(eref_terms)}]")
                lines.append(
                    f"theorem a_{a.act_id}_ext_{k}_act_faults : "
                    f"extActFaults index a_{a.act_id}_ext_{k} = {fmt_tuple_list(ext_act_f)} := by decide +kernel"
                )
                lines.append(
                    f"theorem a_{a.act_id}_ext_{k}_node_faults : "
                    f"extNodeFaults index a_{a.act_id}_ext_{k} = {fmt_tuple_list(ext_node_f)} := by decide +kernel"
                )
                lines.append(
                    f"theorem a_{a.act_id}_ext_{k}_repealed : "
                    f"extRepealed index a_{a.act_id}_ext_{k} = {fmt_tuple_list(ext_rep_f)} := by decide +kernel"
                )

    lines.extend(["end", "end SiLaw.C", ""])
    return "\n".join(lines), fault_rows


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate Lean 4 formalisation of all Slovenian national laws.")
    ap.add_argument("--corpus", type=pathlib.Path, required=True, help="Path to lexifina/slovenia-law clone.")
    ap.add_argument("--ids", nargs="*", default=None, help="Optional subset of PISRS act IDs (default: all in-force acts).")
    args = ap.parse_args()

    catalog = load_act_catalog(args.corpus)
    selected_ids = sorted(catalog.keys()) if not args.ids else [x.upper() for x in args.ids if x.upper() in catalog]

    # Build unambiguous short-name map (e.g. ZGD-1, ZVOP-2, ZUP, KZ-1, ZDR-1, ZKP, ZPP...)
    # Restrict to short names with hyphen+digit or length >= 3 that are unique and ALL-CAPS/alnum
    short_counts = Counter(
        catalog[aid]["short_name"]
        for aid in catalog
        if catalog[aid]["short_name"] and re.match(r"^[A-ZČŠŽ][A-ZČŠŽ0-9-]{1,14}$", catalog[aid]["short_name"])
    )
    short_to_id: Dict[str, str] = {}
    for aid in selected_ids:
        sn = catalog[aid]["short_name"]
        if sn and short_counts[sn] == 1 and re.match(r"^[A-ZČŠŽ][A-ZČŠŽ0-9-]{2,14}$", sn):
            # Avoid generic words like "URS" collision? URS is unique; skip pure generic "RS" or "EU"
            if sn not in ("RS", "EU", "ES", "EGS", "UL", "UR"):
                short_to_id[sn] = aid

    short_names_re = None

    acts: List[ActData] = []
    for aid in selected_ids:
        acts.append(parse_act(args.corpus, catalog[aid], short_to_id, short_names_re))

    acts_by_id = {a.act_id: a for a in acts}

    # Clean old generated shards
    d_dir = ROOT / "SiLaw" / "D"
    c_dir = ROOT / "SiLaw" / "C"
    d_dir.mkdir(parents=True, exist_ok=True)
    c_dir.mkdir(parents=True, exist_ok=True)
    (ROOT / "results").mkdir(parents=True, exist_ok=True)
    for old in list(d_dir.glob("*.lean")) + list(c_dir.glob("*.lean")):
        old.unlink()

    index_src, id_to_code = emit_index_lean(list(catalog.keys()))
    (ROOT / "SiLaw" / "Index.lean").write_text(index_src, encoding="utf-8")

    # Emit sharded D modules
    d_shards: List[str] = []
    act_to_dshard: Dict[str, str] = {}
    for si in range(0, len(acts), SHARD_SIZE):
        shard_name = f"D{si // SHARD_SIZE:05d}"
        shard_acts = acts[si : si + SHARD_SIZE]
        for a in shard_acts:
            act_to_dshard[a.act_id] = shard_name
        (d_dir / f"{shard_name}.lean").write_text(emit_data_shard(shard_acts), encoding="utf-8")
        d_shards.append(shard_name)

    # Emit sharded C modules (only for acts that have refs)
    ref_acts = [a for a in acts if a.irefs or a.erefs]
    c_shards: List[str] = []
    all_faults: List[dict] = []
    for si in range(0, len(ref_acts), SHARD_SIZE):
        shard_name = f"C{si // SHARD_SIZE:05d}"
        shard_acts = ref_acts[si : si + SHARD_SIZE]
        c_src, shard_faults = emit_check_shard(shard_acts, acts_by_id, act_to_dshard, id_to_code)
        (c_dir / f"{shard_name}.lean").write_text(c_src, encoding="utf-8")
        c_shards.append(shard_name)
        all_faults.extend(shard_faults)

    root_lines = [
        "-- Generated by tools/generate.py. Root module.",
        "import SiLaw.Basic",
        "import SiLaw.Index",
    ]
    root_lines.extend(f"import SiLaw.D.{s}" for s in d_shards)
    root_lines.extend(f"import SiLaw.C.{s}" for s in c_shards)
    root_lines.append("")
    (ROOT / "SiLaw.lean").write_text("\n".join(root_lines), encoding="utf-8")

    # Compute summary counts
    counts = {
        "snapshot_date": SNAPSHOT_DATE,
        "indexed_acts_in_force": len(catalog),
        "formalised_acts": len(acts),
        "ratification_acts_skipped_refs": sum(1 for a in acts if a.is_ratification),
        "data_shards": len(d_shards),
        "check_shards": len(c_shards),
        "articles_total": sum(len(a.nodes) for a in acts),
        "articles_live": sum(sum(1 for n in a.nodes if n.live) for a in acts),
        "articles_repealed": sum(sum(1 for n in a.nodes if not n.live) for a in acts),
        "internal_refs_checked": sum(len(a.irefs) for a in acts),
        "external_refs_checked": sum(len(a.erefs) for a in acts),
        "eu_refs_detected": sum(a.eu_ref_count for a in acts),
        "faults": {
            "total": len(all_faults),
            "internal_dangling": sum(1 for r in all_faults if r["category"] == "internal_dangling"),
            "internal_repealed": sum(1 for r in all_faults if r["category"] == "internal_repealed"),
            "external_act_missing": sum(1 for r in all_faults if r["category"] == "external_act_missing"),
            "external_dangling": sum(1 for r in all_faults if r["category"] == "external_dangling"),
            "external_repealed": sum(1 for r in all_faults if r["category"] == "external_repealed"),
        },
    }
    (ROOT / "results" / "counts.json").write_text(json.dumps(counts, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    with (ROOT / "results" / "dangling-refs.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(
            f,
            fieldnames=["category", "act_id", "act_short", "act_title", "site", "target_act", "target_short", "target_kind", "target_nr", "quote"],
        )
        w.writeheader()
        w.writerows(all_faults)

    md_lines = [
        "# Kernel-proved reference faults (Republic of Slovenia)",
        "",
        f"Snapshot date: `{SNAPSHOT_DATE}`. Every fault below is part of a fault list proved exact by Lean 4 (`by decide +kernel`).",
        "",
        f"- **Acts formalised:** {counts['formalised_acts']:,}",
        f"- **Articles parsed:** {counts['articles_total']:,} ({counts['articles_live']:,} active, {counts['articles_repealed']:,} repealed)",
        f"- **References verified by Lean 4:** {counts['internal_refs_checked'] + counts['external_refs_checked']:,} ({counts['internal_refs_checked']:,} internal, {counts['external_refs_checked']:,} external)",
        f"- **Proved faults:** {counts['faults']['total']:,} ({counts['faults']['internal_dangling']} internal dangling, {counts['faults']['internal_repealed']} internal repealed, {counts['faults']['external_dangling']} external dangling, {counts['faults']['external_repealed']} external repealed)",
        "",
        "| Category | Act | Citing article | Target | Context snippet |",
        "| --- | --- | --- | --- | --- |",
    ]
    for r in all_faults:
        q_clean = r["quote"].replace("|", "\\|")
        tgt = f"{r['target_short']} (`{r['target_act']}`) {r['target_kind']} {r['target_nr']}"
        md_lines.append(f"| `{r['category']}` | {r['act_short']} (`{r['act_id']}`) | {r['site']} | {tgt} | {q_clean} |")
    md_lines.append("")
    (ROOT / "results" / "dangling-refs.md").write_text("\n".join(md_lines), encoding="utf-8")

    # Compact web data for the interactive visual explorer
    faults_by_act: Dict[str, int] = Counter(r["act_id"] for r in all_faults)
    web_data = {
        "counts": counts,
        "faults": all_faults,
        "acts": [
            {
                "id": a.act_id,
                "short": a.short_name,
                "title": a.title,
                "kind": a.kind,
                "inForce": a.in_force,
                "articles": len(a.nodes),
                "repealed": sum(1 for n in a.nodes if not n.live),
                "irefs": len(a.irefs),
                "erefs": len(a.erefs),
                "euRefs": a.eu_ref_count,
                "faults": faults_by_act.get(a.act_id, 0),
                "ratification": a.is_ratification,
            }
            for a in acts
        ],
    }
    (ROOT / "results" / "web-data.json").write_text(json.dumps(web_data, ensure_ascii=False), encoding="utf-8")

    print(json.dumps(counts, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
