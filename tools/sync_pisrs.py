#!/usr/bin/env python3
"""Sync live PISRS updates (amended NPBs, newly in-force acts, newly repealed acts)
into a clean overlay directory `data/pisrs-overlay-2026-12-30/` without mutating
`.cache/slovenia-law`.
"""
from __future__ import annotations

import json
import pathlib
import re
import sys
import time
import urllib.request
from typing import Any, Dict, List

ROOT = pathlib.Path(__file__).resolve().parent.parent
CACHE = ROOT / ".cache" / "slovenia-law"
OVERLAY = ROOT / "data" / "pisrs-overlay-2026-12-30"
API = "https://pisrs.si/api"
UA = "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"

sys.path.insert(0, str(CACHE / "tools"))
import build as lex_build  # type: ignore

# Acts flagged as pending-change / awaiting-text / newly in-force in the 2026-12-29
# lexifina/slovenia-law PISRS freshness audit (excluding pure amending acts Z*-A/B/C...).
PENDING_EXISTING = [
    "ZAKO2008",  # SZ-1
    "ZAKO227",   # ZTPIU
    "ZAKO3130",  # ZOPA
    "ZAKO3225",  # ZDU-1
    "ZAKO365",   # ZGZH
    "ZAKO3721",  # Porostvo UL/UM/UP
    "ZAKO4291",  # ZGD-1
    "ZAKO541",   # ZKZ
    "ZAKO5706",  # ZRud-1
    "ZAKO5801",  # ZSRR-2
    "ZAKO6591",  # ZIJZ-1
    "ZAKO7086",  # ZJN-3
    "ZAKO7375",  # ZLD-1
    "ZAKO8381",  # ZZSISZ (repealed 2026-12-01)
    "ZAKO8899",  # PoZ
    "ZAKO9323",  # ZIPRS2627
    "ZAKO9338",  # ZDIUPZ
]

PENDING_NEW_IN_FORCE = [
    "ZAKO9331",  # ZSFZRB
    "ZAKO9457",  # Eurodac
    "ZAKO9493",  # ASEAN treaty ratification
    "ZAKO9497",  # EuroHPC
    "ZAKO9593",  # Fuel/food supply temporary measures
    "ZAKO9587",  # ZZUUIDO
    "ZAKO9526",  # CETA ratification
    "ZAKO9603",  # Rare diseases fund
    "ZAKO9628",  # Consumer credit (ZPotK-3 / new)
    "ZAKO9630",  # Internal market emergency framework
    "ZAKO9618",  # ZZSISZ-1 (replaces ZAKO8381)
    "ZAKO9611",  # ZIPRS2728
    "ZAKO9665",  # Hong Kong tax treaty ratification
    "ZAKO9616",  # MSKOP43 ratification
    "ZAKO9669",  # ZPDZV
    "ZAKO9578",  # 2TDK guarantee
]


def get_json(url: str) -> Any:
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=25) as r:
        return json.loads(r.read().decode("utf-8"))


def npb_num(name: str) -> int:
    if name == "Osnovni":
        return 0
    m = re.search(r"(\d+)", name)
    return int(m.group(1)) if m else 0


def pad_clen_filename(key: str) -> str:
    m = re.fullmatch(r"clen-(\d+)([a-zčšž]?)(.*)", key)
    if m:
        return f"clen-{int(m.group(1)):03d}{m.group(2)}{m.group(3)}.md"
    return f"{key}.md"


def walk_gazette_ids(node: Any, out: List[Dict[str, Any]]) -> None:
    if isinstance(node, list):
        for x in node:
            walk_gazette_ids(x, out)
    elif isinstance(node, dict):
        if "valueIdVira" in node:
            out.append(node)
        for v in node.values():
            if isinstance(v, (dict, list)):
                walk_gazette_ids(v, out)


def main() -> int:
    OVERLAY.mkdir(parents=True, exist_ok=True)
    acts_dir = OVERLAY / "acts"
    acts_dir.mkdir(parents=True, exist_ok=True)

    # 1. Check 2026-12-29 and 2026-12-30 gazettes for any brand-new ZAKO/USTA/USTZ
    extra_ids: List[str] = []
    gazette_notes: Dict[str, Any] = {}
    for dt in ("2026-12-29", "2026-12-30"):
        time.sleep(0.3)
        try:
            iss = get_json(f"{API}/uradni-list/izdaje-seznam?datumObjave={dt}")
            leaves: List[Dict[str, Any]] = []
            walk_gazette_ids(iss.get("data", {}), leaves)
            laws = [
                {
                    "id": x.get("valueIdVira"),
                    "title": x.get("valueString", ""),
                    "ul": x.get("valueStevilkaIzdaje", ""),
                }
                for x in leaves
                if str(x.get("valueIdVira", "")).startswith(("ZAKO", "USTA", "USTZ"))
            ]
            gazette_notes[dt] = {"total_items": len(leaves), "laws": laws}
            for lw in laws:
                aid = str(lw["id"])
                if aid not in PENDING_EXISTING and aid not in PENDING_NEW_IN_FORCE:
                    extra_ids.append(aid)
        except Exception as e:
            gazette_notes[dt] = {"error": str(e)}

    manifest: Dict[str, Any] = {
        "as_of": "2026-12-30",
        "gazette_check": gazette_notes,
        "repealed": [],
        "updated": [],
        "added": [],
        "skipped": [],
    }

    all_targets = (
        [(aid, "existing") for aid in PENDING_EXISTING]
        + [(aid, "new") for aid in PENDING_NEW_IN_FORCE]
        + [(aid, "gazette") for aid in extra_ids]
    )

    for aid, bucket in all_targets:
        time.sleep(0.3)
        try:
            resp = get_json(f"{API}/rezultat/zbirka/id/{aid}")
            d = resp.get("data") or {}
            ev = d.get("evidencniPodatki") or {}
            semafor = (ev.get("semafor") or {}).get("naziv") or ""
            short_name = (ev.get("kratica") or "").strip() or aid
            title = (ev.get("naslov") or "").strip() or aid
            velja_od = (ev.get("veljaOd") or "").strip()
            velja_do = (ev.get("veljaDo") or "").strip()

            if "neveljaven" in semafor.lower():
                manifest["repealed"].append({
                    "id": aid,
                    "short_name": short_name,
                    "title": title,
                    "semafor": semafor,
                    "velja_do": velja_do,
                })
                print(f"[REPEALED] {aid:10s} | {short_name:14s} | veljaDo={velja_do}")
                continue

            # Skip pure amending acts (Zakon o spremembah / dopolnitvah) if in new/gazette bucket
            if bucket in ("new", "gazette") and re.match(
                r"^Zakon\s+o\s+(?:sprememb|dopolnitv)", title, re.I
            ):
                manifest["skipped"].append({"id": aid, "reason": "amending-act", "title": title})
                print(f"[SKIP-AMEND] {aid:10s} | {short_name}")
                continue

            # Skip acts not yet in force on 2026-12-30
            if velja_od and velja_od > "2026-12-30":
                manifest["skipped"].append({"id": aid, "reason": f"in-force-{velja_od}", "title": title})
                print(f"[SKIP-FUTURE] {aid:10s} | {short_name} | veljaOd={velja_od}")
                continue

            npbs = (d.get("besedilo") or {}).get("npbVerzije") or []
            if not npbs:
                manifest["skipped"].append({"id": aid, "reason": "no-npb-text", "title": title})
                print(f"[NO-TEXT] {aid:10s} | {short_name}")
                continue

            latest = sorted(npbs, key=lambda v: npb_num(v.get("naziv", "")))[-1]
            npb_id = latest["id"]
            npb_name = latest.get("naziv", "Osnovni")

            time.sleep(0.3)
            npb_resp = get_json(f"{API}/rezultat/neuradno-precisceno-besedilo/{npb_id}")
            elements = npb_resp.get("data") or []
            if not elements:
                manifest["skipped"].append({"id": aid, "reason": "empty-npb", "title": title})
                print(f"[EMPTY-NPB] {aid:10s} | {short_name}")
                continue

            units = lex_build.read_version(elements)
            out_dir = acts_dir / aid
            if out_dir.exists():
                for p in out_dir.rglob("*"):
                    if p.is_file():
                        p.unlink()
            out_dir.mkdir(parents=True, exist_ok=True)
            (out_dir / "koncne").mkdir(exist_ok=True)

            clen_count = 0
            for key, u in units.items():
                rel = pad_clen_filename(key)
                target_path = out_dir / rel
                target_path.parent.mkdir(parents=True, exist_ok=True)
                target_path.write_text(u["text"], encoding="utf-8")
                if key.startswith("clen-"):
                    clen_count += 1

            rec = {
                "id": aid,
                "kind": "ustava" if aid.startswith("UST") else "zakon",
                "short_name": short_name,
                "title": title,
                "in_force": velja_od,
                "npb": npb_name,
                "npb_id": npb_id,
                "clen_files": clen_count,
                "rel_dir": f"acts/{aid}",
            }
            if bucket == "existing":
                manifest["updated"].append(rec)
                print(f"[UPDATED] {aid:10s} | {short_name:14s} | {npb_name:8s} | {clen_count} clen files")
            else:
                manifest["added"].append(rec)
                print(f"[ADDED]   {aid:10s} | {short_name:14s} | {npb_name:8s} | {clen_count} clen files")
        except Exception as e:
            manifest["skipped"].append({"id": aid, "reason": f"error: {e}"})
            print(f"[ERROR]   {aid:10s} | {e}")

    (OVERLAY / "manifest.json").write_text(
        json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    print(
        f"\nDone: {len(manifest['updated'])} updated, {len(manifest['added'])} added, "
        f"{len(manifest['repealed'])} repealed, {len(manifest['skipped'])} skipped."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
