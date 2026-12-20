#!/usr/bin/env python3
"""Build the formalization status tracker (docs/status/index.html).

Data sources, all in this repository:

* docs/Concordance/complete.tsv   -- the 447 numbered results of the book
* docs/Complete/<chapter>.md      -- every item of the book, by section, with
                                     links to earlier-paper results and to Lean
* docs/Complete/AD*.md, GB.md     -- earlier-paper results -> Lean declarations
                                     with the dependency-scan status
* docs/Complete/PRIORITIES.md     -- individual main statements and their scan
* docs/Concordance/scope.md       -- documented differences in scope
* paper/*.tex                     -- section structure and cross references
                                     (used for the dependency arrows)
* Masullo/**/*.lean               -- code statistics (static scan, no build)
* docs/status/ledger/*            -- the clause ledger: every numbered result split into the
                                     claims its printed statement makes, each graded against
                                     the Lean (exported with each release)

Run from anywhere:  python3 scripts/status/build_status.py [output.html]
"""
from __future__ import annotations

import collections
import csv
import datetime as dt
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DOCS = ROOT / "docs" / "Complete"
CONC = ROOT / "docs" / "Concordance"
TEX = ROOT / "paper" / "Arithmetic-Deformations-Complete.tex"
OUT = ROOT / "docs" / "status" / "index.html"
TEMPLATE = Path(__file__).with_name("template.html")
LEDGER = ROOT / "docs" / "status" / "ledger"
REPO_URL = "https://github.com/mccorvie/arithmetic-deformations-masullo"

CHAPTER_DOCS = ["I.1", "I.2", "I.3", "II.1", "II.2", "II.3", "III.1", "III.2",
                "III.3", "III.4", "IV.1", "IV.2", "A", "B"]
EARLIER_DOCS = ["ADI", "ADII", "ADIII", "ADIV", "GB"]
RESULT_KINDS = {"Theorem", "Proposition", "Lemma", "Corollary"}
CLEAR = "No gap found"

# The seven rows of the clause ledger, in display order (plus re-review, shown when not zero).
SEVEN = ["proved", "proved_literature", "proved_model", "stated_waiting", "stated_own",
         "stated_model_open", "partly_or_unstated", "awaiting_review"]

# The four statements checked by the comparator (Statements.lean / Main.lean). Shown as ★;
# they do not affect a result's status.
AUDITED = {
    "I.3.3.1.1": "Masullo.main_target",
    "II.1.4.3.2": "Masullo.adiv_3_2_2",
    "II.3.3.3.2": "Masullo.adiv_3_2_4",
    "II.3.7.1.2": "Masullo.adiv_5_1_2",
}

# Retired with the clause ledger: kept only for the citation-based fallback used when
# docs/status/ledger/ is absent. Results whose cited Lean declarations all pass the
# dependency scan, but where the guides say the main assertion is still open.
MAIN_CLAIM_OPEN = {
    "I.3.5.3.1": "COVERAGE.md: the period calculations leave the functorial comparison with AΩ open.",
    "I.3.2.4.1": "COVERAGE.md: the derived-category cocycle is proved; the higher compatibilities are not.",
    "I.1.6.4.3": "COVERAGE.md: requires a comparison with Habiro coefficients before Taylor expansion.",
    "I.1.7.2.1": "COVERAGE.md: requires a comparison with Habiro coefficients before Taylor expansion.",
    "I.3.2.1.4": "COVERAGE.md: also needs a derived limit of reductions and the étale/Zariski comparison as algebras.",
    "II.3.4.1.3": "COVERAGE.md: functoriality for arbitrary morphisms and compatibility with tensor products remain to check.",
    "I.3.3.1.1": "COVERAGE.md: the audited statement is a classical reduction step; the comparison of completed envelopes is not.",
    "II.3.3.3.2": "COVERAGE.md: identification with the canonical maps and the completed étale construction remain.",
    "II.3.7.1.2": "COVERAGE.md: identifying the totals with site cohomology and the global multiplicative equivalence remain.",
}

ROW_RE = re.compile(r'^\| (?:<a id="(r-[a-z0-9-]+)"></a>)?(\S+) \| (\d+|—)? ?\| (.*) \| (.*) \|\s*$')
LINK_RE = re.compile(r'\[([^\]]+)\]\(([A-Za-z]+)\.md#(r-[a-z0-9-]+)\)')
DECL_RE = re.compile(r'^\| \[`([^`]+)`\]\(\.\./\.\./([^#)]+)(?:#L(\d+))?\) \| ([^|]+?) \|\s*$')
KNOWN_STATUS = {"No gap found", "Open here", "Depends on a gap", "Literature assumption", "Uses literature assumption"}
WARNINGS: list[str] = []


def warn(msg: str) -> None:
    WARNINGS.append(msg)


def read(p: Path) -> list[str]:
    return p.read_text(encoding="utf-8").replace("\r\n", "\n").split("\n")


def section_of(number: str) -> str:
    parts = number.split(".")
    return ".".join(parts[:2] if parts[0] in ("A", "B") else parts[:3])


def chapter_of(number: str) -> str:
    parts = number.split(".")
    return parts[0] if parts[0] in ("A", "B") else ".".join(parts[:2])


# --------------------------------------------------------------------------
# Lean declaration tables in the guides
# --------------------------------------------------------------------------

def parse_decl_tables(lines, anchor_prefix):
    """Map anchor -> list of decl dicts; also anchor -> heading / complete refs."""
    blocks, meta = {}, {}
    cur = None
    for ln in lines:
        m = re.match(r'<a id="(' + anchor_prefix + r'[a-z0-9-]+)"></a>', ln)
        if m:
            cur = m.group(1)
            blocks.setdefault(cur, [])
            meta.setdefault(cur, {"heading": "", "complete": []})
            continue
        if cur is None:
            continue
        if ln.startswith("## ") or ln.startswith("### "):
            meta[cur]["heading"] = ln.lstrip("# ").strip()
        if ln.startswith("Complete · "):
            meta[cur]["complete"] = re.findall(r'\[([^\]]+)\]\(', ln)
        d = DECL_RE.match(ln)
        if ln.startswith("| [`") and not d and "Source" not in ln:
            warn(f"unparsed declaration row: {ln[:100]}")
        if d:
            if d.group(4).strip() not in KNOWN_STATUS:
                warn(f"unknown scan status {d.group(4).strip()!r} for {d.group(1)}")
            blocks[cur].append({"name": d.group(1), "file": d.group(2),
                                "line": int(d.group(3)) if d.group(3) else None,
                                "status": d.group(4).strip()})
    return blocks, meta


def parse_earlier():
    out = {}
    for doc in EARLIER_DOCS:
        blocks, meta = parse_decl_tables(read(DOCS / f"{doc}.md"), "r-")
        for a, decls in blocks.items():
            out[a] = {"paper": doc, "heading": meta[a]["heading"],
                      "complete": meta[a]["complete"], "decls": decls}
    return out


def parse_priorities():
    """Individual statements table: number -> list of (scope, decl)."""
    out = collections.defaultdict(list)
    for ln in read(DOCS / "PRIORITIES.md"):
        m = re.match(r'^\| \[([^\]]+)\]\([^)]*\) \| (.+?) \| \[`([^`]+)`\]\(\.\./\.\./([^#)]+)#L(\d+)\) \| (.+?) \|\s*$', ln)
        if m:
            out[m.group(1)].append({"scope": m.group(2), "name": m.group(3),
                                    "file": m.group(4), "line": int(m.group(5)),
                                    "status": m.group(6)})
    return out


def parse_scope():
    """scope.md: number -> {lean, compare} and additional related material."""
    scope, related = {}, {}
    for ln in read(CONC / "scope.md"):
        cells = [c.strip() for c in ln.strip().strip("|").split(" | ")]
        if len(cells) != 3 or not ln.startswith("| ["):
            continue
        nums = re.findall(r'\[((?:I|II|III|IV|A|B)\.[0-9.]+)\]', cells[0])
        earlier = re.findall(r'\[((?:ADI{1,3}|ADIV|GB) [0-9.]+)\]', cells[0])
        clean = lambda s: re.sub(r'\[([^\]]+)\]\([^)]*\)', r'\1', s).replace("<br>", " ")
        if earlier and nums:          # main ADII / ADIV tables
            for n in nums:
                scope[n] = {"earlier": earlier, "lean": clean(cells[1]),
                            "compare": clean(cells[2])}
        elif nums and earlier == [] and re.findall(r'(?:ADI{1,3}|ADIV|GB) [0-9.]+', cells[1]):
            related[nums[0]] = {"material": clean(cells[1]), "note": clean(cells[2])}
    return scope, related


# --------------------------------------------------------------------------
# Book items from the chapter guides
# --------------------------------------------------------------------------

def parse_chapters(earlier):
    items, section_titles = [], {}
    direct_blocks = {}
    for ch in CHAPTER_DOCS:
        lines = read(DOCS / f"{ch}.md")
        blocks, _ = parse_decl_tables(lines, "lean-r-")
        direct_blocks.update(blocks)
        heading = None
        for ln in lines:
            if ln.startswith("## ") and not ln.startswith("## Lean"):
                heading = ln[3:].strip()
                continue
            m = ROW_RE.match(ln)
            if not m or m.group(2) in ("Number",):
                continue
            anchor, number, page, mid, last = m.groups()
            if mid.startswith("---"):
                continue
            kind, _, title = mid.partition(" · ")
            has_lean = "[Lean](#lean-" in title
            title = re.sub(r'\s*·\s*\[Lean\]\([^)]*\)', '', title).strip()
            refs = [(lab, doc, a) for lab, doc, a in LINK_RE.findall(last)]
            item = {
                "number": number if number != "—" else None,
                "anchor": anchor, "chapter": ch, "page": int(page) if page and page.isdigit() else None,
                "kind": kind.strip(), "title": title, "earlier": [r[0] for r in refs],
                "earlier_anchors": [r[2] for r in refs], "direct": has_lean,
                "heading": heading,
            }
            if item["number"]:
                sec = section_of(item["number"])
                section_titles.setdefault(sec, heading)
            items.append(item)
    return items, section_titles, direct_blocks


# --------------------------------------------------------------------------
# TeX: section structure, item numbering and cross references
# --------------------------------------------------------------------------

ENV_NUMBERED = ["thm", "prop", "cor", "lemma", "caveat", "rem", "eg", "claim",
                "conj", "defin", "situation", "notation", "terminology", "construction"]
ROMAN = ["I", "II", "III", "IV", "V"]


def brace_arg(s: str, i: int) -> tuple[str, int]:
    """Return the {...} argument starting at s[i] == '{'."""
    depth, j = 0, i
    while j < len(s):
        if s[j] == "{":
            depth += 1
        elif s[j] == "}":
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
        j += 1
    return s[i + 1:], len(s)


def clean_tex(s: str) -> str:
    s = re.sub(r'\\unichar\{(\d+)\}', lambda m: chr(int(m.group(1))), s)
    s = re.sub(r'\\texorpdfstring\{((?:[^{}]|\{[^{}]*\})*)\}\{((?:[^{}]|\{[^{}]*\})*)\}', r'\2', s)
    s = re.sub(r"\\'([a-zA-Z])", lambda m: {"e": "é", "E": "É"}.get(m.group(1), m.group(1)), s)
    s = re.sub(r'\\v\{([A-Za-z])\}', lambda m: {"C": "Č", "c": "č"}.get(m.group(1), m.group(1)), s)
    s = s.replace("--", "–").replace("~", " ")
    s = re.sub(r'\\label\{[^}]*\}', '', s)
    s = re.sub(r'\\[a-zA-Z]+\*?', '', s)
    return re.sub(r'[{}$]', '', s).strip()


def parse_tex(tsv_rows):
    raw = read(TEX)
    lines = [re.sub(r'(?<!\\)%.*', '', ln) for ln in raw]
    part_idx, in_appendix, app_idx = 0, False, 0
    chapter = section = subsection = thm = 0
    cur_chapter = cur_section = None
    sections = collections.OrderedDict()   # number -> {title, line, chapter}
    chapters = collections.OrderedDict()
    labels = {}                            # label -> (section, item number or None)
    env_stack = []                         # list of (env, item number)
    last_item = None
    item_lines = {}                        # item number -> tex line
    refs = []                              # (line, from_section, from_item, label)
    tok = re.compile(r'\\(part|chapter|section|subsection|begin|end|label|ref|eqref|appendix)\b(\*)?')
    for lineno, ln in enumerate(lines, 1):
        for m in tok.finditer(ln):
            cmd, star = m.group(1), m.group(2)
            rest_i = m.end()
            if cmd == "appendix":
                in_appendix = True
                continue
            if cmd in ("part", "chapter", "section", "subsection"):
                j = rest_i
                if j < len(ln) and ln[j] == "[":
                    j = ln.index("]", j) + 1
                title = ""
                if j < len(ln) and ln[j] == "{":
                    title, _ = brace_arg(ln, j)
                if cmd == "part":
                    if star:
                        in_appendix = True
                        cur_chapter = None
                    else:
                        part_idx += 1
                        chapter = 0
                        cur_chapter = None
                elif cmd == "chapter":
                    if star:
                        cur_chapter = None
                        continue
                    if in_appendix:
                        app_idx += 1
                        cur_chapter = "ABCDEFG"[app_idx - 1]
                    else:
                        chapter += 1
                        cur_chapter = f"{ROMAN[part_idx - 1]}.{chapter}"
                    chapters[cur_chapter] = {"title": clean_tex(title), "line": lineno}
                    section = subsection = thm = 0
                    cur_section = None
                elif cmd == "section":
                    if star or cur_chapter is None:
                        cur_section = None
                        continue
                    section += 1
                    subsection = thm = 0
                    cur_section = f"{cur_chapter}.{section}"
                    sections[cur_section] = {"title": clean_tex(title), "line": lineno,
                                             "chapter": cur_chapter}
                elif cmd == "subsection":
                    if not star and cur_section:
                        subsection += 1
                        thm = 0
                continue
            if cmd == "begin":
                if rest_i < len(ln) and ln[rest_i] == "{":
                    env, _ = brace_arg(ln, rest_i)
                    if env in ENV_NUMBERED and cur_section:
                        thm += 1
                        num = f"{cur_section}.{subsection}.{thm}"
                        env_stack.append((env, num))
                        last_item = num
                        item_lines[num] = lineno
                    elif env == "proof":
                        env_stack.append(("proof", last_item))
                    elif env.rstrip("*") in ENV_NUMBERED or env == "expectation":
                        env_stack.append((env, None))
                continue
            if cmd == "end":
                if rest_i < len(ln) and ln[rest_i] == "{":
                    env, _ = brace_arg(ln, rest_i)
                    if env_stack and env_stack[-1][0] == env:
                        env_stack.pop()
                continue
            if cmd in ("label", "ref", "eqref"):
                if rest_i < len(ln) and ln[rest_i] == "{":
                    arg, _ = brace_arg(ln, rest_i)
                    if cmd == "label":
                        item = env_stack[-1][1] if env_stack and env_stack[-1][0] != "proof" else None
                        labels[arg] = (cur_section, item)
                    elif cur_section and env_stack:
                        refs.append((lineno, cur_section, env_stack[-1][1], arg))
    # Validate the computed numbering against complete.tsv.
    by_line = {v: k for k, v in item_lines.items()}
    mismatches = [(r["number"], by_line.get(int(r["tex_line"]))) for r in tsv_rows
                  if by_line.get(int(r["tex_line"])) != r["number"]]
    # Section-level and item-level dependency edges.
    sec_edges = collections.Counter()
    item_edges = collections.defaultdict(set)
    for _, src_sec, src_item, lab in refs:
        if lab not in labels:
            continue
        tgt_sec, tgt_item = labels[lab]
        if tgt_sec and tgt_sec != src_sec:
            sec_edges[(tgt_sec, src_sec)] += 1      # prerequisite -> dependent
        if src_item and tgt_item and src_item != tgt_item:
            item_edges[src_item].add(tgt_item)
    return {"sections": sections, "chapters": chapters, "sec_edges": sec_edges,
            "item_edges": item_edges, "item_lines": item_lines,
            "mismatches": mismatches, "n_refs": len(refs)}


# --------------------------------------------------------------------------
# Lean statistics (static)
# --------------------------------------------------------------------------

DECL_KW = re.compile(
    r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|partial|unsafe|nonrec|meta)\s+)*'
    r'(theorem|lemma|def|abbrev|instance|structure|class|inductive|standard_result|axiom|opaque|example)\b')


def strip_lean(text: str) -> tuple[str, int]:
    """Remove comments and string literals; return code and comment line count."""
    out, i, n, depth = [], 0, len(text), 0
    comment_chars = []
    while i < n:
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            comment_chars.append((i, j))
            i = j
            continue
        if text.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and text.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
            continue
        if text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('""')
            i = j + 1
            continue
        out.append(text[i])
        i += 1
    return "".join(out), 0


def area_of(rel: str) -> str:
    p = rel.split("/")
    if p[0] != "Masullo":
        return "Comparator targets"
    return {"GeneralBases": "General bases",
            "PartI": "Part I · Global q-crystalline cohomology",
            "PartII": "Part II · Global prismatic cohomology",
            "PartIII": "Part III · Global Lubin–Tate structures",
            "PartIV": "Part IV · Arithmetic crystals",
            "AppendixA": "Appendix A · Global q-de Rham cohomology",
            "AppendixB": "Appendix B · Borger–de Smit Jugendtraum",
            "Supplement": "Supplement (earlier material outside the printed results)",
            "Foundations": "Foundations",
            "ForMathlib": "ForMathlib (upstreamable)",
            "Bridges": "Bridges (Stacks project)",
            "Meta": "Meta"}.get(p[1], "Other")


def lean_stats():
    files = sorted((ROOT / "Masullo").rglob("*.lean"))
    files += [ROOT / f for f in ("Statements.lean", "Main.lean", "Challenge.lean")]
    tot = collections.Counter()
    kinds = collections.Counter()
    areas = collections.defaultdict(collections.Counter)
    sorry_files = []
    for f in files:
        rel = f.relative_to(ROOT).as_posix()
        text = f.read_text(encoding="utf-8")
        code, _ = strip_lean(text)
        raw_lines = text.split("\n")
        code_lines = code.split("\n")
        n_lines = len(raw_lines) - (1 if text.endswith("\n") else 0)
        n_blank = sum(1 for l in raw_lines if not l.strip())
        n_code = sum(1 for l in code_lines if l.strip())
        a = areas[area_of(rel)]
        a["files"] += 1
        a["lines"] += n_lines
        a["code"] += n_code
        tot["files"] += 1
        tot["lines"] += n_lines
        tot["code"] += n_code
        tot["blank"] += n_blank
        n_sorry = len(re.findall(r'(?<![\w.])sorry(?![\w])', code))
        n_admit = len(re.findall(r'(?<![\w.])admit(?![\w])', code))
        if n_sorry and "Challenge.lean" not in rel:
            sorry_files.append((rel, n_sorry))
            a["sorry"] += n_sorry
            tot["sorry"] += n_sorry
        tot["admit"] += n_admit
        for l in code_lines:
            m = DECL_KW.match(l)
            if m:
                k = m.group(1)
                k = "theorem" if k == "lemma" else k
                kinds[k] += 1
                a[k] += 1
    tot["comment"] = tot["lines"] - tot["code"] - tot["blank"]
    return {"totals": dict(tot), "kinds": dict(kinds),
            "areas": {k: dict(v) for k, v in sorted(areas.items(), key=lambda kv: -kv[1]["lines"])},
            "sorry_files": sorted(sorry_files, key=lambda x: -x[1])}


def git_info():
    def g(*args):
        try:
            return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()
        except Exception:
            return ""
    # Do the Lean sources still match the hashes recorded when the guides were generated?
    import hashlib
    ok = bad = 0
    for ln in (ROOT / "LEAN_SOURCE_SHA256").read_text().splitlines():
        if not ln.strip():
            continue
        h, f = ln.split(None, 1)
        p = ROOT / f.strip()
        if p.exists() and hashlib.sha256(p.read_bytes()).hexdigest() == h:
            ok += 1
        else:
            bad += 1
    # A release can include the tracker and Lean sources in the same commit.
    # In that case HEAD still points to the preceding release.
    current = g("show", "HEAD:SOURCE_REVISION") == (ROOT / "SOURCE_REVISION").read_text().strip()
    return {"head": g("rev-parse", "--short", "HEAD") if current else None,
            "date": g("log", "-1", "--format=%cI") if current else None,
            "branch": g("rev-parse", "--abbrev-ref", "HEAD") or "main",
            "hash_ok": ok, "hash_bad": bad,
            "commits": g("rev-list", "--count", "HEAD") if current else None,
            "source_revision": (ROOT / "SOURCE_REVISION").read_text().strip()[:12]}


# --------------------------------------------------------------------------
# Clause ledger
# --------------------------------------------------------------------------

def load_ledger():
    """docs/status/ledger/: per clause its row, per result its rollup; None if absent."""
    if not (LEDGER / "meta.json").exists():
        return None
    meta = json.loads((LEDGER / "meta.json").read_text(encoding="utf-8"))
    rows = collections.defaultdict(collections.Counter)
    for r in csv.DictReader(open(LEDGER / "clauses.tsv", encoding="utf-8"), delimiter="\t"):
        if r["row"] not in SEVEN:
            warn(f"ledger: unknown row {r['row']!r} for {r['number']} {r['clause']}")
        rows[r["number"]][r["row"]] += 1
    rollup = {r["number"]: r["rollup"] for r in
              csv.DictReader(open(LEDGER / "results.tsv", encoding="utf-8"), delimiter="\t")}
    if sum(sum(c.values()) for c in rows.values()) != meta["clauses"]:
        warn("ledger: clauses.tsv does not match meta.json")
    return {"meta": meta, "rows": rows, "rollup": rollup}


def block_of(number: str) -> str:
    head = number.split(".")[0]
    return {"A": "appA", "B": "appB"}.get(head, "main")


# --------------------------------------------------------------------------
# Assemble
# --------------------------------------------------------------------------

def classify(decls, number):
    if not decls:
        return "none"
    clear = sum(d["status"] == CLEAR for d in decls)
    if clear == len(decls):
        return "partial" if number in MAIN_CLAIM_OPEN else "done"
    return "partial" if clear else "open"


def main():
    tsv_rows = list(csv.DictReader(open(CONC / "complete.tsv", encoding="utf-8"), delimiter="\t"))
    tsv = {r["number"]: r for r in tsv_rows}
    earlier = parse_earlier()
    prio = parse_priorities()
    scope, related = parse_scope()
    items, doc_sec_titles, direct_blocks = parse_chapters(earlier)
    tex = parse_tex(tsv_rows)
    ledger = load_ledger()
    if ledger is None:
        warn("no clause ledger in docs/status/ledger/: statuses fall back to docstring citations")

    all_decls = {}
    for it in items:
        num = it["number"]
        decls = {}
        src = collections.defaultdict(list)
        if it["anchor"] and ("lean-" + it["anchor"]) in direct_blocks:
            for d in direct_blocks["lean-" + it["anchor"]]:
                decls[d["name"]] = d
                src[d["name"]].append("book")
        for a, lab in zip(it["earlier_anchors"], it["earlier"]):
            for d in earlier.get(a, {}).get("decls", []):
                decls.setdefault(d["name"], d)
                src[d["name"]].append(lab)
        for p in prio.get(num, []):
            decls.setdefault(p["name"], {k: p[k] for k in ("name", "file", "line", "status")})
            src[p["name"]].append("main")
        for d in decls.values():
            all_decls[d["name"]] = d["status"]
        if ledger is None:
            status = classify(list(decls.values()), num) if it["kind"] in RESULT_KINDS else (
                "none" if not decls else classify(list(decls.values()), num))
        elif it["kind"] in RESULT_KINDS:
            status = ledger["rollup"].get(num, "none")
        else:
            status = ""   # definitions, examples and remarks have no clause grades
        crow = ledger["rows"].get(num, collections.Counter()) if ledger and it["kind"] in RESULT_KINDS else {}
        r = tsv.get(num or "")
        it.update({
            "status": status,
            "n_decls": len(decls),
            "n_clear": sum(d["status"] == CLEAR for d in decls.values()),
            "decls": [[d["name"], d["file"], d["line"], d["status"], src[d["name"]]]
                      for d in sorted(decls.values(), key=lambda d: (d["status"] == CLEAR, d["name"]))],
            "main": [[p["scope"], p["name"], p["status"]] for p in prio.get(num, [])],
            "scope": scope.get(num), "related": related.get(num),
            "audited": AUDITED.get(num),
            "claim_open": MAIN_CLAIM_OPEN.get(num) if ledger is None else None,
            "rows": {k: crow[k] for k in SEVEN if crow.get(k)} if ledger else {},
            "tex": [int(r["tex_line"]), int(r["tex_end"])] if r else (
                [tex["item_lines"][num], tex["item_lines"][num]] if num in tex["item_lines"] else None),
            "uses": sorted(tex["item_edges"].get(num, [])) if num else [],
            "result": it["kind"] in RESULT_KINDS,
        })
        for k in ("earlier_anchors", "anchor", "direct"):
            it.pop(k)

    # Sections and chapters
    sections = []
    for sec, info in tex["sections"].items():
        its = [i for i in items if i["number"] and section_of(i["number"]) == sec]
        res = [i for i in its if i["result"]]
        c = collections.Counter(i["status"] for i in res)
        sections.append({
            "id": sec, "chapter": info["chapter"],
            "title": doc_sec_titles.get(sec) or info["title"], "tex_line": info["line"],
            "n_items": len(its), "n_results": len(res),
            "done": c["done"], "partial": c["partial"], "open": c["open"], "none": c["none"],
            "audited": sum(1 for i in res if i["audited"]),
            "n_decls": sum(i["n_decls"] for i in its),
            "n_clauses": sum(sum(i["rows"].values()) for i in res),
            "rows": {k: sum(i["rows"].get(k, 0) for i in res) for k in SEVEN},
        })
    chapters = [{"id": k, "title": v["title"], "part": k.split(".")[0]} for k, v in tex["chapters"].items()]
    edges = [[a, b, w] for (a, b), w in sorted(tex["sec_edges"].items())]

    # Compact the declaration lists: file paths -> index into a table.
    files = sorted({d[1] for i in items for d in i["decls"]})
    fidx = {f: k for k, f in enumerate(files)}
    for i in items:
        i["decls"] = [[d[0], fidx[d[1]], d[2], d[3], d[4]] for d in i["decls"]]

    res_items = [i for i in items if i["result"]]
    summary = collections.Counter(i["status"] for i in res_items)
    clause_blocks = None
    if ledger:
        clause_blocks = {}
        for b in ("all", "main", "appA", "appB"):
            sel = [i for i in res_items if b == "all" or block_of(i["number"]) == b]
            clause_blocks[b] = {k: sum(i["rows"].get(k, 0) for i in sel) for k in SEVEN}
            clause_blocks[b]["clauses"] = sum(clause_blocks[b][k] for k in SEVEN)
        if clause_blocks["all"]["clauses"] != ledger["meta"]["clauses"]:
            warn(f"ledger: {clause_blocks['all']['clauses']} clauses on book results, "
                 f"{ledger['meta']['clauses']} in the ledger")
        missing = {i["number"] for i in res_items} - set(ledger["rollup"])
        if missing:
            warn(f"ledger: {len(missing)} numbered results have no ledger entry, e.g. {sorted(missing)[:3]}")

    # Sanity checks: these catch most breakage after a reorganisation.
    for f in files:
        if not (ROOT / f).exists():
            warn(f"linked Lean file does not exist: {f}")
    known = {i["number"] for i in items if i["number"]}
    for n in list(AUDITED) + list(MAIN_CLAIM_OPEN):
        if n not in known:
            warn(f"AUDITED/MAIN_CLAIM_OPEN refers to unknown result {n}")
    if len(res_items) != len(tsv_rows):
        warn(f"{len(res_items)} numbered results in the chapter guides but {len(tsv_rows)} in complete.tsv")
    if tex["mismatches"]:
        warn(f"{len(tex['mismatches'])} TeX numbering mismatches, e.g. {tex['mismatches'][:3]}")
    lean = lean_stats()
    if "Other" in lean["areas"]:
        warn(f"{lean['areas']['Other']['files']} Lean files fall in area 'Other'; extend area_of()")
    gi = git_info()
    if gi["hash_bad"]:
        warn(f"{gi['hash_bad']} files differ from LEAN_SOURCE_SHA256; gap statuses may be stale")
    nonres = collections.Counter(i["kind"] for i in items if not i["result"])
    decl_status = collections.Counter(all_decls.values())
    data = {
        "generated": dt.datetime.now().astimezone().isoformat(timespec="minutes"),
        "repo": REPO_URL, "git": gi,
        "summary": {"results": len(res_items), **summary,
                    "audited": len(AUDITED), "items": len(items),
                    "with_earlier": sum(1 for i in res_items if i["earlier"]),
                    "nonresult_kinds": dict(nonres),
                    "nonresult_linked": sum(1 for i in items if not i["result"] and i["n_decls"])},
        "decl_status": dict(decl_status), "n_cited_decls": len(all_decls),
        "chapters": chapters, "sections": sections, "edges": edges,
        "items": items, "files": files, "lean": lean,
        "overrides": MAIN_CLAIM_OPEN if ledger is None else {}, "audited": AUDITED,
        "ledger": ({**ledger["meta"], "blocks": clause_blocks,
                    "settled": clause_blocks["all"]["proved"] + clause_blocks["all"]["proved_literature"]}
                   if ledger else None),
        "tex_check": {"mismatches": tex["mismatches"][:20], "n_mismatch": len(tex["mismatches"]),
                      "n_refs": tex["n_refs"]},
    }
    out = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else OUT
    out.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    html = TEMPLATE.read_text(encoding="utf-8").replace("/*__DATA__*/null", payload)
    out.write_text(html, encoding="utf-8")
    (out.parent / "status.json").write_text(json.dumps(data, ensure_ascii=False, indent=1), encoding="utf-8")
    print(f"wrote {out} ({len(html)//1024} KB)")
    print("results:", dict(summary), "of", len(res_items))
    if ledger:
        print("clauses:", clause_blocks["all"], "· open theorems waited on:", ledger["meta"]["open_waited_on"])
    print("tex numbering mismatches:", len(tex["mismatches"]), tex["mismatches"][:8])
    print("sections:", len(sections), "edges:", len(edges))
    for w in WARNINGS:
        print("WARNING:", w)
    if not WARNINGS:
        print("all consistency checks passed")


if __name__ == "__main__":
    main()
