"""AnTT Lemma Search: index AnTT declarations and search them by name and type.

Hoogle/Loogle-style search for AnTT, the proof assistant of Anthropic's Rattle.
Upstream AnTT has no search: docs/tooling.md says "`antt search` and
`antt around` do not exist" and docs/primer.md section 3 says "There is no
search by name or by statement" (use ripgrep). This tool fills that gap with a
text-level index of declaration heads -- no AnTT build required.

Declaration syntax handled (from antt/lib + docs/primer.md section 3):
  [marks] name [{levels}] : type          marks: instance pattern unfoldable
                                           abbrev axiom pub
  [pub] data|record Name [binders] : Type ... where
      constructor/field : type            (indented children)
  false true : Bool                       (several names, one signature)
  mod Name ... where                      (nested module block; qualifies names)
Signatures may wrap onto more-indented continuation lines.
"""
from __future__ import annotations

import argparse
import difflib
import html
import json
import os
import re
import sys
import time

MARKS = ("instance", "pattern", "unfoldable", "abbrev", "axiom", "pub")
# A declaration name: no whitespace / brackets / colon / equals. Covers
# snake_case, kebab-case, operator names (◌+◌), «escaped», unicode letters.
NAME = r"[^\s:(){}[\]=,;]+"
SIG_RE = re.compile(
    r"^(?P<indent>[ ]*)(?P<marks>(?:(?:" + "|".join(MARKS) + r")[ ]+)*)"
    r"(?P<names>" + NAME + r"(?:[ ]+" + NAME + r")*?)"
    r"(?:[ ]*\{[^}]*\})?[ ]*:[ ]?(?P<type>.*)$"
)
DATA_RE = re.compile(
    r"^(?P<indent>[ ]*)(?P<marks>(?:(?:" + "|".join(MARKS) + r")[ ]+)*)"
    r"(?P<kind>data|record)[ ]+(?P<name>" + NAME + r")(?P<rest>.*)$"
)
MOD_RE = re.compile(r"^(?P<indent>[ ]*)(?:pub[ ]+)?mod[ ]+(?P<name>\S+)(?P<rest>.*)$")
SKIP_HEADS = {"from", "use", "infix", "infixl", "infixr", "unfolding", "ruleset",
              "let", "where", "open", "import", "mutual", "private"}
PROP_HINTS = ("≡", "≢", "≤", "<", "↔", "∈", "¬", "IsSet", "IsProp", "Discrete")


LIB_PREFIX = {"lib": "std", "native": "native", "native-text": "native_text",
              "solver": "solver", "reals": "reals",
              "reals-classical": "reals_classical", "coded": "coded"}


def module_of(path: str) -> str:
    """Module name from path: .../lib/src/Nat/Fin.antt -> std.Nat.Fin.

    Uses the LAST `src` component; known AnTT library folders (lib/ is the
    `std` library per antt/lib/README.md) become a prefix so std.Nat and
    native.Nat do not collide. Other projects: .../src/Foo.antt -> Foo.
    """
    parts = [p for p in path.replace(os.sep, "/").split("/") if p not in ("", ".")]
    if "src" in parts:
        i = len(parts) - 1 - parts[::-1].index("src")
        prefix = LIB_PREFIX.get(parts[i - 1]) if i >= 1 else None
        parts = parts[i + 1:]
    else:
        prefix, parts = None, parts[-1:]
    if parts and parts[-1].endswith(".antt"):
        parts[-1] = parts[-1][:-5]
    mod = ".".join(p for p in parts if p)
    return f"{prefix}.{mod}" if prefix else mod


def _indent(line: str) -> int:
    return len(line) - len(line.lstrip(" "))


def _is_continuation(line: str, decl_indent: int, prev: str) -> bool:
    if not line.strip() or line.lstrip().startswith("--"):
        return False
    if _indent(line) <= decl_indent:
        return False
    s = line.strip()
    if s.startswith(("unfolding ", "where")) or s == "where":
        return False
    # continuation if previous line looks unfinished or this line starts
    # with an arrow/binder/operator
    if prev.rstrip().endswith(("→", ":", "(", "×", "⊎", "≡", ",", "where")):
        return True
    if s.startswith(("→", "(", "{", "×")):
        return True
    # indented type lines in lib are aligned well past the decl indent and
    # do not contain a top-level '=' equation for the declared name
    return _indent(line) >= decl_indent + 4 and not re.match(r"\S+[ ]+.*=[^=]", s)


def parse_file(path: str, display_path: str | None = None) -> list[dict]:
    try:
        with open(path, encoding="utf-8", errors="replace") as f:
            lines = f.read().splitlines()
    except OSError:
        return []
    module = module_of(display_path or path)
    decls: list[dict] = []
    # stack of (indent, qualified_prefix, kind) for mod blocks and data/record
    stack: list[tuple[int, str, str]] = []
    doc: list[str] = []
    i = 0
    while i < len(lines):
        line = lines[i]
        stripped = line.strip()
        if stripped.startswith("--"):
            doc.append(stripped[2:].strip())
            i += 1
            continue
        if not stripped:
            doc = []
            i += 1
            continue
        ind = _indent(line)
        while stack and ind <= stack[-1][0]:
            stack.pop()
        parent_indent = stack[-1][0] if stack else -2
        # declarations live at module level: top (0) or one step inside a block
        at_decl_level = ind == 0 or ind == parent_indent + 2
        prefix = stack[-1][1] if stack else module
        parent_kind = stack[-1][2] if stack else "module"

        m = MOD_RE.match(line)
        if m and "where" in m.group("rest"):
            name = m.group("name")
            qual = prefix if name == "_" else f"{prefix}.{name}"
            stack.append((ind, qual, "module"))
            doc = []
            i += 1
            continue
        if not at_decl_level:
            doc = []
            i += 1
            continue

        m = DATA_RE.match(line)
        if m:
            name, kind = m.group("name"), m.group("kind")
            sig = (name + m.group("rest")).strip()
            j = i
            while "where" not in sig and j + 1 < len(lines) and _indent(lines[j + 1]) > ind:
                j += 1
                sig += " " + lines[j].strip()
            sig = re.sub(r"\s+", " ", sig)
            sig = re.sub(r"\s*where\s*$", "", sig)
            decls.append(_decl(name, f"{prefix}.{name}", kind, sig, module,
                               display_path or path, i + 1, doc, m.group("marks")))
            stack.append((ind, f"{prefix}.{name}", kind))
            doc = []
            i = j + 1
            continue

        m = SIG_RE.match(line)
        if m:
            names = m.group("names").split()
            head = names[0]
            if head in SKIP_HEADS or head.startswith("--"):
                doc = []
                i += 1
                continue
            # reject equations masquerading via binder colons: name must not be
            # followed (in names) by a binder-like token and type must be non-trivial
            typ = m.group("type").strip()
            j = i
            prev = line
            while j + 1 < len(lines) and _is_continuation(lines[j + 1], ind, prev):
                j += 1
                prev = lines[j]
                typ += " " + lines[j].strip()
            typ = re.sub(r"\s+", " ", typ).strip()
            marks = m.group("marks").split()
            for name in names:
                if parent_kind in ("data", "record"):
                    kind = "constructor" if parent_kind == "data" else "field"
                elif "axiom" in marks:
                    kind = "axiom"
                elif "instance" in marks:
                    kind = "instance"
                elif any(h in typ for h in PROP_HINTS):
                    kind = "theorem"
                else:
                    kind = "def"
                decls.append(_decl(name, f"{prefix}.{name}", kind, typ, module,
                                   display_path or path, i + 1, doc, m.group("marks")))
            doc = []
            i = j + 1
            continue
        doc = []
        i += 1
    return decls


def _decl(name, qual, kind, sig, module, path, line, doc, marks):
    d = {"name": name, "qualified": qual, "kind": kind, "signature": sig,
         "module": module, "file": path, "line": line}
    if marks.strip():
        d["marks"] = marks.split()
    if doc:
        text = " ".join(doc).strip()
        if text and not text.lower().startswith(("copyright", "spdx", "released", "authors:")):
            d["doc"] = text[:300]
    return d


def build_index(dirs: list[str]) -> tuple[dict, dict]:
    decls, files = [], 0
    t0 = time.time()
    for root in dirs:
        if os.path.isfile(root) and root.endswith(".antt"):
            paths = [root]
        else:
            paths = []
            for dirpath, dirnames, filenames in os.walk(root, followlinks=True):
                dirnames[:] = [d for d in dirnames if not d.startswith(".")]
                paths += [os.path.join(dirpath, fn) for fn in sorted(filenames)
                          if fn.endswith(".antt")]
        for p in paths:
            files += 1
            decls.extend(parse_file(p))
    index = {"format": "antt-lemma-search/1", "sources": dirs,
             "declarations": decls}
    stats = {"files": files, "declarations": len(decls),
             "seconds": round(time.time() - t0, 2)}
    return index, stats


# ---------------- search ----------------

TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'-]*|[^\sA-Za-z0-9_]")


def tokens(text: str) -> list[str]:
    return TOKEN_RE.findall(text)


def _norm(name: str) -> str:
    return name.lower().replace("-", "_")


def _subsequence(needle: str, hay: str) -> bool:
    it = iter(hay)
    return all(c in it for c in needle)


def conclusion_head(sig: str) -> str:
    """Head symbol of the conclusion (text after the last top-level arrow)."""
    parts = re.split(r"→|->", sig)
    concl = parts[-1].strip().strip("()")
    toks = [t for t in tokens(concl) if re.match(r"[A-Za-z_]", t)]
    return toks[0] if toks else ""


def score(decl: dict, query: str) -> float:
    q = query.strip()
    name, qual, sig = decl["name"], decl["qualified"], decl["signature"]
    s = 0.0
    qn, nn, qln = _norm(q), _norm(name), _norm(qual)
    if q == name or q == qual:
        s += 100
    elif qn == nn or qn == qln:
        s += 95
    elif nn.startswith(qn) and " " not in q:
        s += 70
    elif qn in nn and " " not in q:
        s += 60 - min(20, len(nn) - len(qn))
    elif qn in qln and " " not in q:
        s += 45
    elif " " not in q and len(q) >= 3 and len(nn) <= 40 and _subsequence(qn, nn):
        s += 25 + 20 * difflib.SequenceMatcher(None, qn, nn).ratio()
    if " " not in q and qn in re.split(r"[_\-.]", nn):
        s += 12  # whole name segment, e.g. `comm` in add_comm
    # type-pattern / token search
    qtoks = [t for t in tokens(q) if t not in ("(", ")")]
    type_like = len(qtoks) >= 2 or any(t in q for t in ("→", "≡", "+"))
    # cheap prefilter before tokenising every signature (Mathlib-scale index)
    symbols = [t for t in qtoks if t != "_" and not re.match(r"[A-Za-z_]", t)]
    if type_like and symbols and not all(t in sig for t in symbols):
        type_like = False
    if type_like:
        stoks = tokens(sig)
        # ordered subsequence match with _ as wildcard
        pos, matched = 0, 0
        for qt in qtoks:
            while pos < len(stoks):
                st = stoks[pos]
                pos += 1
                if qt == "_" or qt == st or _norm(qt) == _norm(st):
                    matched += 1
                    break
        if matched:
            s += 55 * matched / len(qtoks)
            if matched == len(qtoks):
                s += 15
        # contiguous token run (wildcards match one token) + conclusion fit:
        # `_ + _ ≡ _ + _` should prefer add_comm over a long equation that
        # merely contains those tokens somewhere.
        def run_in(hay):
            for a in range(len(hay) - len(qtoks) + 1):
                if all(qt == "_" or _norm(qt) == _norm(hay[a + k])
                       for k, qt in enumerate(qtoks)):
                    return True
            return False
        if run_in(stoks):
            s += 25
        concl = tokens(re.split(r"→|->", sig)[-1])
        if concl and run_in(concl):
            s += 20 * min(1.0, len(qtoks) / len(concl))
        if re.sub(r"\s+", " ", sig).strip() == re.sub(r"\s+", " ", q).strip():
            s += 30
        # conclusion-head bonus
        if qtoks and _norm(conclusion_head(sig)) == _norm(qtoks[-1]):
            s += 10
    elif q and q[:1].isupper() and _norm(conclusion_head(sig)) == qn:
        s += 30
    if decl.get("doc") and qn in decl["doc"].lower():
        s += 5
    return s


def search(index: dict, query: str, limit: int = 20) -> list[dict]:
    scored = [(score(d, query), d) for d in index["declarations"]]
    hits = [(s, d) for s, d in scored if s > 0]
    hits.sort(key=lambda sd: (-sd[0], len(sd[1]["qualified"]), sd[1]["qualified"]))
    return [{"score": round(s, 1), **d} for s, d in hits[:limit]]


# ---------------- HTML export ----------------

def render_html(index: dict) -> str:
    data = json.dumps(index["declarations"], ensure_ascii=False).replace("</", "<\\/")
    return """<!DOCTYPE html><html lang="en"><head><meta charset="utf-8">
<title>AnTT Lemma Search — search AnTT &amp; Mathlib theorems by name and type</title>
<meta name="description" content="Hoogle-style lemma and theorem search for AnTT, the proof assistant of Anthropic's Rattle: search by name, type pattern, or conclusion.">
<style>body{font-family:system-ui,sans-serif;max-width:900px;margin:2em auto;padding:0 1em}
input{width:100%;font-size:1.2em;padding:.5em}code{background:#f4f4f4;padding:.1em .3em}
.hit{border-bottom:1px solid #ddd;padding:.6em 0}.sig{color:#333}.loc{color:#888;font-size:.85em}</style>
</head><body><h1>AnTT Lemma Search</h1>
<p>Search AnTT theorems and lemmas by name or type pattern (try <code>add_comm</code>,
<code>_ + _ ≡ _ + _</code>, <code>ℕ → ℕ</code>). Hoogle for Anthropic Rattle's proof assistant.</p>
<input id="q" placeholder="lemma name or type pattern…" autofocus><div id="out"></div>
<script>const D=__DATA__;
const q=document.getElementById('q'),out=document.getElementById('out');
function esc(s){return s.replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]))}
q.addEventListener('input',()=>{const v=q.value.trim().toLowerCase();if(!v){out.innerHTML='';return}
const toks=v.split(/\\s+/);
const hits=D.map(d=>{let s=0;const n=d.name.toLowerCase(),ql=d.qualified.toLowerCase(),sg=d.signature.toLowerCase();
if(n===v||ql===v)s+=100;else if(n.startsWith(v))s+=70;else if(n.includes(v))s+=60;else if(ql.includes(v))s+=45;
let m=0;for(const t of toks){if(t==='_'||sg.includes(t))m++}if(toks.length>1)s+=55*m/toks.length;
return[s,d]}).filter(x=>x[0]>0).sort((a,b)=>b[0]-a[0]).slice(0,50);
out.innerHTML=hits.map(([s,d])=>`<div class="hit"><b>${esc(d.qualified)}</b> <span class="loc">${esc(d.kind)} · ${esc(d.file)}:${d.line}</span><br><span class="sig">${esc(d.signature.slice(0,220))}</span></div>`).join('')||'<p>No hits.</p>'});
</script></body></html>""".replace("__DATA__", data)


# ---------------- CLI ----------------

def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        prog="antt-lemma-search",
        description="AnTT Lemma Search — search AnTT & Mathlib theorems by name "
                    "and type (Hoogle for Anthropic Rattle's proof assistant).")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p = sub.add_parser("index", help="index .antt files under directories")
    p.add_argument("dirs", nargs="+", help="directories (or .antt files) to index, "
                   "e.g. antt/lib/src; add antt/mathlib/src to include Mathlib")
    p.add_argument("-o", "--output", default="index.json")

    p = sub.add_parser("search", help="search an index by name or type pattern")
    p.add_argument("query")
    p.add_argument("--index", default="index.json")
    p.add_argument("--limit", type=int, default=20)
    p.add_argument("--format", choices=("text", "json"), default="text")

    p = sub.add_parser("html", help="export a single-file searchable HTML page")
    p.add_argument("--index", default="index.json")
    p.add_argument("-o", "--output", default="antt-lemma-search.html")

    args = ap.parse_args(argv)
    if args.cmd == "index":
        index, stats = build_index(args.dirs)
        with open(args.output, "w", encoding="utf-8") as f:
            json.dump(index, f, ensure_ascii=False, separators=(",", ":"))
        size = os.path.getsize(args.output)
        print(f"indexed {stats['declarations']} declarations from "
              f"{stats['files']} files in {stats['seconds']}s -> {args.output} "
              f"({size/1024:.0f} KiB)")
        return 0
    with open(args.index, encoding="utf-8") as f:
        index = json.load(f)
    if args.cmd == "html":
        with open(args.output, "w", encoding="utf-8") as f:
            f.write(render_html(index))
        print(f"wrote {args.output} ({len(index['declarations'])} declarations)")
        return 0
    hits = search(index, args.query, args.limit)
    if args.format == "json":
        print(json.dumps(hits, ensure_ascii=False, indent=1))
    else:
        for h in hits:
            sig = h["signature"]
            if len(sig) > 160:
                sig = sig[:157] + "…"
            print(f"{h['qualified']}  [{h['kind']}]  {h['file']}:{h['line']}")
            print(f"    {sig}")
        if not hits:
            print("no hits")
    return 0


if __name__ == "__main__":
    sys.exit(main())
