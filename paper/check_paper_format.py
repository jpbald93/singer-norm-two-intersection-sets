#!/usr/bin/env python3
"""Format gate for the house format (G1 reimplementation, adapted for a paper with no Lean tree).
Writes records/FORMAT_CHECK.log and prints a verdict per row."""
import re, sys, subprocess, os, pathlib
HERE = pathlib.Path(__file__).resolve().parent
REC = HERE.parent/"records"
md = (HERE/"PAPER.md").read_text()
tex = (HERE/"paper.tex").read_text()
pdf = HERE/"paper.pdf"
rows = []
def row(name, verdict, detail=""):
    rows.append((name, verdict, detail)); print(f"{verdict:8s} {name}" + (f" — {detail}" if detail else ""))

front = "\n".join(md.split("\n")[:12]) + re.search(r"\\date\{[^}]*\}", tex).group(0)
m = re.search(r"draft\s*v\s*\d|version\s*\d", front, re.I)
row("no version token", "FAIL" if m else "ok", m.group(0) if m else "date only")

a = re.search(r"^## Abstract\s*\n(.*?)(?=^## )", md, re.S|re.M)
words = len(re.findall(r"[A-Za-z][A-Za-z'-]*|\$[^$]*\$", a.group(1)))
row("abstract word count", "ok" if 180 <= words <= 250 else "FAIL", str(words))

nsec = len(re.findall(r"\\section\{", tex)); nstar = len(re.findall(r"\\section\*\{", tex))
row("numbered section count", "ok" if nsec == 13 else "FAIL", f"{nsec} numbered, {nstar} unnumbered ({', '.join(re.findall(r'\\section\*\{([^}]*)', tex))})")

refs = len(re.findall(r"\\bibitem", tex))
row("reference count", "ok" if refs >= 10 else "FAIL", str(refs))

try:
    pc = subprocess.run(["pdfinfo", str(pdf)], capture_output=True, text=True).stdout
    pages = re.search(r"Pages:\s+(\d+)", pc).group(1)
except Exception:
    pages = "?"
row("page count", "reported", pages)

title = re.search(r"\\title\{(.*?)\}\n", tex, re.S).group(1)
tlen = len(title)
row("title length", "ok" if tlen <= 130 else "WARN", f"{tlen} characters")

# no claim of machine or formal verification
bad = [s for s in ["machine-checked", "formally verified", "kernel-checked", "verified in Lean", "checked by Lean"]
       if s in md and not re.search(r"\b(not|no|never|nothing)\b", md[max(0, md.index(s)-90):md.index(s)], re.I)]
lean_claim = re.search(r"(is|was|has been) (formally )?verified (in|by) (Lean|Coq)", md, re.I)
row("no claim of formal verification", "FAIL" if (bad or lean_claim) else "ok",
    "; ".join(bad) if bad else ("negated occurrences only" if "formal" in md else "no occurrence"))

# peer review claim
pr = [m.start() for m in re.finditer(r"peer[- ]review", md)]
overclaim = [i for i in pr if "not " not in md[max(0,i-30):i] and "never" not in md[max(0,i-40):i]]
row("no claim of peer review", "FAIL" if overclaim else "ok", f"{len(pr)} mention(s), all negated" if pr else "none")

# the hand-check clause: present at the strength the author confirmed (DM 2026-12-06T19:58Z, id 15561382)
hc = re.search(r"checked each numbered statement", tex, re.I)
row("hand-check clause present (author confirmed 2026-12-06T19:58Z)", "ok" if hc else "FAIL",
    "present" if hc else "absent")

ai = re.search(r"\\section\*\{Acknowledgements and use of AI\}(.*?)\\section|\\section\*\{Acknowledgements and use of AI\}(.*?)\\begin\{thebibliography\}", tex, re.S)
body_ai = (ai.group(1) or ai.group(2)) if ai else ""
row("AI paragraph present", "ok" if body_ai.strip() else "FAIL", f"{len(body_ai.split())} words")

row("no \\PH placeholders", "ok" if "\\PH{" not in tex else "FAIL")

txt = subprocess.run(["pdftotext","-layout",str(pdf),"-"],capture_output=True,text=True).stdout
row("no unresolved references in the PDF", "ok" if "??" not in txt else "FAIL",
    f"{txt.count('??')} '??'" if "??" in txt else "")
row("no missing glyphs in the log",
    "ok" if "Missing character" not in (HERE/"paper.log").read_text() else "FAIL")
# xelatex in nonstopmode skips an undefined macro and prints the PDF without it; the glyph check does not see it
log = (HERE/"paper.log").read_text()
row("no undefined control sequence in the log",
    "ok" if "Undefined control sequence" not in log else "FAIL",
    f"{log.count('Undefined control sequence')} undefined" if "Undefined control sequence" in log else "")

mine = [r for r in rows if r[1] == "FAIL"]
REC.mkdir(exist_ok=True)
(REC/"FORMAT_CHECK.log").write_text("\n".join(f"{v:8s} {n}" + (f" — {d}" if d else "") for n,v,d in rows) + "\n")
print("\nfails:", len(mine))
sys.exit(1 if mine else 0)
