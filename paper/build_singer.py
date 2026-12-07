#!/usr/bin/env python3
"""PAPER.md -> paper.tex -> paper.pdf for the Singer-norm paper (house format).
Steps: strip the H1 title and the italic provenance block, lift the abstract,
pandoc -t latex, post-process pandoc's section depths, rebuild the bibliography
as a manual thebibliography, xelatex twice."""
import re, subprocess, sys, os, pathlib
HERE = pathlib.Path(__file__).resolve().parent
md = (HERE/"PAPER.md").read_text()

m = re.search(r"^# (.*?)\n", md, re.M)
title = m.group(1).strip()
rest = md[m.end():]

# abstract
a = re.search(r"^## Abstract\s*\n(.*?)(?=^## )", rest, re.S|re.M)
abstract = a.group(1).strip()
rest = rest[a.end():]

# references
r = re.search(r"^## References\s*\n(.*)\Z", rest, re.S|re.M)
refblock = r.group(1)
rest = rest[:r.start()]

bib = []
for line in refblock.split("\n"):
    line=line.strip()
    mm = re.match(r"^\d+\. \[([^\]]+)\] (.*)$", line)
    if mm:
        bib.append((mm.group(1), mm.group(2)))
assert len(bib)>=19, len(bib)
bibtex = "\\begin{thebibliography}{99}\n" + "\n".join(
    "\\bibitem[%s]{%s} %s" % (k, k, re.sub(r"\*([^*]+)\*", r"\\emph{\1}", t)) for k, t in bib) + "\n\\end{thebibliography}\n"

body_md = rest
texbody = subprocess.run(["pandoc","-f","markdown","-t","latex","--wrap=preserve","--no-highlight"],
                         input=body_md, capture_output=True, text=True, check=True).stdout

# pandoc: ## -> \subsection, ### -> \subsubsection; the house wants ## -> \section
texbody = texbody.replace("{[}","[").replace("{]}","]")
texbody = texbody.replace("\\subsubsection","\\SUBSUB").replace("\\subsection","\\section").replace("\\SUBSUB","\\subsection")
# drop the hypertarget wrappers pandoc adds around labelled headers
texbody = re.sub(r"\\hypertarget\{[^}]*\}\{%\s*\n?", "", texbody)
texbody = re.sub(r"^(\\(?:section|subsection)(?:\*)?\{[^\n]*?\}\\label\{[^}]*\})\}\s*$", r"\1", texbody, flags=re.M)
# the house source numbers its level-2 headings ("## 1. Introduction"); LaTeX numbers
# \section itself, so the leading "N. " is stripped here and the PDF keeps one number
texbody = re.sub(r'(\\section\{|\\subsection\{|\\texorpdfstring\{|(?<=\})\{)(\d+(?:\.\d+)?)[. ]+', r'\1', texbody)

author_block = r"""\author{Josh Bald\\[2pt]
Independent researcher, Ontario, Canada\\
\texttt{jpbald93@gmail.com}\\
ORCID: 0009-0002-1317-6489\thanks{\textcopyright\ 2026 Josh Bald. This paper is released under the Creative Commons Attribution 4.0 International licence (CC BY 4.0), \url{https://creativecommons.org/licenses/by/4.0/}; the code of the supplementary archive is released under the Apache License 2.0, \url{https://www.apache.org/licenses/LICENSE-2.0}.}}"""

preamble = r"""\documentclass[11pt]{article}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb,amsthm}
\usepackage{fontspec}
\setmainfont{Latin Modern Roman}
\setsansfont{Latin Modern Sans}
\setmonofont{DejaVu Sans Mono}[Scale=0.86]
\usepackage{xcolor}
\usepackage{booktabs}
\usepackage{array}
\usepackage{calc}
\usepackage{longtable}
\usepackage{seqsplit}
\usepackage{fancyvrb}
\usepackage{fvextra}
\fvset{breaklines=true,breakanywhere=true,fontsize=\small}
\usepackage[hidelinks]{hyperref}
\usepackage{url}
\providecommand{\textquotesingle}{'}
\providecommand{\textquotedbl}{"}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{corollary}[theorem]{Corollary}
\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\newtheorem{remark}[theorem]{Remark}
\newtheorem{example}[theorem]{Example}
\newcommand{\PG}{\mathrm{PG}}
\newcommand{\PGL}{\mathrm{PGL}}
\newcommand{\PGaL}{\mathrm{P\Gamma L}}
\newcommand{\F}{\mathbb{F}}
\newcommand{\E}{\mathbb{E}}
\newcommand{\K}{\mathbb{K}}
\newcommand{\BBL}{\mathbb{L}}
\newcommand{\Z}{\mathbb{Z}}
\newcommand{\Q}{\mathbb{Q}}
\newcommand{\Tr}{\mathrm{Tr}}
\newcommand{\N}{\mathrm{N}}
\newcommand{\Int}{\mathrm{Int}}
\newcommand{\Ext}{\mathrm{Ext}}
\emergencystretch=3em
\sloppy
"""

doc = "\n".join([preamble,
  r"\title{%s}" % title.replace("q − √q + 1","$q-\\sqrt{q}+1$"),
  author_block,
  r"\date{7 December 2026}",
  r"\begin{document}", r"\maketitle",
  r"\begin{abstract}", abstract, r"\end{abstract}",
  texbody, bibtex, r"\end{document}", ""])
texbody = texbody.replace("\\section{Acknowledgements and use of AI}", "\\section*{Acknowledgements and use of AI}")
doc = doc.replace("\\section{Acknowledgements and use of AI}", "\\section*{Acknowledgements and use of AI}")
(HERE/"paper.tex").write_text(doc)
print("wrote paper.tex", len(doc), "bytes")
