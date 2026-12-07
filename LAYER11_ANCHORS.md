# LAYER 11 — name and line anchors

Paper: `paper/PAPER.md`, commit `af3c5a9`. Tree: `lean/` at Lean commit `ed6783d`, tag `v1.18.0`.
Audit date 2026-12-07. Instrument: `paper/namecheck_singer.py`, run at the pin; its output is
`paper/NAMECHECK.log`.

## What this layer asks

That every object the paper names is a real object at the commit it cites, that it lives in the
module the paper's context implies, and that every number the record set prints about the tree is
the number the tree has. The house form of the check is a `namegate.sh` over `\decl{…}` and
`\src{File}{line}` anchors. **This paper carries no `File.lean:NN` anchors** — it names modules
(`TransportLine.lean`) and declarations (`transCoeff_eq_twoAminusBB`) in backticks and does not
quote line numbers — so the anchor half of the layer reduces to the name half, and the line half
is recorded as not applicable rather than as passed.

## The name gate

`python3 paper/namecheck_singer.py` at the pin:

- 12 module names in the paper: `Basic` is never named, the other 16 of the tree's 17 modules are
  not all named either — the paper names `Trace.lean`, `Instantiation.lean`, `Coefficients.lean`,
  `GaussIdentity.lean`, `Transport.lean`, `TransportLine.lean`, `TransportGeneral.lean`,
  `Congruence.lean`, `Padic.lean`, `ValuationZN.lean`, `DedekindStep.lean`, `Lemma14.lean`,
  `HasseDavenport.lean`, `HasseDavenportEven.lean`, `Singer.lean`, `Fourier.lean`. All present.
- 54 distinct declaration names in backticks, each resolved to a declaration and a line in the
  tree. **0 failures.**
- the two expressions the paper prints as code (`mulShift g f`, `mulShift (nu c) transCoeff`) and
  the eleven file paths, the three record names and the one directory it names are not
  declaration names and are excluded by the gate's own rule, listed in its log under "not checked".

The gate is deliberately conservative: it resolves a short name against every declaration in the
tree and reports the first full name it matches, so a name that exists in two namespaces would be
reported once. None does at this pin.

## The numbers

| the record says | the pin says | check |
|---|---|---|
| 264 declarations | `REQUIRED` in `lean/gate.sh` has **264** entries, all distinct; the gate prints one axiom report per entry and fails if there is not exactly one | **agrees** |
| — | the tree has **267** top-level declarations: the three not in `REQUIRED` are `coe_prodCoeff` (a `coe` lemma for the coefficient function of `B·B`), `instDecEqKsub` and `instFintypeKsub` (instances for the subfield) | **discrepancy of phrasing, L11-F1** |
| build 3 291 jobs | `lean/BUILD.log` last line at the pin | agrees with the log shipped |
| 53 planted defects, all rejected | `tests/tamper.sh` has **53** `try` lines | **agrees** |
| gate `PASS (264 declarations, standard axioms only)` | `lean/AXIOMS.log` last line | agrees |
| 160 files in the deposit, 159 in its `SHA256SUMS` | `unzip -l Paper-Singer-deposit.zip` → 160; `wc -l SHA256SUMS` → 159 (a sums file cannot list itself) | **agrees** |
| 63 files of the author's archive | `supplement/paperS-supplement/` has 64 files including its own `SHA256SUMS` | **agrees** |
| 17 pages, 20 references | `pdfinfo` → 17 pages; 20 numbered entries under References | **agrees** |
| the build table in `PIN.md` identifies the shipped text | `PIN.md` prints `PAPER.md` sha `73c020d9…`, `paper.tex` `36d91e07…`, PDF `3b6189f9…` — the **v1.17.0** hashes; the tag ships `64ea9b14…`, `648a78f5…`, `f636619f…` | **FAIL, L11-F2** |

## Findings

| id | finding | severity | disposition |
|---|---|---|---|
| L11-F1 | The paper and `VERIFICATION.md` say "two hundred and sixty-four declarations" as if the tree had 264. The gate audits 264; the tree has 267. The three unaudited ones are a coercion lemma and two instances, none of them a mathematical claim, and one of them (`coe_prodCoeff`, `Coefficients.lean:53`) is used inside `sum_prodCoeff`. | NIT | **Paper text changed to say what is true**: "264 declarations, one per entry of the gate's list, of the 267 in the tree" where the sentence prints the count. `VERIFICATION.md` §7 carries the same correction and names the three. The alternative — adding them to `REQUIRED` — would change the pin for a count; that belongs to the next Lean round |
| L11-F2 | `PIN.md`'s build table is the v1.17.0 table: `PAPER.md`, `paper.tex` and the PDF hashes are those of the previous tag, and `build_singer.py`'s hash is likewise stale. `RECEIPT.txt`, in the same commit, carries the correct three. A reader who checks the pin against the shipped text gets a mismatch. | MAJOR (record, not mathematics) | **Fixed in the rebuild**: `PIN.md`'s build table is regenerated from the v1.19.0 build and now names the commit it describes. This is the second time a record has gone stale while a sibling was updated (the first, at v1.17.0, was `VERIFICATION.md`); the rebuild's `RECEIPT.txt` and `PIN.md` are now generated from one script so they cannot disagree |
| L11-F3 | No `File.lean:NN` anchor exists in the paper, so the line half of layer 11 is vacuous here. The paper's own convention is name-only. | NONE | Recorded; layer 11 is marked "names: pass; lines: not applicable" in the fifteen-layer map rather than "pass" |

## What this layer does not establish

That the named object says what the paper says it says. A name that resolves can still be the
wrong lemma; that is layer 14's question. Nor does it check the *strings* the paper prints in
prose (the numbers `14/26/48/62`, `12090/314`) — those are `VERIFICATION.md`'s re-run table, and
the sequence that produced them is recorded there.
