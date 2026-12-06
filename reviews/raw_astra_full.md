# Astra — full-paper review (task #26, 2026-12-06)

REVIEW

The main hand proofs survive this review. There are three justified corrections, most importantly a counterexample to the proposed general classification in §12: for $s=9$, the index-$7$ subgroup gives $949$-point sets of type $(4,13)$, outside the families listed there. This does not contradict the prime classification or the $(32,41)$ exclusion.

| # | Location | Severity | What is wrong | Why it is wrong | Fix |
|---|---|---|---|---|---|
| 1 | Abstract; §1, “What is not claimed” | MAJOR | The independent proof of [CEK00] is stated without its prime restriction. | [CEK00] treats arbitrary prime powers; the necessity argument here uses the prime-plane lemma. The general-$s$ Hermitian-form argument proves the converse, not the full characterisation. | Restrict the independent-proof claim to $s=p$ prime. |
| 2 | §2, Lemma “The dual set” | MINOR | $F$ is undefined when the lemma is stated. | Its definition occurs only later in §5; the displayed decomposition alone does not link $X$ to $S$. | Define $F=S\cdot\nu(\ell_1)^{(-1)}$ in the statement. |
| 3 | §12, “Two questions remain natural” | MAJOR | The first question is presented as open although its proposed list is already incomplete. | At $s=9$, the subgroup of index $7$ contains $H$ and its orbits have type $(4,13)$; $3\nmid91$, so these cannot be the index-$3$ examples. | Replace the question and its following sentence with the counterexample and a genuinely broader question. |

Checks and coverage: I read the brief and all of PAPER.md, including every remark, the computation reports and bibliography. No additional defect was found in §3 (norm and Singer lemmas), §4 (norm/conic proof and even-$s$ description), §5 (congruence), §6 (prime classification), §7 (3D exclusion), or the hand reduction and dual-set proof in §8. In particular, the valuation bound with the maximum is valid, and $|\mathrm{PGL}(3,q)|=q^3(q^3-1)(q^2-1)$ is correct. These should not be reported as outstanding defects.

I independently reconstructed the §8 projection: $12090$ bounded vectors, partitioned into $308$ orbits of length $39$ and $6$ of length $13$, hence $314$ orbits. I also obtained $|X|=50$, checked the $(20,66,5)$ line counts, exhaustively recovered the $48$ sets at $s=4$, and checked the $s=16$ types $(75,91)$. Thus no numerical correction is needed to those claims in §§6, 8–9. The supplied paper contains no separate numerical tables.

No positive claim of formal verification or human peer review was found. §§10, 13 and the acknowledgements describe historical checks and archive contents that cannot be audited from the two supplied files: the supplement and logs were not supplied. I did not rerun the 314 lifts or the exhaustive $p=5$ search, and do not certify their timings or reported statuses. This is a coverage limit, not evidence that the reports are false. The solver dependence is already expressly disclosed. No additional substantiated defect was found in §11’s attribution statements.

PATCHES

1. Abstract — replace the sentence:

“ We use this to determine the $H$-invariant two-intersection sets when $s=p$ is prime: they are exactly the Hermitian curves that are unions of $H$-orbits, and their complements, which also gives an independent proof of the characterisation of the classical unital due to Cossidente, Ebert and Korchmáros.”

with:

“We use this to determine the $H$-invariant two-intersection sets when $s=p$ is prime: they are exactly the Hermitian curves that are unions of $H$-orbits, and their complements, which also gives an independent proof, for the planes $\PG(2,p^2)$ with $p$ prime, of the characterisation of the classical unital due to Cossidente, Ebert and Korchmáros.”

§1, “What is not claimed” — replace:

“The characterisation of the $H$-fixed classical unital is [CEK00]'s theorem; we claim only that our proof of it is independent of theirs.”

with:

“The characterisation of the $H$-fixed classical unital is [CEK00]'s theorem; we give an independent proof of its restriction to the planes $\PG(2,p^2)$ with $p$ prime.”

The restriction agrees with §1’s Results paragraph and §11, and with the scope of the [original CEK00 statement](https://link.springer.com/article/10.1007/PL00000403).

2. §2, Lemma “The dual set” — replace its first sentence:

“Let $K=\nu^{-1}(S)$ have type $(m,m+s)$ with $n-m=s$, and write $F=mA+sX$ with $X\subseteq A$.”

with:

“Let $K=\nu^{-1}(S)$ have type $(m,m+s)$ with $n-m=s$, put $F=S\cdot\nu(\ell_1)^{(-1)}$, and write $F=mA+sX$ with $X\subseteq A$.”

3. §12, “Limits and open cases” — replace these two consecutive sentences:

“Is every $H$-invariant two-intersection set, for every prime power $s$, of one of these kinds? An orbit of $G_3$ need not itself have two intersection numbers — the congruence $3\mid s^2+s+1$ only produces the subgroup — so the question is which unions of these orbits do.”

with:

“These are not the only kinds for general prime powers. For $s=9$, let $S=7\Z_{91}$ in $A=\Z_{91}$. Then $\nu^{-1}(S)$ is an orbit of the subgroup of index $7$ of $G$, contains $73\cdot13=949$ points, and has type $(4,13)$. To see this directly, choose the trace-zero Singer difference set $B$ and project it to $\Z_7$. Multiplication by $3$ preserves $B$ and is transitive on the six nonzero residues, so its projected coefficients are $(b_0,b_1,b_1,b_1,b_1,b_1,b_1)$. Their sum is $10$, while $B\cdot B^{(-1)}=9[0]+A$ gives $b_0^2+6b_1^2=22$. Hence $b_0=4$ and $b_1=1$. The projected coefficients of $B\cdot B$ are therefore $(22,13,13,13,13,13,13)$, and those of $\nu(\ell_1)=2A-B\cdot B$ are $(4,13,13,13,13,13,13)$. These are exactly the intersection numbers of $\nu^{-1}(S)$. This set is neither a Hermitian curve nor its complement, and $3\nmid91$, so it is not an index-$3$ example. The general question is therefore to classify all $H$-invariant two-intersection sets, including those arising from subgroups of other indices and unions of their orbits.”

The calculation uses the paper’s own norm identity and difference-set identity, not solver output. As an independent literature check, the $q=81$, index-$7$, size-$949$ orbit with largest intersection $13$ already appears in [Davydov–Giulietti–Marcugini–Pambianco, Table 1](https://msp.org/iig/2008/6-1/iig-v6-n1-p09-s.pdf); their Theorem 3.7 also gives two intersection numbers here because $3$ has order $6$ modulo $7$. The patch establishes the needed parameters directly and makes no novelty claim for this example.
