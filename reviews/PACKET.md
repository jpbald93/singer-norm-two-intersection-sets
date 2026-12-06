# Blind pre-review packet

**Paper:** "Norms of lines and two-intersection sets invariant under the Singer subgroup of order q − √q + 1", v2, 5 December 2026, by Josh Bald.

**What to do.** Read this whole packet, then review the paper in ten section-parts (P1–P10). For each part,
produce one findings table in the format below and post it in this task's conversation, headed by the part
id. Do not read any other reviewer's work; you are the only reviewer of this paper in this conversation.
The paper text is LaTeX, verbatim from the author's source. Review correctness and overclaims, not style.

**Output format, for each part.**
| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
then one line `VERDICT: ` (one sentence). Under 900 words per part. If you find nothing in a part, say so;
do not invent errors. A sentence that claims or implies machine/formal verification (Lean, Coq, a kernel
check) or peer review is a BLOCKER.

CONTEXT. Paper "Norms of lines and two-intersection sets invariant under the Singer subgroup of order q-sqrt q+1" (v2, 5 Dec 2026, Josh Bald). s a prime power; G a Singer group of order s^4+s^2+1 on PG(2,s^2); H its subgroup of order s^2-s+1; nu: PG(2,s^2)->PG(2,s) from the relative norm F_{s^6}*->F_{s^3}*, whose fibres are the H-orbits; A = PG(2,s) = F_{s^3}*/F_s*, K = F_{s^3}; B = {y in A: Tr_{K/F}(y)=0} a line of PG(2,s); products in the group ring Z[A]; a set has type (m,n) if every line meets it in m or n points, both occurring.
Claims: Thm 1.1 nu(l) = a(2A - B.B), and for odd s B.B = C + 2Ext(C); Thm 1.2 (p prime) the H-invariant two-intersection sets of PG(2,p^2) are the Hermitian curves nu^{-1}(m) and their complements; Thm 1.3 n-m = p^j implies |S cap line| = |S| mod p^ceil(j/2); Cor 1.4 no order-(p^2-p+1) collineation for a set of type (m,m+p) in PG(3,p^2); Prop 1.5 the s=9 result.
Known and not to be re-litigated: Tallini Scafati's parameters; Cossidente-Ebert-Korchmaros's characterisation of the H-fixed unital (a second independent proof is claimed and may be checked); H-orbits are arcs (Kestenband; Fisher-Hirschfeld-Thas); [Bal26] for q=9,25; Marshall's unrefereed q=9 proof. Review correctness and overclaims, not style.

---

# Part P1 — Abstract

CHECKS (abstract). For every sentence, does the body prove exactly that? Check: 'if s is prime' vs Cor 1.4's 's an odd prime'; the 'strengthens ... and gives an independent proof' of Cossidente-Ebert-Korchmaros; the s=4 and s=16 exception; 'no collineation of order s^2-s+1 ... (for instance s=3,7,13,67)'; 'none of order 73 when s=9'; 'whose existence has been open for five decades'; the even-s description. Flag any claim the body does not establish and any overclaim about priority.

**Paper text, part P1, LaTeX, verbatim:**

```latex
\begin{abstract}
Let $s$ be a prime power and let $H$ be the subgroup of order $s^2-s+1$ of a Singer group of $\PG(2,s^2)$. The relative norm $\F_{s^6}\to\F_{s^3}$ identifies the orbit space of $H$ with $\PG(2,s)$. We show that the norm image of every line of $\PG(2,s^2)$ is, as a multiset, twice the point set of $\PG(2,s)$ minus the product $B\cdot B$ of a line $B$ of $\PG(2,s)$ with itself; for odd $s$ this is a non-degenerate conic counted once together with its internal points counted twice, and for even $s$ it is a line counted once together with $s(s-1)/2$ points counted twice. We use this to determine the $H$-invariant sets with two intersection numbers. If $s$ is prime, the only non-empty proper ones are the Hermitian curves that are unions of $H$-orbits and their complements; this strengthens, for these planes, the characterisation of the classical unital as the unital fixed by a subgroup of order $q-\sqrt q+1$ of a Singer group, due to Cossidente, Ebert and Korchm\'aros, and gives an independent proof of it. For $s=4$ and $s=16$ this conclusion fails: the orbits of the subgroup of index $3$ of the Singer group are further examples. For $s=p^e$, the image of an $H$-invariant set whose two intersection numbers differ by $p^j$ meets every line of $\PG(2,s)$ in the same number of points modulo $p^{\lceil j/2\rceil}$. As applications to the sets of type $(m,m+s)$ with respect to lines in $\PG(3,s^2)$, whose existence has been open for five decades, we show that such a set admits no collineation of order $s^2-s+1$ when $s$ is an odd prime and $s^2-s+1$ is prime (for instance $s=3,7,13,67$), and, combining the congruence with a computer search, none of order $73$ when $s=9$.
\end{abstract}
```

---

# Part P2 — Section 1, Introduction

CHECKS (introduction to Related work). Tallini Scafati's statement; 'No such set is known'; every attribution sentence; 'the identity with B.B and the geometric description seem to be new'; the list p in {3,7,13,67,79} with p^2-p+1 prime; the sentence that the proof of Thm 1.2 is independent of [CEK00]; 'an instance of the three-valued Gauss periods'; 'the orbits of H are complete (s^2-s+1)-arcs' and that a Hermitian curve is a union of s+1 of them.

**Paper text, part P2, LaTeX, verbatim:**

```latex
\section{Introduction}

Let $q$ be a prime power. A set $K$ of points of a projective space has \emph{type $(m,n)$ with respect to lines}, $m<n$, if every line meets $K$ in $m$ or $n$ points and both numbers occur. In the plane $\PG(2,q)$ these \emph{two-intersection sets} are equivalent to projective two-weight codes of dimension three and to certain strongly regular graphs~\cite{CK86}; examples are maximal arcs, unions of Baer subplanes and unitals. In $\PG(3,q)$, Tallini Scafati~\cite{TS72} proved that a set of type $(m,n)$ with respect to lines that is not a trivial example forces $q=s^2$ to be an odd square, $n-m=s$, and, up to complementation, $m=(s-1)^2/2$. No such set is known; the smallest case $q=9$ was singled out in Ihringer's survey~\cite[Sec.~5.2]{Ih24}, a computer-assisted non-existence proof for $q=9$ was announced by Marshall~\cite{Mar26}, and~\cite{Bal26} studies the symmetries of hypothetical examples for $q=9$ and $q=25$.

This note studies the planar problem behind the symmetries of Singer type. Fix a Singer group $G$ of $\PG(2,s^2)$, a cyclic group of order $s^4+s^2+1=(s^2+s+1)(s^2-s+1)$ acting regularly on points and on lines, and let $H$ be its subgroup of order $s^2-s+1$. The orbits of $H$ are complete $(s^2-s+1)$-arcs (Kestenband~\cite{Kes81}; Fisher, Hirschfeld and Thas~\cite{FHT86}), and the Hermitian curves invariant under $H$ are unions of $s+1$ such orbits; conversely, Cossidente, Ebert and Korchm\'aros~\cite{CEK00} proved that a \emph{unital} fixed by $H$ is classical (a shorter proof is due to Giuzzi~\cite{Giu02}), and Blokhuis, Brouwer and Wilbrink~\cite{BBW91} characterised the Hermitian unitals as the unitals in the $p$-ary code of the plane. We ask which unions of $H$-orbits have exactly two intersection numbers, without assuming that they are unitals.

The orbit space $G/H$ has $s^2+s+1$ elements, and under the relative norm $\F_{s^6}^*\to\F_{s^3}^*$ it becomes the point set of $\PG(2,s)$ (Section~\ref{sec:prelim}). Our first result describes the image of a line.

\begin{theorem}\label{thm:norm}
Let $\nu\colon\PG(2,s^2)\to\PG(2,s)$ be the map induced by the norm, and let $B$ be a line of $\PG(2,s)$ in the Singer representation $\PG(2,s)=\F_{s^3}^*/\F_s^*$. For every line $\ell$ of $\PG(2,s^2)$ there is $a\in\F_{s^3}^*/\F_s^*$ such that, in the group ring $\Z[\F_{s^3}^*/\F_s^*]$,
\[
\nu(\ell)=a\bigl(2\,\PG(2,s)-B\cdot B\bigr).
\]
If $s$ is odd, $B\cdot B=C+2\Ext(C)$ for a non-degenerate conic $C$, so $\nu(\ell)$ is the conic $aC$ counted once together with its internal points counted twice.
\end{theorem}

Here $\Ext(C)$ and $\Int(C)$ denote the external and internal points of $C$ (the points on two and on no tangents). The proof combines the character values of Singer difference sets with the Davenport--Hasse lifting theorem. The multiplicities $0,1,2$ of $\nu(\ell)$ are an instance of the three-valued Gauss periods studied by Feng, Momihara and Xiang~\cite{FMX16,Mom17}; the identity with $B\cdot B$ and the geometric description seem to be new. For even $s$ the same identity gives $\nu(\ell)=a(B+2Y)$ for a set $Y$ of $s(s-1)/2$ points (Remark~\ref{rem:norm}(4)).

\begin{theorem}\label{thm:class}
Let $p$ be a prime and $H$ the subgroup of order $p^2-p+1$ of a Singer group of $\PG(2,p^2)$. A non-empty proper set of points of $\PG(2,p^2)$ that is a union of $H$-orbits has exactly two intersection numbers with lines if and only if it or its complement is $\nu^{-1}(m)$ for a line $m$ of $\PG(2,p)$. These $p^2+p+1$ sets are Hermitian curves.
\end{theorem}

The proof of Theorem~\ref{thm:class} does not use~\cite{CEK00}, so for the planes $\PG(2,p^2)$ it gives an independent proof of their characterisation. The conclusion does not extend to all prime powers: for $s=4$ and $s=16$ the orbits of the subgroup of index $3$ of $G$ are further $H$-invariant two-intersection sets (Remark~\ref{rem:comp}(4)). For prime powers we obtain a congruence.

\begin{theorem}\label{thm:cong}
Let $s=p^e$, and let $K=\nu^{-1}(S)$ be a union of $H$-orbits of type $(m,n)$ with respect to lines of $\PG(2,s^2)$, with $n-m=p^j$. Then every line of $\PG(2,s)$ meets $S$ in a number of points congruent to $|S|$ modulo $p^{\lceil j/2\rceil}$.
\end{theorem}

\begin{corollary}\label{cor:3d}
Let $p$ be an odd prime such that $r=p^2-p+1$ is prime, for instance $p\in\{3,7,13,67,79\}$. Then no set of type $(m,m+p)$ with respect to lines in $\PG(3,p^2)$ admits a collineation of order $r$.
\end{corollary}

The condition $n-m=p$ excludes the trivial examples: a collineation of order $r$ fixes a plane and a point (see the proof), which are sets of type $(1,p^2+1)$ and $(0,1)$.

For $p=3$ this recovers, without a computer, the exclusion of collineations of order $7$ for $q=9$ obtained in~\cite{Bal26} by two independent searches; for $p=7$ it replaces the search of~\cite[Remark~8.2]{Bal26}. For $s=9$ Theorem~\ref{thm:cong} gives a condition modulo $3$ that turns a search which had not finished into one that does:

\begin{proposition}\label{prop:81}
No set of type $(32,41)$ with $2993$ points in $\PG(2,81)$ is a union of orbits of the subgroup of order $73$ of a Singer group. Consequently, no set of type $(32,41)$ with respect to lines in $\PG(3,81)$ admits a collineation of order $73$.
\end{proposition}


```

---

# Part P3 — Section 1, Related work

CHECKS (Related work). Every attribution and every 'we found no classification' style claim: [Sch02],[SW02] two-weight irreducible cyclic codes; [CD01] orbits of the subgroup of index 3; [HP01]; [MWX19]; [CEK01] and the sentence that the quotient by H gives the analogous model; [BBW91] and 'our proofs work modulo p, but in PG(2,s) rather than PG(2,s^2)'. Is any cited work already containing a result the paper presents as new?

**Paper text, part P3, LaTeX, verbatim:**

```latex
\medskip\noindent\textbf{Related work.} Two-intersection sets that are orbits of a single subgroup of a Singer group correspond to two-weight irreducible cyclic codes, which Schmidt and White studied and conjecturally classified~\cite{Sch02,SW02}; Coykendall and Dover~\cite{CD01} analysed orbits of the subgroup of index~$3$, and Hamilton and Penttila~\cite{HP01} constructed sets of type $(a,b)$ from unions of orbits of powers of Singer cycles. The survey of Momihara, Wang and Xiang~\cite{MWX19} collects constructions and non-existence results for unions of cyclotomic classes; we found no classification of the unions of orbits of the subgroup of order $q-\sqrt q+1$ with two intersection numbers. Cossidente, Ebert and Korchm\'aros~\cite{CEK01} modelled $\PG(2,q)$ by a $2$-dimensional linear system of Hermitian curves of $\PG(2,q^2)$, whose points are the orbits of a diagonal group of order $(q+1)^2$; the quotient by $H$ gives the analogous model for the Singer subgroup (Remark~\ref{rem:comp}(1)). Like~\cite{BBW91}, our proofs work modulo $p$, but in the quotient plane $\PG(2,s)$ rather than in $\PG(2,s^2)$.


```

---

# Part P4 — Section 2, Preliminaries

CHECKS (preliminaries). Lemma 2.1: norm maps L* into F*, nu onto, |H| = |G|/|A| = (s^4+s^2+1)/(s^2+s+1) = s^2-s+1, fibres = H-orbits. The parametrisation of points and lines by F_{s^6}*/F_{s^2}* with Tr_{E/L}=0; |A| = s^2+s+1. The group-ring convention that the coefficient of a in X.Y^{(-1)} counts {(x,y): x=ay}. Lemma 2.2 (Singer) and its factor (Q'-1)/Q'; Lemma 2.3 (Davenport-Hasse) and [LN97 Thm 5.14]. Any sign, normalisation or counting error.

**Paper text, part P4, LaTeX, verbatim:**

```latex
\section{Preliminaries}\label{sec:prelim}

Throughout, $s$ is a prime power, $p$ its characteristic and $s=p^e$. Put $\mathbb E=\F_{s^6}$, $\mathbb K=\F_{s^3}$, $\mathbb L=\F_{s^2}$ and $\F=\F_s$. The points of $\PG(2,s^2)$ are the elements of $G=\mathbb E^*/\mathbb L^*$, and its lines are the sets $c\ell_1$, $c\in G$, with $\ell_1=\{x\in G:\Tr_{\mathbb E/\mathbb L}(x)=0\}$; multiplication by a generator of $G$ is a Singer cycle. Likewise the points of $\PG(2,s)$ are the elements of $A=\mathbb K^*/\F^*$ and its lines are the sets $aB$, $a\in A$, with $B=\{y\in A:\Tr_{\mathbb K/\F}(y)=0\}$. We write $N=s^2+s+1=|A|$.

\begin{lemma}\label{lem:nu}
The norm $\N=\N_{\mathbb E/\mathbb K}$, $x\mapsto x^{s^3+1}$, induces a surjective homomorphism $\nu\colon G\to A$ whose kernel $H$ has order $s^2-s+1$. The orbits of $H$ on points of $\PG(2,s^2)$ are the fibres of $\nu$.
\end{lemma}
\begin{proof}
For $y\in\mathbb L$ we have $y^{s^2}=y$, so $\N(y)=y^{s^3}y=y^{s}y\in\F^*$; hence $\N$ maps $\mathbb L^*$ into $\F^*$ and induces $\nu$. The norm of a finite field extension is surjective, so $\nu$ is onto, and $|H|=|G|/|A|=(s^4+s^2+1)/(s^2+s+1)=s^2-s+1$.
\end{proof}

For a subset or multiset $X$ of an abelian group we use the same letter for the element $\sum_x[x]$ of the group ring, write $X^{(-1)}=\sum_x[x^{-1}]$, and for a character $\psi$ put $\psi(X)=\sum_x\psi(x)$. For $X,Y$ in $\Z[A]$, the coefficient of $a$ in $X\cdot Y^{(-1)}$ is $\#\{(x,y): x=ay\}$; in particular, for a set $S\subseteq A$ the coefficient of $a$ in $S\cdot B^{(-1)}$ is $|S\cap aB|$, the number of points of $S$ on the line $aB$.

Let $\chi$ be a multiplicative character of a finite field $\F_Q$ and $\psi_Q$ its canonical additive character; the Gauss sum is $g_Q(\chi)=\sum_{x\in\F_Q^*}\chi(x)\psi_Q(x)$, and $|g_Q(\chi)|^2=Q$ for $\chi\neq1$.

\begin{lemma}[Singer]\label{lem:singer}
Let $\F_Q\supseteq\F_{Q'}$ with $[\F_Q:\F_{Q'}]=3$, and let $\chi\neq1$ be a character of $\F_Q^*$ that is trivial on $\F_{Q'}^*$. Then $\sum_{x\in D}\chi(x)=g_Q(\chi)/Q'$, where $D=\{x\in\F_Q^*/\F_{Q'}^*:\Tr_{\F_Q/\F_{Q'}}(x)=0\}$.
\end{lemma}
\begin{proof}
Since $\psi_{Q'}(\Tr(cx))=\psi_Q(cx)$,
\[
\sum_{\substack{x\in\F_Q^*\\ \Tr(x)=0}}\chi(x)=\frac1{Q'}\sum_{c\in\F_{Q'}}\sum_{x\in\F_Q^*}\chi(x)\psi_Q(cx)=\frac1{Q'}\sum_{c\in\F_{Q'}^*}\overline\chi(c)\,g_Q(\chi)=\frac{Q'-1}{Q'}g_Q(\chi),
\]
the term $c=0$ vanishing because $\chi\ne1$. Each point of $D$ has $Q'-1$ representatives, on which $\chi$ is constant.
\end{proof}

\begin{lemma}[Davenport--Hasse lifting]\label{lem:dh}
If $\chi$ is a non-trivial character of $\F_Q^*$ and $\F_{Q^m}\supseteq\F_Q$, then $-g_{Q^m}(\chi\circ\N_{\F_{Q^m}/\F_Q})=(-g_Q(\chi))^m$.
\end{lemma}

This is classical; see~\cite[Theorem~5.14]{LN97}.


```

---

# Part P5 — Section 3, the norm image of a line

CHECKS (proof of Thm 1.1). Augmentation s^2+1 = 2(s^2+s+1)-(s+1)^2. psi(nu(l1)) = g_E(psi o N)/s^2 = -g_K(psi)^2/s^2 = -psi(B)^2 = psi(2A-B.B): every constant and sign, using Lemma 2.2 with Q=E, Q'=L=s^2 and Davenport-Hasse with m=2. Fourier inversion over A. Injectivity of mu: Sym^2 W -> K and the claim that xW=yW for independent x,y in W makes W a K-line. The Veronese conic, the tangent argument, the bijection {y,z} -> Ext(C) onto s(s+1)/2 points, B.B = C+2Ext(C), 2A-B.B = C+2Int(C).

**Paper text, part P5, LaTeX, verbatim:**

```latex
\section{The norm image of a line}\label{sec:norm}

\begin{proof}[Proof of Theorem~\ref{thm:norm}]
Every line of $\PG(2,s^2)$ is $c\ell_1$ for some $c\in G$, and $\nu(c\ell_1)=\nu(c)\nu(\ell_1)$, so it suffices to show $\nu(\ell_1)=2A-B\cdot B$ in $\Z[A]$, where $B\cdot B=\sum_{y,z\in B}[yz]$. Both sides have augmentation $s^2+1=2(s^2+s+1)-(s+1)^2$. Let $\psi\neq1$ be a character of $A$, viewed as a character of $\mathbb K^*$ trivial on $\F^*$. Then $\chi=\psi\circ\N$ is a non-trivial character of $\mathbb E^*$, trivial on $\mathbb L^*$ by the proof of Lemma~\ref{lem:nu}, and by Lemmas~\ref{lem:singer} and~\ref{lem:dh} (with $m=2$)
\[
\psi(\nu(\ell_1))=\sum_{x\in\ell_1}\chi(x)=\frac{g_{\mathbb E}(\psi\circ\N)}{s^2}=-\frac{g_{\mathbb K}(\psi)^2}{s^2}=-\psi(B)^2=\psi(2A-B\cdot B).
\]
Two elements of $\Z[A]$ with the same character values are equal (Fourier inversion).

Now let $s$ be odd. The line $B$ is the set of points of the $2$-dimensional $\F$-subspace $W=\ker\Tr_{\mathbb K/\F}$. The multiplication map $\mu\colon\mathrm{Sym}^2W\to\mathbb K$ is injective: otherwise $xW=yW$ for two independent $x,y\in W$, so $W$ would be closed under multiplication by $y/x\notin\F$ and hence a vector space over $\F(y/x)=\mathbb K$, which is impossible for $\dim_\F W=2$. As $\dim\mathrm{Sym}^2W=3$, $\mu$ is an isomorphism, and $y\mapsto y^2$ maps $\PG(W)\cong\PG(1,s)$ onto a non-degenerate conic $C$ (the image of the Veronese conic under $\mu$). In $\mathrm{Sym}^2W$ the product $yz$ is a square only if $y$ and $z$ are proportional; hence the line $yB=\{yz:z\in B\}$ meets $C$ only in $y^2$, that is, it is the tangent of $C$ at $y^2$. For $y\ne z$ the point $yz$ lies on the tangents at $y^2$ and $z^2$, so it is external, and as an external point lies on exactly two tangents, the map $\{y,z\}\mapsto yz$ is a bijection from the $s(s+1)/2$ pairs onto $\Ext(C)$. Hence $B\cdot B=C+2\Ext(C)$, and $2A-B\cdot B=C+2\Int(C)$ since $A=C+\Ext(C)+\Int(C)$.
\end{proof}

\begin{remark}\label{rem:norm}
(1) Under $\nu$ the $s^2+1$ points of a line of $\PG(2,s^2)$ go to the $s+1$ points of a conic, each once, and to its $s(s-1)/2$ internal points, each twice. This gives another proof that the $H$-orbits are arcs: if three points of an $H$-orbit, that is, of a fibre of $\nu$, were on a line $\ell$, then $\nu(\ell)$ would have a point of multiplicity at least $3$.

(2) In the notation of~\cite{Mom17}, the Gauss periods of index $s^2+s+1$ of $\F_{s^6}$ take the three values $-M+2s^2$, $-M+s^2$ and $-M$ with $M=s^2-s+1$, on $\Int(C)$, $C$ and $\Ext(C)$ respectively. Momihara's Lemma~3.2 yields the three values from the arc property of the $H$-orbits; Theorem~\ref{thm:norm} identifies the three classes.

(3) We checked the identity numerically for $s\in\{3,5,7,9,11\}$, with Singer difference sets computed from primitive polynomials (the independent choices of primitive elements introduce a multiplier, which the check allows for). If, as in the proof, the generator of $\mathbb K^*$ is $u=w^{s^3+1}$ for a primitive element $w$ of $\mathbb E$, no multiplier occurs and the identity holds with $a=1$ for $\ell_1$; an independent check of this form confirmed it for $s\in\{2,3,4,5,7,8,9,11,16\}$, and the description by $C$ and $\Int(C)$ for every odd $s\le11$.

(4) Since $\nu(\ell_1)$ has non-negative coefficients, the identity gives $B\cdot B\le2$, for every $s$. The coefficient of a point $P$ in $B\cdot B$ is the number of $y\in B$ with $P\in yB$, so every point lies on at most two of the $s+1$ lines $yB$, $y\in B$: these lines form a dual oval, and the coefficient of $P$ in $\nu(\ell_1)$ is $2$ minus the number of them through $P$. The $s+1$ points $y^2$, $y\in B$, are distinct, because $(y/z)^2\in\F^*$ forces $y/z\in\F^*$ ($\mathbb K$ has no subfield of degree $2$ over $\F$). As the pairs $(y,z)$ with $yz=P$ and $y\ne z$ come in pairs, the coefficient of $P$ in $B\cdot B$ is odd exactly when $P=y^2$ for some $y\in B$; hence $B\cdot B=B^{[2]}+2E$ and
\[
\nu(\ell_1)=B^{[2]}+2Y,
\]
where $B^{[2]}=\{y^2:y\in B\}$, $E=\{yz:y,z\in B,\ y\ne z\}$ has $s(s+1)/2$ points, and $Y=A\setminus(B^{[2]}\cup E)$ has $s(s-1)/2$ points. For odd $s$, $B^{[2]}=C$ and $Y=\Int(C)$, as in Theorem~\ref{thm:norm}. For even $s$, squaring is an automorphism of $\mathbb K$ fixing $\F$ and $\Tr_{\mathbb K/\F}(y^2)=\Tr_{\mathbb K/\F}(y)^2$, so $B^{[2]}=B$: the image of a line is the line $B$ counted once together with the $s(s-1)/2$ points of $Y$ counted twice (checked numerically for $s=2,4,8,16$).
\end{remark}


```

---

# Part P6 — Section 4, first half

CHECKS (section 4 to the end of Thm 1.3's proof). F = S.nu(l1)^{(-1)}: is the coefficient of nu(c) really |K cap c l1| and does each value occur s^2-s+1 times? Equation (4.1): psi(F) = -psi(S)conj(psi(B))^2, psi(T) = psi(S)conj(psi(B)), psi(B)conj(psi(B)) = s; O = Z[zeta_N] and p unramified because p does not divide N. Lemma 4.1: x(n-m) = |K|-(q+1)m, y(n-m) = |K|-1-(q+1)(m-1), (x-y)(n-m) = -q, existence of both kinds of points, the n-m=1 case. Thm 1.3: the bound v_p(psi(S)) >= j-2(e-v), the two cases, v >= ceil(j/2) for every prime above p, the Fourier inversion step and N = s+1 = 1 mod p.

**Paper text, part P6, LaTeX, verbatim:**

```latex
\section{Two-intersection sets invariant under \texorpdfstring{$H$}{H}}\label{sec:class}

Let $S\subseteq A$ and $K=\nu^{-1}(S)$. For a line $c\ell_1$ of $\PG(2,s^2)$, $|K\cap c\ell_1|$ is the number of $x\in c\ell_1$ with $\nu(x)\in S$, which is the coefficient of $\nu(c)$ in
\[
F=S\cdot\nu(\ell_1)^{(-1)}\in\Z[A].
\]
As $\nu$ is surjective, the intersection numbers of $K$ with lines are the coefficients of $F$, each value occurring $s^2-s+1$ times as often. We also put $T=S\cdot B^{(-1)}$; its coefficient at $a$ is $|S\cap aB|$. For a character $\psi\neq1$ of $A$, Theorem~\ref{thm:norm} gives
\begin{equation}\label{eq:F}
\psi(F)=-\psi(S)\,\overline{\psi(B)}^{\,2},\qquad \psi(T)=\psi(S)\,\overline{\psi(B)},\qquad \psi(B)\overline{\psi(B)}=s.
\end{equation}
The last identity holds because $B$ is a planar difference set. The values lie in $O=\Z[\zeta_N]$, in which $p$ is unramified because $p\nmid N$.

\begin{lemma}\label{lem:nm}
If $K$ is a set of type $(m,n)$ with respect to lines in $\PG(2,q)$, then $n-m$ divides $q$. If $n-m=1$, then $K$ or its complement is a single point.
\end{lemma}
\begin{proof}
For a point $P\notin K$ let $x$ be the number of $n$-lines through $P$, and for $P\in K$ let $y$ be that number. Counting the points of $K$ on the lines through $P$ gives $x(n-m)=|K|-(q+1)m$ and $y(n-m)=|K|-1-(q+1)(m-1)$, so $x$ and $y$ do not depend on $P$ and $(x-y)(n-m)=-q$. Both kinds of points exist, because a line meeting $K$ in $n\ge1$ points and a line meeting it in $m\le q$ points exist.

If $n-m=1$, then $y=x+q$ with $0\le x,y\le q+1$, so $(x,y)$ is $(1,q+1)$ or $(0,q)$. If $y=q+1$, every line through a point of $K$ is an $n$-line, so the $m$-lines miss $K$; thus $(m,n)=(0,1)$, no line contains two points of $K$, and $K$ is a single point. If $x=0$, every line through a point outside $K$ is an $m$-line, so the $n$-lines lie in $K$; thus $(m,n)=(q,q+1)$, the complement of $K$ has type $(0,1)$, and it is a single point.
\end{proof}

\begin{proof}[Proof of Theorem~\ref{thm:cong}]
Write $n-m=p^j$ and $F=mA+p^jX$ with $X\subseteq A$, so $\psi(F)=p^j\psi(X)$ for $\psi\neq1$. Fix $\psi\neq1$ and a prime $\mathfrak p$ of $O$ above $p$, and put $v=v_{\mathfrak p}(\psi(B))$. Since $\mathfrak p$ is unramified, $v_{\mathfrak p}(s)=e$ and $v_{\mathfrak p}(\overline{\psi(B)})=e-v$ by~\eqref{eq:F}. From $p^j\mid\psi(S)\overline{\psi(B)}^2$ we get $v_{\mathfrak p}(\psi(S))\ge j-2(e-v)$, hence
\[
v_{\mathfrak p}(\psi(T))\ \ge\ \max\{0,\,j-2e+2v\}+(e-v).
\]
If $j-2e+2v\ge0$ the right side is $j-e+v\ge j/2$; otherwise it is $e-v>j/2$. So $v_{\mathfrak p}(\psi(T))\ge\lceil j/2\rceil$ for every $\mathfrak p\mid p$, and $\psi(T)\in p^{f}O$ with $f=\lceil j/2\rceil$. By Fourier inversion, for every $a\in A$,
\[
N\,T(a)=\sum_\psi\psi(T)\overline{\psi(a)}\equiv|T|=|S|(s+1)\pmod{p^fO},
\]
and since both sides are rational integers the congruence holds modulo $p^f$. As $N\equiv s+1\equiv1\pmod p$, $T(a)\equiv|S|\pmod{p^f}$.
\end{proof}


```

---

# Part P7 — Section 4, second half

CHECKS (Lemma 4.2, proof of Thm 1.2, Remark 4.3). Lemma 4.2: the cases c in 2..p-1, c=1 (including 'some line m lies in S because p+1 does not divide p^2+p+1'), c=0. Thm 1.2: n-m in {1,p,p^2}; is it true that no point and no complement of a point is a union of H-orbits, so n-m=1 is excluded? Thm 1.3 with e=1; the converse and lambda = p+1; |nu^{-1}(aB)| = p^3+1, a unital; the Hermitian-form paragraph (semilinearity, h(y,x) = h(x,y)^{s^3}, b^{s^3} = b, non-degeneracy). Remark 4.3: 14, 26, 62 sets for p=2,3,5; 'dimension 15'; 2^31; s=4: 2^21 subsets, 48 sets, 21 lines, the order-7 (index 3) subgroup, types (3,7) and (10,14); s=16 type (75,91); the modulo 2 and 4 consistency sentence.

**Paper text, part P7, LaTeX, verbatim:**

```latex
\begin{lemma}\label{lem:modp}
Let $S$ be a set of points of $\PG(2,p)$, $p$ prime, such that all lines meet $S$ in the same number of points modulo $p$. Then $S$ is empty, a line, the complement of a line, or the whole plane.
\end{lemma}
\begin{proof}
Let $c\in\{0,\dots,p-1\}$ be the common residue. If $2\le c\le p-1$, every line meets $S$ in exactly $c$ points, so $(p+1)|S|=c(p^2+p+1)$; as $\gcd(p^2+p+1,p+1)=1$, $p^2+p+1$ divides $|S|$ and $S$ is empty or the plane, contradicting $1<c<p+1$. If $c=1$, lines meet $S$ in $1$ or $p+1$ points. They cannot all meet $S$ in one point, since $(p+1)\nmid p^2+p+1=p(p+1)+1$, so some line $m$ lies in $S$. A point $P\in S\setminus m$ would put every line through $P$ inside $S$ (each meets $m$ in a point of $S$), so $S$ would be the plane; hence $S$ is $m$ or the plane. If $c=0$, the complement of $S$ is in the case $c=1$.
\end{proof}

\begin{proof}[Proof of Theorem~\ref{thm:class}]
Let $K=\nu^{-1}(S)$ have type $(m,n)$. By Lemma~\ref{lem:nm}, $n-m\in\{1,p,p^2\}$, and $n-m\ne1$, because neither a point nor the complement of a point is a union of $H$-orbits. By Theorem~\ref{thm:cong} with $e=1$ and $j\in\{1,2\}$, all lines of $\PG(2,p)$ meet $S$ in the same number of points modulo $p$, and by Lemma~\ref{lem:modp} $S$ or its complement is a line, as $S\ne\emptyset,A$.

Conversely let $S=aB$. Then $\psi(S)=\psi(a)\psi(B)$, and~\eqref{eq:F} gives $\psi(F)=-p\,\psi(a)\overline{\psi(B)}=\psi(-p\,aB^{(-1)})$ for $\psi\neq1$. Comparing augmentations, $F=\lambda A-p\,aB^{(-1)}$ with $\lambda N-p(p+1)=(p+1)(p^2+1)$, that is, $\lambda=p+1$. So the lines of $\PG(2,p^2)$ meet $\nu^{-1}(aB)$ in $p+1$ or $1$ points, and as $|\nu^{-1}(aB)|=(p+1)(p^2-p+1)=p^3+1$ it is a unital. It is a Hermitian curve, by the following argument, which works for every prime power $s$ (here $s=p$) and does not use~\cite{CEK00}. Lift $a$ to $\mathbb K^*$ and put $b=a^{-1}$; then $x\in\nu^{-1}(aB)$ if and only if $\Tr_{\mathbb K/\F}(b\,\N(x))=0$. On $\mathbb E$, regarded as a $3$-dimensional $\mathbb L$-space, put $h(x,y)=\Tr_{\mathbb E/\mathbb L}(b\,x\,y^{s^3})$. This is $\mathbb L$-linear in $x$ and semilinear in $y$ for the involution $\lambda\mapsto\lambda^{s^3}=\lambda^s$ of $\mathbb L$, it satisfies $h(y,x)=h(x,y)^{s^3}$ because $b^{s^3}=b$, and it is non-degenerate because the trace form is. For $k\in\mathbb K$ we have $k^{s^4}=k^s$, so $\Tr_{\mathbb E/\mathbb L}(k)=\Tr_{\mathbb K/\F}(k)$; hence $h(x,x)=\Tr_{\mathbb K/\F}(b\,\N(x))$, and $\nu^{-1}(aB)$ is the set of isotropic points of the non-degenerate Hermitian form $h$. The complement of a set of type $(1,p+1)$ has type $(p^2-p,p^2)$.
\end{proof}

\begin{remark}\label{rem:comp}
(1) The converse part of the proof works for every prime power $s$: for every line $m$ of $\PG(2,s)$, $\nu^{-1}(m)$ is a Hermitian curve. These curves form the $2$-dimensional linear system $\{x:\Tr_{\mathbb K/\F}(b\,\N(x))=0\}$, $b\in\mathbb K^*$, the analogue for $H$ of the model of~\cite{CEK01}.

(2) We verified Theorem~\ref{thm:class} by exhaustive computation for $p=2$, $3$ and $5$: the unions of $H$-orbits with two intersection numbers are exactly the $p^2+p+1$ unitals and their complements ($14$, $26$ and $62$ sets). For $p=5$ the first search runs over the solutions modulo $5$ of the line conditions, a space of dimension $15$, which suffices because $n-m\ne1$; an independent search over all $2^{31}$ unions of $H$-orbits gives the same $62$ sets.

(3) For $s=p^e$ with $e\ge2$, Theorem~\ref{thm:cong} does not determine $S$. For $s=9$ and the sets relevant to $\PG(3,81)$ it gives $|S\cap m|\in\{2,5,8\}$ for all lines $m$ of $\PG(2,9)$; sets of size $41$ with these intersection numbers satisfy the standard equations (with $20$, $66$ and $5$ lines of the three kinds), so the congruence alone does not exclude them.

(4) Theorem~\ref{thm:class} does not extend to all prime powers. If $s\equiv1\pmod 3$, then $3\mid s^2+s+1$, the subgroup $G_3$ of index $3$ of $G$ contains $H$, and its three orbits are the sets $\nu^{-1}(S)$ for the cosets $S$ of the subgroup of index $3$ of $A$; these are the orbits analysed in~\cite{CD01}. For $s=4$ an exhaustive search over the $2^{21}$ subsets $S\subseteq A$ gives $48$ two-intersection sets: the $21$ lines of $\PG(2,4)$ and their complements, and the three cosets of the subgroup of order $7$ of $A$, which are Baer subplanes of $\PG(2,4)$, and their complements. So each orbit of $G_3$ in $\PG(2,16)$ is a set of $91$ points of type $(3,7)$, and its complement has type $(10,14)$. For $s=16$ a direct computation shows that the orbits of $G_3$ in $\PG(2,256)$ have type $(75,91)$. These examples are consistent with Theorem~\ref{thm:cong}: for $s=4$ ($j=2$) the lines of $\PG(2,4)$ meet a Baer subplane in $1$ or $3$ points, and for $s=16$ ($j=4$) the lines of $\PG(2,16)$ meet the corresponding coset, of $91$ points, in $3$ or $7$ points, all congruent to $|S|$ modulo $2$ and $4$ respectively.
\end{remark}


```

---

# Part P8 — Section 5, PG(3,s^2)

CHECKS (section 5 and Cor 1.4). The Tallini Scafati paragraph, the plane-section argument, the sizes m(s^2+s+1) or n(s^2-s+1). The proof: r not dividing 2 so g in PGL(4,q); ord_r(q) = 3 and gcd(r,q-1) = 1 so g lifts to M with M^r = I; semisimple, characteristic polynomial a product of irreducible cubics and x-1; an invariant plane pi_0 on which g has order r; the r-part of |PGL(3,q)| is r so <g> is a conjugate of the order-r subgroup of a Singer group; Thm 1.2 applies to K cap pi_0; the final inequality for p >= 3. The primes p <= 100 with p^2-p+1 prime, and the p=5, p=11 remarks.

**Paper text, part P8, LaTeX, verbatim:**

```latex
\section{Sets of type \texorpdfstring{$(m,m+s)$ in $\PG(3,s^2)$}{(m,m+s) in PG(3,s\textasciicircum 2)}}\label{sec:3d}

Let $K$ be a set of type $(m,n)$ with respect to lines in $\PG(3,q)$ that is not a trivial example (a point, a plane or the complement of one, for which $n-m\in\{1,q\}$). By~\cite{TS72}, $q=s^2$ is an odd square, $n-m=s$ and, up to complementation, $m=(s-1)^2/2$, $n=(s^2+1)/2$. Every plane $\pi$ meets $K$ in a planar set of type $(m,n)$: the lines of $\pi$ meet $K$ in $m$ or $n$ points, and if all of them met it in the same number $c$, then $K\cap\pi$ would be empty or all of $\pi$ (by the argument in Lemma~\ref{lem:modp}), forcing $c\in\{0,q+1\}$, which is not in $\{m,n\}$. A planar set of type $(m,n)$ in $\PG(2,s^2)$ has $m(s^2+s+1)$ or $n(s^2-s+1)$ points~\cite{Bal26}.

\begin{proof}[Proof of Corollary~\ref{cor:3d}]
Let $q=p^2$ with $p$ odd, let $K$ be a set of type $(m,m+p)$ with respect to lines in $\PG(3,q)$, which is not a trivial example, and let $g$ be a collineation of prime order $r=p^2-p+1$ fixing $K$; $r\ge7$ is odd. As $r\nmid2=|\mathrm{Aut}(\F_q)|$, $g\in\PGL(4,q)$. Since $r\mid q^2+q+1$ and $r\nmid q-1=(p-1)(p+1)$, the element $q$ has order $3$ modulo $r$. As $\gcd(r,q-1)=1$, $g$ lifts to a matrix $M$ with $M^r=I$; $M$ is semisimple, its eigenvalues are $r$-th roots of unity, and over $\F_q$ its characteristic polynomial is a product of irreducible cubics and factors $x-1$. Hence $M$ is the sum of an irreducible cubic block and a $1\times1$ block, so $g$ fixes a plane $\pi_0$ and acts on it with order $r$. Since $\gcd(p^2+p+1,p^2-p+1)=1$ and $r^2\nmid q^2+q+1$, the $r$-part of $|\PGL(3,q)|=q^3(q^3-1)(q^2-1)$ is $r$, so $\langle g\rangle$ acts on $\pi_0$ as a group conjugate to the subgroup $H$ of a Singer group. Thus $K\cap\pi_0$ is a union of $H$-orbits of type $(m,m+p)$ with $m=(p-1)^2/2$ or $m=(p^2+1)/2$. By Theorem~\ref{thm:class} it has type $(1,p+1)$ or $(p^2-p,p^2)$; but $(p-1)^2/2\ne1,p^2-p$ and $(p^2+1)/2\ne1,p^2-p$ for $p\ge3$.
\end{proof}

The primes $p\le100$ for which $p^2-p+1$ is prime are $2,3,7,13,67$ and $79$. For $p=5$ the order $21$ is composite; elements of order $7$ act on an invariant plane through the subgroup of order $7$ of a Singer group, which is not covered by Theorem~\ref{thm:class}; they were excluded by a computer search in~\cite[Proposition~8.1]{Bal26}. For $p=11$, $p^2-p+1=111=3\cdot37$, and elements of order $37$ remain open.


```

---

# Part P9 — Section 6, the case s=9

CHECKS (section 6, Prop 1.5). 32.91 = 2912, 41.73 = 2993, only 2993 divisible by 73. Projection: Z_91 = Z_7 x Z_13, n_k in {0..7}, sum n_k = 41, the sums in {224,...,287} congruent to 8 mod 9; '6 free coordinates'; 12090 vectors in 314 orbits under k -> mk+t, m in {1,3,9}. Lift: the constraints, all 314 infeasible, the second model with |X| = 50, the symmetry breaking x_{k_0} = 1, the unital controls, CaDiCaL's failure, the HiGHS/meet-in-the-middle recomputation, 'no certificate of infeasibility'. Also check the final PG(3,81) sentence.

**Paper text, part P9, LaTeX, verbatim:**

```latex
\section{The case \texorpdfstring{$s=9$}{s=9}}\label{sec:81}

Here $q=81$, $(m,n)=(32,41)$, and planar sets of this type have $32\cdot91=2912$ or $41\cdot73=2993$ points; only the second size is divisible by $|H|=73$. A union of $H$-orbits with $2993$ points is $\nu^{-1}(S)$ with $S\subseteq A=\Z_{91}$, $|S|=41$, and the condition is that all coefficients of $F=S\cdot\nu(\ell_1)^{(-1)}$ lie in $\{32,41\}$.

For an independent check we also use the dual set. Write $F=mA+(n-m)X$ with $X\subseteq A$; then $\nu^{-1}(X)$ indexes the $H$-orbits of lines of $\PG(2,s^2)$ that meet $K$ in $n$ points.

\begin{lemma}\label{lem:dual}
In this situation, with $n-m=s$, $X^{(-1)}\cdot\nu(\ell_1)^{(-1)}=s\,S^{(-1)}+cA$ for an integer $c$. Hence $\nu^{-1}(X^{(-1)})$ has type $(c,c+s)$, and every translate $aB^{(-1)}$ meets $X$ in a number of points congruent to $|X|$ modulo $p^{\lceil e/2\rceil}$.
\end{lemma}
\begin{proof}
Let $\psi\ne1$. By~\eqref{eq:F}, $s\psi(X)=-\psi(S)\overline{\psi(B)}^{\,2}$, and by Theorem~\ref{thm:norm} (with $\ell_1$ chosen so that $a=1$) $\psi(\nu(\ell_1))=-\psi(B)^2$. Hence
\[
\psi\bigl(X^{(-1)}\nu(\ell_1)^{(-1)}\bigr)=\overline{\psi(X)}\cdot\bigl(-\overline{\psi(B)}^{\,2}\bigr)=\frac{\overline{\psi(S)}\,\psi(B)^2\,\overline{\psi(B)}^{\,2}}{s}=s\,\psi(S^{(-1)}),
\]
using $\psi(B)\overline{\psi(B)}=s$. So $X^{(-1)}\nu(\ell_1)^{(-1)}-sS^{(-1)}$ is a multiple of $A$. The last statement is Theorem~\ref{thm:cong} applied to $X^{(-1)}$, since $|X^{(-1)}\cap aB|=|X\cap a^{-1}B^{(-1)}|$.
\end{proof}

\begin{proof}[Proof of Proposition~\ref{prop:81}]
We used the cyclic model $A=\Z_{91}$ with the Singer difference set $D$ of $\PG(2,81)$ reduced modulo $91$ (which is $2A-B'\cdot B'$ for a Singer difference set $B'$ of $\PG(2,9)$, by Theorem~\ref{thm:norm}).

\emph{Projection.} Write $\Z_{91}=\Z_7\times\Z_{13}$ and let $n_k=|S\cap(k+13\Z_{91})|\in\{0,\dots,7\}$ for $k\in\Z_{13}$. Summing the conditions over the seven $u\equiv t\pmod{13}$ gives $\sum_kn_k=41$ and $\sum_{d\in D}n_{(d+t)\bmod 13}\in\{224,233,\dots,287\}$, all congruent to $8$ modulo~$9$. Solving these congruences modulo $9$ (by elimination with unit pivots, then over $\F_3$) leaves $6$ free coordinates; running over them gives exactly $12090$ vectors $n$, in $314$ orbits under $k\mapsto mk+t$ with $m\in\{1,3,9\}$, the maps induced by translations and by the multipliers of $D$.

\emph{Lifting with the congruence.} For each orbit representative we asked CP-SAT for $S$ with the prescribed $n_k$, all coefficients of $F$ in $\{32,41\}$, and, by Theorem~\ref{thm:cong} with $j=e=2$, $|S\cap aB'|\in\{2,5,8\}$ for all $a$. All $314$ problems are infeasible. With one CP-SAT worker, $284$ of them were decided in less than $10$ seconds (median $0.2$ seconds) and the slowest in $652$ seconds; three problems that had reached a first time limit of $120$ seconds were decided when rerun ($184$, $425$ and $467$ seconds). The whole lift took about one CPU hour.

\emph{Check.} We solved all $314$ problems again with a second model, which adds $0/1$ variables for the set $X$ of Lemma~\ref{lem:dual}, linked to $S$ by the line conditions, together with $|X|=50$ and, by Lemma~\ref{lem:dual}, $|X\cap aB'^{(-1)}|\in\{2,5,8\}$ for all $a$. Again all $314$ problems are infeasible. With a limit of $900$ seconds, $310$ were decided ($281$ in less than $10$ seconds); three of the other four were decided when rerun with a limit of one hour ($1032$, $2815$ and $2836$ seconds), and the last one, which was still undecided after an hour, in $1205$ seconds after adding the symmetry breaking $x_{k_0}=1$ for a fibre $k_0$ with $0<n_{k_0}<7$ (the translations by multiples of $13$ fix every fibre, act transitively on it, and preserve all the conditions) and changing the random seed. Fourteen problems that were solved twice, by two processes, gave the same answer in nearly the same time. CaDiCaL, with either set of constraints, did not decide the first problem within ten minutes, so both models were solved with CP-SAT (one worker); a check with a different solver is described below.

\emph{Controls.} All three programs, run for unitals (type $(1,10)$, $730$ points), find them; this also fixes the orientation of the lines $aB'$ used in the congruence (Theorem~\ref{thm:cong} refers to $S\cdot B^{(-1)}$, and a wrong orientation would exclude the unitals). Without the congruence, the first lift had not been decided by CP-SAT after ten minutes, nor by CaDiCaL after four.

\emph{Independent re-computation.} We repeated the computation with separately written programs. The sets $\nu(\ell_1)$ and $B$ were computed from one primitive element of $\F_{3^{12}}$, so that $\nu(\ell_1)=2A-B\cdot B$ holds with $a=1$ and the orientation of the lines in the congruence needs no choice. The projected vectors were enumerated by a meet-in-the-middle search instead of modular elimination, which again gives $12090$ vectors in $314$ orbits. The lifting problems (first model) were solved with the MIP solver HiGHS instead of CP-SAT: all $314$ are infeasible (one thread per problem, limit $600$ seconds; median $2.6$ seconds, slowest $380$ seconds, $1.1$ CPU hours in total), and the same model, set up for unitals, finds one. None of these computations produces a certificate of infeasibility that could be checked independently of the solver.

The consequence for $\PG(3,81)$ follows as in the proof of Corollary~\ref{cor:3d}: $73$ is prime, $81$ has order $3$ modulo $73$, $73\nmid 2$, and $73^2\nmid81^2+81+1$, and the plane section has $2993$ points because $73\nmid2912$.
\end{proof}


```

---

# Part P10 — Section 7 and bibliography

CHECKS (section 7 and bibliography). The two open questions, in particular 'for s=4 the Hermitian curves, their complements and the unions of one or two of these orbits are the only examples' -- check it against the 48 sets of Remark 4.3(4) and the 3 cosets of the index-3 subgroup; the sentence on prime divisors r of s^2-s+1 with r < s^2-s+1. The Data and code paragraph: accurate, and does it claim any formal verification? The Acknowledgement: it must not claim a hand check, Lean or peer review. Every bibliography entry: authors, title, journal, volume, year, pages, DOI -- [FMX16] 43 (2016) 851-875; [CEK01] 14 (2001) 119-125; [CD01] no pages; [Ih24] arXiv:2411.16288; [Mar26] and '(not peer reviewed)'; [MWX19] arXiv:1809.03007 (2018); [Mom17] arXiv:1705.07623; [TS72]. Flag any wrong, incomplete or misplaced citation.

**Paper text, part P10, LaTeX, verbatim:**

```latex
\section{Concluding remarks}

Theorem~\ref{thm:class} reduces the $H$-invariant two-intersection sets of $\PG(2,p^2)$ to the classical unitals by an argument modulo $p$ in the quotient plane. Two questions remain natural. First, the conclusion of Theorem~\ref{thm:class} fails for $s=4$ and $s=16$ because of the orbits of the subgroup of index $3$ (Remark~\ref{rem:comp}(4)); for $s=4$ the Hermitian curves, their complements and the unions of one or two of these orbits are the only examples. Is this true for every prime power $s$, the orbits of index $3$ occurring only when $s\equiv1\pmod3$? For $s=9$ the congruence of Theorem~\ref{thm:cong} does not suffice on its own (Remark~\ref{rem:comp}(3)). Second, the prime divisors $r$ of $s^2-s+1$ with $r<s^2-s+1$ (such as $r=7$ for $s=5$ and $r=37$ for $s=11$) give quotients by smaller subgroups, for which the character values of the Singer difference set are no longer lifted from $\F_{s^3}$, and the argument only applies to the part of the Fourier transform supported on characters trivial on $H$.

\medskip\noindent\textbf{Data and code.} The supplementary archive contains the programs (Singer difference sets, the identity check, the exhaustive classification for $p\le5$, and the search for $s=9$) and their logs. Its folder \texttt{check} contains the independent re-computation: the identity with one primitive element for $s\le16$, the search over all unions of $H$-orbits for $s\in\{2,3,4,5\}$, the orbits of index $3$ for $s=16$, the even-$s$ description of Remark~\ref{rem:norm}(4), and the meet-in-the-middle enumeration and HiGHS lifts for $s=9$.

\medskip\noindent\textbf{Acknowledgement.} The literature search, computations, first draft and revision were produced with the assistance of Claude (Anthropic); the author is responsible for the content.

\begin{thebibliography}{99}
\bibitem{Bal26} J. Bald, Two-intersection sets with respect to lines in three-dimensional spaces of odd square order: plane sections, symmetry, and the case $q=9$, preprint (2026).
\bibitem{BBW91} A. Blokhuis, A. E. Brouwer, H. A. Wilbrink, Hermitian unitals are code words, \emph{Discrete Math.} 97 (1991) 63--68.
\bibitem{CK86} R. Calderbank, W. M. Kantor, The geometry of two-weight codes, \emph{Bull. London Math. Soc.} 18 (1986) 97--122.
\bibitem{CD01} J. Coykendall, J. Dover, Sets with few intersection numbers from Singer subgroup orbits, \emph{European J. Combin.} 22 (2001), doi:10.1006/eujc.2000.0471.
\bibitem{CEK00} A. Cossidente, G. L. Ebert, G. Korchm\'aros, A group-theoretic characterization of classical unitals, \emph{Arch. Math.} 74 (2000) 1--5.
\bibitem{CEK01} A. Cossidente, G. L. Ebert, G. Korchm\'aros, Unitals in finite Desarguesian planes, \emph{J. Algebraic Combin.} 14 (2001) 119--125, doi:10.1023/A:1011981711246.
\bibitem{FMX16} T. Feng, K. Momihara, Q. Xiang, Three-valued Gauss periods, circulant weighing matrices and association schemes, \emph{J. Algebraic Combin.} 43 (2016) 851--875, doi:10.1007/s10801-016-0664-z.
\bibitem{FHT86} J. C. Fisher, J. W. P. Hirschfeld, J. A. Thas, Complete arcs in planes of square order, \emph{Ann. Discrete Math.} 30 (1986) 243--250.
\bibitem{Giu02} L. Giuzzi, A characterisation of classical unitals, \emph{J. Geom.} 74 (2002) 86--89.
\bibitem{HP01} N. Hamilton, T. Penttila, Sets of type $(a,b)$ from subgroups of $\Gamma L(1,p^R)$, \emph{J. Algebraic Combin.} 13 (2001) 67--76.
\bibitem{Ih24} F. Ihringer, A survey of Cameron--Liebler sets and low degree Boolean functions in Grassmann graphs, arXiv:2411.16288.
\bibitem{Kes81} B. C. Kestenband, Unital intersections in finite projective planes, \emph{Geom. Dedicata} 11 (1981) 107--117.
\bibitem{LN97} R. Lidl, H. Niederreiter, \emph{Finite Fields}, 2nd ed., Encyclopedia Math. Appl. 20, Cambridge University Press, 1997.
\bibitem{Mar26} L. Marshall, No set of type $(2,5)$ with respect to lines in $\PG(3,9)$: computer-assisted proof with checkers, software and certificates, v1.0.1, 2026, \url{https://github.com/LeeMarshall1113/pg39-type25}, doi:10.5281/zenodo.24451165 (not peer reviewed).
\bibitem{Mom17} K. Momihara, Construction of strongly regular Cayley graphs based on three-valued Gauss periods, arXiv:1705.07623 (2017).
\bibitem{MWX19} K. Momihara, Q. Wang, Q. Xiang, Cyclotomy, difference sets, sequences with low correlation, strongly regular graphs, and related geometric substructures, survey, arXiv:1809.03007 (2018).
\bibitem{Sch02} B. Schmidt, \emph{Characters and Cyclotomic Fields in Finite Geometry}, Lecture Notes in Math. 1797, Springer, 2002.
\bibitem{SW02} B. Schmidt, C. White, All two-weight irreducible cyclic codes?, \emph{Finite Fields Appl.} 8 (2002) 1--17.
\bibitem{TS72} M. Tallini Scafati, Calotte di tipo $(m,n)$ in uno spazio di Galois $S_{r,q}$, \emph{Atti Accad. Naz. Lincei Rend. Cl. Sci. Fis. Mat. Natur.} (8) 53 (1972) 71--81.
\end{thebibliography}
\end{document}

```
