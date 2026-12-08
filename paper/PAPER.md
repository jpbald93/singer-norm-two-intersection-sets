# Norms of Lines and Two-Intersection Sets Invariant under the Singer Subgroup of Order q − √q + 1

*Final version, 2026-12-07. Lean tree at `ed6783d`, the commit the counts of Section 10 come from; repository https://github.com/jpbald93/singer-norm-two-intersection-sets.*

*Josh Bald*

*Independent researcher, Ontario, Canada — jpbald93@gmail.com — ORCID 0009-0002-1317-6489*

*7 December 2026*

## Abstract

Let $s$ be a prime power and $H$ the subgroup of order $s^2-s+1$ of a Singer group of $\PG(2,s^2)$. The relative norm $\F_{s^6}\to\F_{s^3}$ identifies the orbit space of $H$ with $\PG(2,s)$. We show that the norm image of every line of $\PG(2,s^2)$ is a translate of twice $\PG(2,s)$ minus $B\cdot B$, $B$ the trace-zero line: for odd $s$ a non-degenerate conic counted once with its internal points counted twice, for even $s$ a line counted once with $s(s-1)/2$ points counted twice. This determines the $H$-invariant two-intersection sets for $s=p$ prime: they are exactly the Hermitian curves that are unions of $H$-orbits, and their complements, which gives an independent proof, for $\PG(2,p^2)$ with $p$ prime, of the Cossidente–Ebert–Korchmáros characterisation of the classical unital. For $s=t^2$ the preimages under $\nu$ of the cosets of the order-$t^2+t+1$ subgroup are $H$-invariant sets of type $(t+1,s+t+1)$, and for $s=16,25,64$ index-$3$ orbits are further examples. For $s=p^e$ the image of an $H$-invariant set whose two intersection numbers differ by $p^j$ meets every line of $\PG(2,s)$ in a number congruent to the size of its image modulo $p^{\lceil j/2\rceil}$. As applications to the sets of type $(m,m+s)$ with respect to lines in $\PG(3,s^2)$, whose existence has been open for five decades (for $q=9$ an exclusion is announced), such a set admits no collineation of order $s^2-s+1$ when $s$ is an odd prime and $s^2-s+1$ is prime, and, combining the congruence with a computer search, none of order $73$ when $s=9$.

## 1. Introduction {#sec:intro}

### The problem {#sec:problem}

Let $q$ be a prime power. A set $K$ of points of a projective space has *type $(m,n)$ with respect to lines*, $m<n$, if every line meets $K$ in $m$ or $n$ points and both numbers occur. In the plane $\PG(2,q)$ these *two-intersection sets*, when they span the plane, are equivalent to projective two-weight codes of dimension three and to certain strongly regular graphs [CK86]; examples are maximal arcs, unions of Baer subplanes and unitals. In $\PG(3,q)$, Tallini Scafati [TS72] proved that a set of type $(m,n)$ with respect to lines that is not a trivial example forces $q=s^2$ to be an odd square, $n-m=s$ and, up to complementation, $m=(s-1)^2/2$. No such set is known. The activity of the last decade on sets of type $(m,n)$ in $\PG(3,q)$ counts intersections with planes, a different count from the one above, and constructs none of the kind asked for here; the smallest case $q=9$ was singled out in Ihringer's survey [Ih24, Sec. 5.2], a computer-assisted non-existence proof for $q=9$ was announced by Marshall [Mar26], and [Bal26] studies the symmetries of hypothetical examples for $q=9$, $q=25$ and $q=49$.

This note studies the planar problem behind the symmetries of Singer type. Fix a Singer group $G$ of $\PG(2,s^2)$, a cyclic group of order $s^4+s^2+1=(s^2+s+1)(s^2-s+1)$ acting regularly on points and on lines, and let $H$ be its subgroup of order $s^2-s+1$. The orbits of $H$ are complete $(s^2-s+1)$-arcs except when $s=2$, where the orbit is a triangle in $\PG(2,4)$ (Kestenband [Kes81]; Fisher, Hirschfeld and Thas [FHT86]), and the Hermitian curves invariant under $H$ are unions of $s+1$ such orbits; conversely, Cossidente, Ebert and Korchmáros [CEK00] proved that a *unital* fixed by $H$ is classical (a shorter proof is due to Giuzzi [Giu02]), and Blokhuis, Brouwer and Wilbrink [BBW91] characterised the Hermitian unitals as the unitals in the $p$-ary code of the plane. We ask which unions of $H$-orbits have exactly two intersection numbers, without assuming that they are unitals.

The orbit space $G/H$ has $s^2+s+1$ elements, and under the relative norm $\F_{s^6}^*\to\F_{s^3}^*$ it becomes the point set of $\PG(2,s)$ (Section \ref{sec:setting}). Our first result describes the image of a line.

### Results {#sec:results}

Write $\nu\colon\PG(2,s^2)\to\PG(2,s)$ for the map induced by the norm, and let $B=\{y\in A:\Tr_{\K/\F}(y)=0\}$ be the trace-zero line of $\PG(2,s)$ in the Singer representation $\PG(2,s)=\F_{s^3}^*/\F_s^*$, where $A=\F_{s^3}^*/\F_s^*$ is the Singer group. Theorem \ref{thm:norm} states that for every line $\ell$ of $\PG(2,s^2)$ there is $a\in\F_{s^3}^*/\F_s^*$ with $\nu(\ell)=a(2\PG(2,s)-B\cdot B)$ in the group ring of $\F_{s^3}^*/\F_s^*$, and that for odd $s$ the product $B\cdot B$ is a non-degenerate conic counted once together with its external points counted twice, so that $\nu(\ell)$ is a conic counted once with its internal points counted twice. The multiplicities $0,1,2$ of $\nu(\ell)$ are the three-valued Gauss periods of index $s^2+s+1$ of $\F_{s^6}$, the period of a class $a$ being $s^2\nu(\ell_1)(a)-M$ with $M=s^2-s+1$. In group-ring form the identity is equivalent to the identity $g_{E,N}=-(sB-\Z_N)^2$ for the Gauss sums that Feng, Momihara and Xiang obtain in [FMX16, §4.1], where the three values are read off the intersection of a line with a conic. What this note adds is the norm interpretation of the multiplicity vector, the explicit description of the conic as the set $B^{[2]}$ of squares counted once with its external points counted twice, and the reading of the same identity in characteristic two, where $B^{[2]}=B$ and the conic degenerates to a line.

Theorem \ref{thm:cong} transfers the planarity to a congruence modulo $p$: if $K=\nu^{-1}(S)$ is a union of $H$-orbits of type $(m,n)$ with $n-m=p^j$, then every line of $\PG(2,s)$ meets $S$ in a number of points congruent to $|S|$ modulo $p^{\lceil j/2\rceil}$. For $s=p$ prime this forces $S$, or its complement, to be a line (Theorem \ref{thm:class}), so that the only $H$-invariant two-intersection sets are the Hermitian curves and their complements. The proof does not use [CEK00]; for the planes $\PG(2,p^2)$ it therefore gives an independent proof of their characterisation. The conclusion does not extend to all prime powers: for every square $s=t^2$ the inverse images under $\nu$ of the cosets of the subgroup of $A$ of order $t^2+t+1$ (the Baer subplanes of the Singer model) are further $H$-invariant two-intersection sets, of type $(t+1,s+t+1)$ (Proposition \ref{prop:baer}); and for $s=16$, $25$ and $64$ the orbits of the subgroup of index $3$ of $G$ are further examples (Remark \ref{rem:comp}(4), and see Coykendall and Dover [CD01]).

Two applications to $\PG(3,s^2)$ follow. Corollary \ref{cor:3d} excludes collineations of order $p^2-p+1$ for sets of type $(m,m+p)$ in $\PG(3,p^2)$ when $p$ is an odd prime and $p^2-p+1$ is prime; for $p=3$ this recovers, without a computer, the exclusion of order $7$ obtained in [Bal26] by two searches, and for $p=7$ it replaces the search of [Bal26, Remark 14]. Proposition \ref{prop:81} excludes order $73$ for $s=9$ by combining the congruence with a lift computation over the $314$ orbits of projected vectors, each of which is reported infeasible by two CP-SAT models and by an independently written MIP model solved with HiGHS; no solver certificate is supplied.

### What is not claimed {#sec:notclaimed}

The identity $\nu(\ell)=a(2\PG(2,s)-B\cdot B)$, the three-valued periods behind it and the reading of the $0,1,2$ pattern through a conic are [FMX16, §4.1]'s, in Gauss-sum form; we claim the norm interpretation, the explicit description of the conic as the squares $B^{[2]}$ with the external points counted twice, its reading in characteristic two (the second clause of Theorem \ref{thm:norm}, not a separate construction), and the consequences below. The characterisation of the $H$-fixed classical unital is [CEK00]'s theorem; we give an independent proof of its restriction to the planes $\PG(2,p^2)$ with $p$ prime. The Hermitian-curve model of the quotient plane is the $H$-analogue of the model of [CEK01], as we say in Remark \ref{rem:comp}(1). The index-$3$ examples of Remark \ref{rem:comp}(4) are those analysed by Coykendall and Dover [CD01] and by Brouwer, and as two-weight codes they are the classical semiprimitive case of Baumert--McEliece [BM72] and of Schmidt--White [SW02], so their two-weight property is not claimed as new; the types $(3,7)$, $(10,14)$ and $(75,91)$ are parameters of those known examples. The Baer-subplane family of Proposition \ref{prop:baer} is the subfield family of the literature --- its $s=9$ case is the $[949,3,936]_{81}$ code of [DGM+08, Table 1] --- and we claim its derivation here, not priority. The divisibility in Lemma \ref{lem:nm} is proved in a Lean 4 development in the deposit, with its gate, its axiom audit and its coverage table, and so are Lemma \ref{lem:nu}, Lemma \ref{lem:singer} and Lemma \ref{lem:dh} in the case $m=2$ for every $q$, together with Theorem \ref{thm:norm} in group-ring form for every line when $s$ is odd; of Theorem \ref{thm:cong} the tree proves the group-ring layer, the $\mathfrak p$-adic step and Dedekind's factorisation step, but not the identification of the ring of integers of $\mathbb Q(\zeta_N)$ with $\Z[\zeta_N]$. Apart from these statements nothing in this paper is machine-checked in the sense of a proof assistant, and Section \ref{sec:verification} says exactly what the tree covers. The results of Sections \ref{sec:normmap} to \ref{sec:3d}, and Proposition \ref{prop:81} up to its last step, are proved by hand; the computer enters in Section \ref{sec:computations} for the enumerations, and in the last step of Proposition \ref{prop:81}, which reports that $314$ finite integer programs are infeasible and supplies no independently checkable certificate.

### Related work {#sec:related}

Two-intersection sets that are orbits of a single subgroup of a Singer group correspond to two-weight
irreducible cyclic codes, which Schmidt and White studied and conjecturally classified [Sch02; SW02];
Coykendall and Dover [CD01] studied the sets arising from orbits of Singer subgroups and, for the
complete-arc orbits and the classical unitals, introduced the incidence structure isomorphic to
$\PG(2,\sqrt q)$ that is the quotient plane of this note — they are the closest precedent, and their
index-$3$ examples are those of Remark \ref{rem:comp}(4); Hamilton and Penttila [HP01] constructed sets of
type $(a,b)$ from unions of orbits of powers of Singer cycles. The survey of Momihara, Wang and Xiang
[MWX19] collects the constructions and non-existence results for unions of cyclotomic classes; we found no
classification of the unions of orbits of the subgroup of order $q-\sqrt q+1$ with two intersection
numbers. Cossidente, Ebert and Korchmáros [CEK01] modelled $\PG(2,q)$ by a $2$-dimensional linear system
of Hermitian curves of $\PG(2,q^2)$, whose points are the orbits of a diagonal group of order $(q+1)^2$;
the quotient by $H$ gives the analogous model for the Singer subgroup (Remark \ref{rem:comp}(1)). Like
[BBW91], our proofs work modulo $p$, but in the quotient plane $\PG(2,s)$ rather than in $\PG(2,s^2)$.

## 2. Setting and statements {#sec:setting}

Throughout, $s$ is a prime power, $p$ its characteristic and $s=p^e$. Put $\E=\F_{s^6}$, $\K=\F_{s^3}$, $\BBL=\F_{s^2}$ and $\F=\F_s$. The points of $\PG(2,s^2)$ are the elements of $G=\E^*/\BBL^*$, and its lines are the sets $c\ell_1$, $c\in G$, with $\ell_1=\{x\in G:\Tr_{\E/\BBL}(x)=0\}$; multiplication by a generator of $G$ is a Singer cycle. Likewise the points of $\PG(2,s)$ are the elements of $A=\K^*/\F^*$ and its lines are the sets $aB$, $a\in A$, with $B=\{y\in A:\Tr_{\K/\F}(y)=0\}$. We write $N=s^2+s+1=|A|$. For a set $K$ of points we write $|K|$ for its size, and for a line $\ell$ we write $|K\cap\ell|$ for the number of its points on $\ell$.

For a subset or multiset $X$ of an abelian group we use the same letter for the element $\sum_x[x]$ of the group ring, write $X^{(-1)}=\sum_x[x^{-1}]$, and for a character $\psi$ put $\psi(X)=\sum_x\psi(x)$. For $X,Y$ in $\Z[A]$, the coefficient of $a$ in $X\cdot Y^{(-1)}$ is $\sum_y X(ay)Y(y)$, where $X(z)$ is the coefficient of $z$; when $X$ and $Y$ are sets this is $\#\{(x,y): x=ay\}$. In particular, for a set $S\subseteq A$ the coefficient of $a$ in $S\cdot B^{(-1)}$ is $|S\cap aB|$, the number of points of $S$ on the line $aB$. For a set $X$ of points of $\PG(2,s^2)$, $\nu(X)$ is the pushforward multiset: the coefficient of $a$ in $\nu(X)$ is the number of points of $X$ whose norm class is $a$, so $\nu(X)$ is a set only when $\nu$ is injective on $X$, which it is not.

Let $\chi$ be a multiplicative character of a finite field $\F_Q$ and $\psi_Q$ its canonical additive character; the Gauss sum is $g_Q(\chi)=\sum_{x\in\F_Q^*}\chi(x)\psi_Q(x)$, and $|g_Q(\chi)|^2=Q$ for $\chi\neq1$.

\begin{lemma}[The norm map]\label{lem:nu}
The norm $\N=\N_{\E/\K}$, $x\mapsto x^{s^3+1}$, induces a surjective homomorphism $\nu\colon G\to A$ whose kernel $H$ has order $s^2-s+1$. The orbits of $H$ on points of $\PG(2,s^2)$ are the fibres of $\nu$.
\end{lemma}

\begin{lemma}[Singer]\label{lem:singer}
Let $\F_Q\supseteq\F_{Q'}$ with $[\F_Q:\F_{Q'}]=3$, and let $\chi\neq1$ be a character of $\F_Q^*$ that is trivial on $\F_{Q'}^*$. Then $\sum_{x\in D}\chi(x)=g_Q(\chi)/Q'$, where $D=\{x\in\F_Q^*/\F_{Q'}^*:\Tr_{\F_Q/\F_{Q'}}(x)=0\}$.
\end{lemma}

\begin{lemma}[Davenport--Hasse lifting]\label{lem:dh}
If $\chi$ is a non-trivial character of $\F_Q^*$ and $\F_{Q^m}\supseteq\F_Q$, then $-g_{Q^m}(\chi\circ\N_{\F_{Q^m}/\F_Q})=(-g_Q(\chi))^m$.
\end{lemma}

\begin{theorem}[The norm image of a line]\label{thm:norm}
Let $\nu\colon\PG(2,s^2)\to\PG(2,s)$ be the map induced by the norm, and let $B=\{y\in A:\Tr_{\K/\F}(y)=0\}$ be the trace-zero line of $\PG(2,s)$ in the Singer representation $\PG(2,s)=\F_{s^3}^*/\F_s^*$. For every line $\ell$ of $\PG(2,s^2)$ there is $a\in\F_{s^3}^*/\F_s^*$ such that, in the group ring $\Z[\F_{s^3}^*/\F_s^*]$,
$$
\nu(\ell)=a\bigl(2\,\PG(2,s)-B\cdot B\bigr).
$$
If $s$ is odd, $B\cdot B=C+2\Ext(C)$ for a non-degenerate conic $C$, so $\nu(\ell)$ is the conic $aC$ counted once with its internal points counted twice. If $s$ is even, $B\cdot B=B+2E$, where $E=\{yz:y,z\in B,\ y\ne z\}$ has $s(s+1)/2$ points, so $\nu(\ell)$ is the line $aB$ counted once and the $s(s-1)/2$ points of $a\bigl(A\setminus(B\cup E)\bigr)$ counted twice.
\end{theorem}

Here $\Ext(C)$ and $\Int(C)$ denote the external and internal points of $C$ (the points on two and on no tangents).

\begin{theorem}[The congruence]\label{thm:cong}
Let $s=p^e$, and let $K=\nu^{-1}(S)$ be a union of $H$-orbits of type $(m,n)$ with respect to lines of $\PG(2,s^2)$, with $n-m=p^j$. Then every line of $\PG(2,s)$ meets $S$ in a number of points congruent to $|S|$ modulo $p^{\lceil j/2\rceil}$.
\end{theorem}

\begin{lemma}\label{lem:nm}
If $K$ is a set of type $(m,n)$ with respect to lines in $\PG(2,q)$, then $n-m$ divides $q$. If $n-m=1$, then $K$ or its complement is a single point.
\end{lemma}

\begin{lemma}\label{lem:modp}
Let $S$ be a set of points of $\PG(2,p)$, $p$ prime, such that all lines meet $S$ in the same number of points modulo $p$. Then $S$ is empty, a line, the complement of a line, or the whole plane.
\end{lemma}

\begin{theorem}[The classification]\label{thm:class}
Let $p$ be a prime and $H$ the subgroup of order $p^2-p+1$ of a Singer group of $\PG(2,p^2)$. A non-empty proper set of points of $\PG(2,p^2)$ that is a union of $H$-orbits has exactly two intersection numbers with lines if and only if it or its complement is $\nu^{-1}(m)$ for a line $m$ of $\PG(2,p)$. These $p^2+p+1$ sets are Hermitian curves, and with their complements they make up the $2(p^2+p+1)$ classified sets.
\end{theorem}

\begin{corollary}[No collineation of order $p^2-p+1$]\label{cor:3d}
Let $p$ be an odd prime such that $r=p^2-p+1$ is prime, for instance $p\in\{3,7,13,67,79\}$. Then no set of type $(m,m+p)$ with respect to lines in $\PG(3,p^2)$ admits a collineation of order $r$.
\end{corollary}

The condition $n-m=p$ excludes the trivial examples: a collineation of order $r$ fixes a plane and a point (see the proof in Section \ref{sec:3d}), which are sets of type $(1,p^2+1)$ and $(0,1)$.

\begin{lemma}[The dual set]\label{lem:dual}
Let $K=\nu^{-1}(S)$ have type $(m,m+s)$ with $n-m=s$, put $F=S\cdot\nu(\ell_1)^{(-1)}$, and write $F=mA+sX$ with $X\subseteq A$. Then $X^{(-1)}\cdot\nu(\ell_1)^{(-1)}=s\,S^{(-1)}+cA$ for an integer $c$; hence $\nu^{-1}(X^{(-1)})$ has type $(c,c+s)$, and every translate $aB^{(-1)}$ meets $X$ in a number of points congruent to $|X|$ modulo $p^{\lceil e/2\rceil}$.
\end{lemma}

\begin{proposition}[The case $s=9$, computer-assisted]\label{prop:81}
No set of type $(32,41)$ with $2993$ points in $\PG(2,81)$ is a union of orbits of the subgroup of order $73$ of a Singer group. Consequently, no set of type $(32,41)$ with respect to lines in $\PG(3,81)$ admits a collineation of order $73$.
\end{proposition}

\begin{proposition}[Baer subplanes]\label{prop:baer}
Let $s=t^2$ be a square, and let $U$ be the subgroup of $A$ of order $t^2+t+1$, whose cosets are Baer subplanes of $\PG(2,s)$. For every $a\in A$ the set $\nu^{-1}(aU)$ is a union of $H$-orbits of type $(t+1,\,s+t+1)$ with respect to the lines of $\PG(2,s^2)$, and it has $(t^2+t+1)(s^2-s+1)$ points.
\end{proposition}

## 3. The norm map {#sec:normmap}

\begin{proof}[Proof of Lemma \ref{lem:nu}]
For $y\in\BBL^*$ we have $y^{s^2}=y$, so $\N(y)=y^{s^3}y=y^{s}y\in\F^*$; hence $\N$ maps $\BBL^*$ into $\F^*$ and induces $\nu$. The norm of a finite field extension is surjective, so $\nu$ is onto, and $|H|=|G|/|A|=(s^4+s^2+1)/(s^2+s+1)=s^2-s+1$.
\end{proof}

\begin{proof}[Proof of Lemma \ref{lem:singer}]
Since $\psi_{Q'}(\Tr(cx))=\psi_Q(cx)$,
$$
\sum_{\substack{x\in\F_Q^*\\ \Tr(x)=0}}\chi(x)=\frac1{Q'}\sum_{c\in\F_{Q'}}\sum_{x\in\F_Q^*}\chi(x)\psi_Q(cx)=\frac1{Q'}\sum_{c\in\F_{Q'}^*}\overline\chi(c)\,g_Q(\chi)=\frac{Q'-1}{Q'}g_Q(\chi),
$$
the term $c=0$ vanishing because $\chi\ne1$. Each point of $D$ has $Q'-1$ representatives, on which $\chi$ is constant.
\end{proof}

Lemma \ref{lem:dh} is classical; see [LN97, Theorem 5.14].

## 4. The norm image of a line {#sec:normline}

\begin{proof}[Proof of Theorem \ref{thm:norm}]
Every line of $\PG(2,s^2)$ is $c\ell_1$ for some $c\in G$, and $\nu(c\ell_1)=\nu(c)\nu(\ell_1)$, so it suffices to show $\nu(\ell_1)=2A-B\cdot B$ in $\Z[A]$, where $B\cdot B=\sum_{y,z\in B}[yz]$. Both sides have augmentation $s^2+1=2(s^2+s+1)-(s+1)^2$. Let $\psi\neq1$ be a character of $A$, viewed as a character of $\K^*$ trivial on $\F^*$. Then $\chi=\psi\circ\N$ is a non-trivial character of $\E^*$, trivial on $\BBL^*$ by the proof of Lemma \ref{lem:nu}, and by Lemmas \ref{lem:singer} and \ref{lem:dh} (with $m=2$)
$$
\psi(\nu(\ell_1))=\sum_{x\in\ell_1}\chi(x)=\frac{g_{\E}(\psi\circ\N)}{s^2}=-\frac{g_{\K}(\psi)^2}{s^2}=-\psi(B)^2=\psi(2A-B\cdot B).
$$
Two elements of $\Z[A]$ with the same character values are equal (Fourier inversion).

Now let $s$ be odd. The line $B$ is the set of points of the $2$-dimensional $\F$-subspace $W=\ker\Tr_{\K/\F}$. The multiplication map $\mu\colon\mathrm{Sym}^2W\to\K$ is injective: otherwise $xW=yW$ for two independent $x,y\in W$, so $W$ would be closed under multiplication by $y/x\notin\F$ and hence a vector space over $\F(y/x)=\K$, which is impossible for $\dim_\F W=2$. As $\dim\mathrm{Sym}^2W=3$, $\mu$ is an isomorphism, and $y\mapsto y^2$ maps $\PG(W)\cong\PG(1,s)$ onto a non-degenerate conic $C$ (the image of the Veronese conic under $\mu$). In $\mathrm{Sym}^2W$ the product $yz$ is a square only if $y$ and $z$ are proportional; hence the line $yB=\{yz:z\in B\}$ meets $C$ only in $y^2$, that is, it is the tangent of $C$ at $y^2$. For $y\ne z$ the point $yz$ lies on the tangents at $y^2$ and $z^2$, so it is external, and as an external point lies on exactly two tangents, the map $\{y,z\}\mapsto yz$ is a bijection from the $s(s+1)/2$ pairs onto $\Ext(C)$. Hence $B\cdot B=C+2\Ext(C)$, and $2A-B\cdot B=C+2\Int(C)$ since $A=C+\Ext(C)+\Int(C)$.

For even $s$ the same computation is the identity read in characteristic two, and it is carried out in Remark \ref{rem:norm}(4): squaring is then an automorphism of $\K$ fixing $\F$ setwise, so $B^{[2]}=B$, $B\cdot B=B+2E$ and $\nu(\ell_1)=B+2Y$ with $Y=A\setminus(B\cup E)$ of size $s(s-1)/2$.
\end{proof}

\begin{remark}\label{rem:norm}
(1) Let $s$ be odd. Under $\nu$ the $s^2+1$ points of a line of $\PG(2,s^2)$ go to the $s+1$ points of a conic, each once, and to its $s(s-1)/2$ internal points, each twice. This gives another proof that the $H$-orbits are arcs: if three points of an $H$-orbit, that is, of a fibre of $\nu$, were on a line $\ell$, then $\nu(\ell)$ would have a point of multiplicity at least $3$.

(2) Let $s$ be odd. In the notation of [Mom17], the Gauss periods of index $s^2+s+1$ of $\F_{s^6}$ take the three values $-M+2s^2$, $-M+s^2$ and $-M$ with $M=s^2-s+1$, on $\Int(C)$, $C$ and $\Ext(C)$ respectively. The period of a class is $s^2\nu(\ell_1)(a)-M$; Momihara's Lemma 3.2 yields the three values from the arc property of the $H$-orbits, and [FMX16, §4.1] reads them off the intersections of a line with a conic. Theorem \ref{thm:norm} names the conic: it is the set $B^{[2]}$ of squares, and the classes are that conic and its internal and external points.

(3) We checked the identity numerically for $s\in\{3,5,7,9,11\}$, with Singer difference sets computed from primitive polynomials (the independent choices of primitive elements introduce a multiplier, which the check allows for). If, as in the proof, the generator of $\K^*$ is $u=w^{s^3+1}$ for a primitive element $w$ of $\E$, no multiplier occurs and the identity holds with $a=1$ for $\ell_1$; an independent check of this form confirmed it for $s\in\{2,3,4,5,7,8,9,11,16\}$, and the description by $C$ and $\Int(C)$ for every odd $s\le11$.

(4) Since $\nu(\ell_1)$ has non-negative coefficients, the identity gives $B\cdot B\le2$, for every $s$. The coefficient of a point $P$ in $B\cdot B$ is the number of $y\in B$ with $P\in yB$, so every point lies on at most two of the $s+1$ lines $yB$, $y\in B$: these lines form a dual oval, and the coefficient of $P$ in $\nu(\ell_1)$ is $2$ minus the number of them through $P$. The $s+1$ points $y^2$, $y\in B$, are distinct, because $(y/z)^2\in\F^*$ forces $y/z\in\F^*$ ($\K$ has no subfield of degree $2$ over $\F$). As the pairs $(y,z)$ with $yz=P$ and $y\ne z$ come in pairs, the coefficient of $P$ in $B\cdot B$ is odd exactly when $P=y^2$ for some $y\in B$; hence $B\cdot B=B^{[2]}+2E$ and
$$
\nu(\ell_1)=B^{[2]}+2Y,
$$
where $B^{[2]}=\{y^2:y\in B\}$, $E=\{yz:y,z\in B,\ y\ne z\}$ has $s(s+1)/2$ points, and $Y=A\setminus(B^{[2]}\cup E)$ has $s(s-1)/2$ points. For odd $s$, $B^{[2]}=C$ and $Y=\Int(C)$, as in Theorem \ref{thm:norm}. For even $s$, squaring is an automorphism of $\K$ preserving $\F$ setwise and $\Tr_{\K/\F}(y^2)=\Tr_{\K/\F}(y)^2$, so $B^{[2]}=B$: the image of $\ell_1$ is the line $B$ counted once together with the $s(s-1)/2$ points of $Y$ counted twice, which proves the even-$s$ clause of Theorem \ref{thm:norm}; the image of a general line is a translate of that (checked numerically for $s=2,4,8,16$).
\end{remark}

## 5. The congruence {#sec:cong}

Let $S\subseteq A$ and $K=\nu^{-1}(S)$. For a line $c\ell_1$ of $\PG(2,s^2)$, $|K\cap c\ell_1|$ is the number of $x\in c\ell_1$ with $\nu(x)\in S$, which is the coefficient of $\nu(c)$ in
$$
F=S\cdot\nu(\ell_1)^{(-1)}\in\Z[A].
$$
As $\nu$ is surjective, the intersection numbers of $K$ with lines are the coefficients of $F$, each value occurring $s^2-s+1$ times as often. We also put $T=S\cdot B^{(-1)}$; its coefficient at $a$ is $|S\cap aB|$. For a character $\psi\neq1$ of $A$, Theorem \ref{thm:norm} gives
\begin{equation}\label{eq:F}
\psi(F)=-\psi(S)\,\overline{\psi(B)}^{\,2},\qquad \psi(T)=\psi(S)\,\overline{\psi(B)},\qquad \psi(B)\overline{\psi(B)}=s.
\end{equation}
The last identity holds because $B$ is a planar difference set. The values lie in $O=\Z[\zeta_N]$, in which $p$ is unramified because $p\nmid N$.

\begin{proof}[Proof of Lemma \ref{lem:nm}]
For a point $P\notin K$ let $x$ be the number of $n$-lines through $P$, and for $P\in K$ let $y$ be that number. Counting the points of $K$ on the lines through $P$ gives $x(n-m)=|K|-(q+1)m$ and $y(n-m)=|K|-1-(q+1)(m-1)$, so $x$ and $y$ do not depend on $P$ and $(x-y)(n-m)=-q$. Both kinds of points exist, because a line meeting $K$ in $n\ge1$ points and a line meeting it in $m\le q$ points exist.

If $n-m=1$, then $y=x+q$ with $0\le x,y\le q+1$, so $(x,y)$ is $(1,q+1)$ or $(0,q)$. If $y=q+1$, every line through a point of $K$ is an $n$-line, so the $m$-lines miss $K$; thus $(m,n)=(0,1)$, no line contains two points of $K$, and $K$ is a single point. If $x=0$, every line through a point outside $K$ is an $m$-line, so the $n$-lines lie in $K$; thus $(m,n)=(q,q+1)$, the complement of $K$ has type $(0,1)$, and it is a single point.
\end{proof}

\begin{proof}[Proof of Theorem \ref{thm:cong}]
Write $n-m=p^j$ and $F=mA+p^jX$ with $X\subseteq A$, so $\psi(F)=p^j\psi(X)$ for $\psi\neq1$. Fix $\psi\neq1$ and a prime $\mathfrak p$ of $O$ above $p$, and put $v=v_{\mathfrak p}(\psi(B))$. Since $\mathfrak p$ is unramified, $v_{\mathfrak p}(s)=e$ and $v_{\mathfrak p}(\overline{\psi(B)})=e-v$ by \eqref{eq:F}. From $p^j\mid\psi(S)\overline{\psi(B)}^2$ we get $v_{\mathfrak p}(\psi(S))\ge j-2(e-v)$, hence
$$
v_{\mathfrak p}(\psi(T))\ \ge\ \max\{0,\,j-2e+2v\}+(e-v).
$$
If $j-2e+2v\ge0$ the right side is $j-e+v\ge j/2$; otherwise it is $e-v>j/2$. So $v_{\mathfrak p}(\psi(T))\ge\lceil j/2\rceil$ for every $\mathfrak p\mid p$, and $\psi(T)\in p^{f}O$ with $f=\lceil j/2\rceil$. By Fourier inversion, for every $a\in A$,
$$
N\,T(a)=\sum_\psi\psi(T)\overline{\psi(a)}\equiv|T|=|S|(s+1)\pmod{p^fO},
$$
and since both sides are rational integers the congruence holds modulo $p^f$. By Lemma \ref{lem:nm}, $n-m=p^j$ divides $q=p^{2e}$, so $j\le2e$ and $f=\lceil j/2\rceil\le e$; hence $s^2\equiv0\pmod{p^f}$, $N=s^2+s+1\equiv s+1\pmod{p^f}$ and $p\nmid N$. Dividing the congruence by $N$, which is invertible modulo $p^f$, gives $T(a)\equiv|S|\pmod{p^f}$.
\end{proof}

## 6. The classification for prime $p$ {#sec:class}

\begin{proof}[Proof of Lemma \ref{lem:modp}]
Let $c\in\{0,\dots,p-1\}$ be the common residue. If $2\le c\le p-1$, every line meets $S$ in exactly $c$ points, so $(p+1)|S|=c(p^2+p+1)$; as $\gcd(p^2+p+1,p+1)=1$, $p^2+p+1$ divides $|S|$ and $S$ is empty or the plane, contradicting $1<c<p+1$. If $c=1$, lines meet $S$ in $1$ or $p+1$ points. They cannot all meet $S$ in one point, since $(p+1)\nmid p^2+p+1=p(p+1)+1$, so some line $m$ lies in $S$. A point $P\in S\setminus m$ would put every line through $P$ inside $S$ (each meets $m$ in a point of $S$), so $S$ would be the plane; hence $S$ is $m$ or the plane. If $c=0$, the complement of $S$ is in the case $c=1$.
\end{proof}

\begin{proof}[Proof of Theorem \ref{thm:class}]
Let $K=\nu^{-1}(S)$ have type $(m,n)$. By Lemma \ref{lem:nm}, $n-m\in\{1,p,p^2\}$, and $n-m\ne1$, because neither a point nor the complement of a point is a union of $H$-orbits. By Theorem \ref{thm:cong} with $e=1$ and $j\in\{1,2\}$, all lines of $\PG(2,p)$ meet $S$ in the same number of points modulo $p$, and by Lemma \ref{lem:modp} $S$ or its complement is a line, as $S\ne\emptyset,A$.

Conversely let $S=aB$. Then $\psi(S)=\psi(a)\psi(B)$, and \eqref{eq:F} gives $\psi(F)=-p\,\psi(a)\overline{\psi(B)}=\psi(-p\,aB^{(-1)})$ for $\psi\neq1$. Comparing augmentations, $F=\lambda A-p\,aB^{(-1)}$ with $\lambda N-p(p+1)=(p+1)(p^2+1)$, that is, $\lambda=p+1$. So the lines of $\PG(2,p^2)$ meet $\nu^{-1}(aB)$ in $p+1$ or $1$ points, and as $|\nu^{-1}(aB)|=(p+1)(p^2-p+1)=p^3+1$ it is a unital. It is a Hermitian curve, by the following argument, which works for every prime power $s$ (here $s=p$) and does not use [CEK00]. Lift $a$ to $\K^*$ and put $b=a^{-1}$; then $x\in\nu^{-1}(aB)$ if and only if $\Tr_{\K/\F}(b\,\N(x))=0$. On $\E$, regarded as a $3$-dimensional $\BBL$-space, put $h(x,y)=\Tr_{\E/\BBL}(b\,x\,y^{s^3})$. This is $\BBL$-linear in $x$ and semilinear in $y$ for the involution $\lambda\mapsto\lambda^{s^3}=\lambda^s$ of $\BBL$, it satisfies $h(y,x)=h(x,y)^{s^3}$ because $b^{s^3}=b$, and it is non-degenerate because the trace form is. For $k\in\K$ we have $k^{s^4}=k^s$, so $\Tr_{\E/\BBL}(k)=\Tr_{\K/\F}(k)$; hence $h(x,x)=\Tr_{\K/\F}(b\,\N(x))$, and $\nu^{-1}(aB)$ is the set of isotropic points of the non-degenerate Hermitian form $h$. The complement of a set of type $(1,p+1)$ has type $(p^2-p,p^2)$.
\end{proof}

\begin{remark}\label{rem:comp}
(1) The converse part of the proof works for every prime power $s$: for every line $m$ of $\PG(2,s)$, $\nu^{-1}(m)$ is a Hermitian curve. These curves form the $2$-dimensional linear system $\{x:\Tr_{\K/\F}(b\,\N(x))=0\}$, $b\in\K^*$, the analogue for $H$ of the model of [CEK01].

(2) As a numerical check, the unions of $H$-orbits with two intersection numbers were enumerated for $p=2$, $3$ and $5$ and are exactly the $p^2+p+1$ unitals and their complements ($14$, $26$ and $62$ sets), in agreement with Theorem \ref{thm:class} at those primes. For $p=5$ the first search fixes the common residue modulo $5$ of the line intersections and runs over the solutions of the resulting linear system, an affine space of dimension $15$ for each of the five residues, which suffices because $n-m\ne1$; an independent search over all $2^{31}$ unions of $H$-orbits gives the same $62$ sets.

(3) For $s=p^e$ with $e\ge2$, Theorem \ref{thm:cong} does not determine $S$. For $s=9$ and the sets relevant to $\PG(3,81)$ it gives $|S\cap m|\in\{2,5,8\}$ for all lines $m$ of $\PG(2,9)$; sets of size $41$ with these intersection numbers satisfy the standard equations (with $20$, $66$ and $5$ lines of the three kinds), so the congruence and counting alone give no contradiction; we do not know whether such sets of $\PG(2,9)$ exist.

(4) Theorem \ref{thm:class} does not extend to all prime powers: for square $s$ the preimages $\nu^{-1}(aU)$ of the Baer subplanes of Proposition \ref{prop:baer} are further sets, and if $s\equiv1\pmod 3$, then $3\mid s^2+s+1$, the subgroup $G_3$ of index $3$ of $G$ contains $H$, and its three orbits are the sets $\nu^{-1}(S)$ for the cosets $S$ of the subgroup of index $3$ of $A$; these are the orbits analysed by Coykendall and Dover [CD01]. For $s=4$ an exhaustive search over the $2^{21}$ subsets $S\subseteq A$ gives $48$ two-intersection sets: the $21$ lines of $\PG(2,4)$ and their complements, and the three cosets of the subgroup of order $7$ of $A$, which are Baer subplanes of $\PG(2,4)$ (the case $t=2$ of Proposition \ref{prop:baer}), and their complements. So each orbit of $G_3$ in $\PG(2,16)$ is a set of $91$ points of type $(3,7)$, and its complement has type $(10,14)$. For $s=16$ a direct computation shows that the orbits of $G_3$ in $\PG(2,256)$ have type $(75,91)$. These examples are consistent with Theorem \ref{thm:cong}: for $s=4$ ($j=2$) the lines of $\PG(2,4)$ meet a Baer subplane in $1$ or $3$ points, and for $s=16$ ($j=4$) the lines of $\PG(2,16)$ meet the corresponding coset, of $91$ points, in $3$ or $7$ points, all congruent to $|S|$ modulo $2$ and $4$ respectively. The same computation for $s=25$ and $s=64$ gives orbits of $G_3$ of types $(192,217)$ in $\PG(2,625)$ and $(1323,1387)$ in $\PG(2,4096)$; the lines of $\PG(2,s)$ meet the coset in $7$ or $12$, respectively $19$ or $27$, points, as Theorem \ref{thm:cong} requires. These sets are the classical semiprimitive two-weight case (Baumert--McEliece [BM72]; one of the two infinite families of Schmidt--White [SW02]), so the two-weight property itself is classical; what the computation gives is the parameters and the cases in which an orbit of $G_3$ has two intersection numbers. For $s=7$ and $s=13$ the orbits of $G_3$ have three intersection numbers, $(13,16,21)$ and $(49,57,64)$, so the index-$3$ examples occur, among the cases checked, exactly when $p\equiv2\pmod3$.
\end{remark}

\begin{proof}[Proof of Proposition \ref{prop:baer}]
The subgroup $U$ is the image in $A=\F_{s^3}^*/\F_s^*$ of $\F_{t^3}^*$ --- the fields of orders $t^3$ and $t^2$ meet in $\F_t$, so $\F_{t^3}$ embeds in the compositum $\F_{t^6}$ over $\F_t$, and its units map onto $(t^3-1)/(t-1)=t^2+t+1$ classes --- so, in the Singer representation, it is the point set of the subplane $\PG(2,t)$ of $\PG(2,t^2)=\PG(2,s)$; its cosets are the images of that subplane under the Singer group and are therefore Baer subplanes. A line of $\PG(2,s)$ meets a Baer subplane in $1$ or $t+1$ points, and the $t^2-t+1$ cosets of $U$ partition the $s^2+s+1$ points; since the line has $s+1=t^2+1$ points, it meets exactly one coset in $t+1$ points and every other coset in $1$ point ($k(t+1)+(t^2-t+1-k)=t^2+1$ forces $k=1$). Let $\psi\ne1$ be a character of $A$ trivial on $U$. Summing $\psi$ over $B$ as the sum over the cosets, counted with these multiplicities, gives $\psi(B)=t\,\psi(x_0)$: the sum over the cosets vanishes because $\psi$ is a nontrivial character of $A/U$, and the $t$ extra points lie in the coset $x_0U$. With $S=aU$ we have $\psi(S)=(t^2+t+1)\psi(a)$, and \eqref{eq:F} gives
$$
\psi(F)=-\psi(S)\,\overline{\psi(B)}^{\,2}=-t^2(t^2+t+1)\psi(a)\psi(x_0)^{-2}=\psi\bigl(-s\,(ax_0^{-2}U)\bigr),
$$
the last equality using $\psi(U)=t^2+t+1$. For $\psi$ not trivial on $U$ both $\psi(S)$ and $\psi(U)$, hence both sides, vanish. So $F$ and $-s\,(ax_0^{-2}U)$ differ by a rational multiple $\lambda A$ of the group-sum element $A=\sum_{x\in A}[x]$; comparing augmentations, $|S|(s^2+1)=\lambda N-s|U|$ with $N=s^2+s+1$, whence $\lambda=(t^2+t+1)(s^2+s+1)/N=t^2+t+1=s+t+1$. The coefficients of $F$, which by Section \ref{sec:cong} are the intersection numbers of $\nu^{-1}(S)$ with the lines of $\PG(2,s^2)$, are therefore $s+t+1$ off the coset $ax_0^{-2}U$ and $t+1$ on it.
\end{proof}

## 7. Sets of type $(m,m+s)$ in $\PG(3,s^2)$ {#sec:3d}

Let $K$ be a set of type $(m,n)$ with respect to lines in $\PG(3,q)$ that is not a trivial example (a point, a plane or the complement of one, for which $n-m\in\{1,q\}$). By [TS72], $q=s^2$ is an odd square, $n-m=s$ and, up to complementation, $m=(s-1)^2/2$, $n=(s^2+1)/2$. Every plane $\pi$ meets $K$ in a planar set of type $(m,n)$: the lines of $\pi$ meet $K$ in $m$ or $n$ points, and if all of them met it in the same number $c$, then $K\cap\pi$ would be empty or all of $\pi$, since $(q+1)|K\cap\pi|=c(q^2+q+1)$ and $\gcd(q+1,q^2+q+1)=1$, forcing $c\in\{0,q+1\}$, which is not in $\{m,n\}$. A planar set of type $(m,n)$ in $\PG(2,s^2)$ has $m(s^2+s+1)$ or $n(s^2-s+1)$ points: writing $k$ for its size, and $x$, $y$ for the numbers of lines meeting it in $m$ and in $n$ points, counting lines gives $x+y=s^4+s^2+1$, counting the flags $(P,\ell)$ with $P$ in the set gives $mx+ny=k(s^2+1)$, and counting the pairs of its points on common lines gives $\binom{m}{2}x+\binom{n}{2}y=\binom{k}{2}$; eliminating $x$ and $y$ leaves $k^2-\bigl(1+(m+n-1)(s^2+1)\bigr)k+mn(s^4+s^2+1)=0$, which for the Tallini Scafati values $m=(s-1)^2/2$, $n=(s^2+1)/2$ has roots $m(s^2+s+1)$ and $n(s^2-s+1)$, since $m+n-1=s^2-s$ and the two roots have product $mn(s^4+s^2+1)$ and sum $1+(m+n-1)(s^2+1)$.

\begin{proof}[Proof of Corollary \ref{cor:3d}]
Let $q=p^2$ with $p$ odd, let $K$ be a set of type $(m,m+p)$ with respect to lines in $\PG(3,q)$, which is not a trivial example, and let $g$ be a collineation of prime order $r=p^2-p+1$ fixing $K$; $r\ge7$ is odd. As $r\nmid2=|\mathrm{Aut}(\F_q)|$, $g\in\mathrm{PGL}(4,q)$. Since $r\mid q^2+q+1$ and $r\nmid q-1=(p-1)(p+1)$, the element $q$ has order $3$ modulo $r$. As $\gcd(r,q-1)=1$, $g$ lifts to a matrix $M$ with $M^r=I$; $M$ is semisimple, its eigenvalues are $r$-th roots of unity, and over $\F_q$ its characteristic polynomial is a product of irreducible cubics and factors $x-1$. Hence $M$ is the sum of an irreducible cubic block and a $1\times1$ block, so $g$ fixes a plane $\pi_0$ and acts on it with order $r$. Since $\gcd(p^2+p+1,p^2-p+1)=1$ and $r^2\nmid q^2+q+1$, the $r$-part of $|\mathrm{PGL}(3,q)|=q^3(q^3-1)(q^2-1)$ is $r$, so $\langle g\rangle$ acts on $\pi_0$ as a group conjugate to the subgroup $H$ of a Singer group. Thus $K\cap\pi_0$ is a union of $H$-orbits of type $(m,m+p)$ with $m=(p-1)^2/2$ or $m=(p^2+1)/2$. By Theorem \ref{thm:class} it has type $(1,p+1)$ or $(p^2-p,p^2)$; but $(p-1)^2/2\ne1,p^2-p$ and $(p^2+1)/2\ne1,p^2-p$ for $p\ge3$.
\end{proof}

The primes $p\le100$ for which $p^2-p+1$ is prime are $2,3,7,13,67$ and $79$. For $p=5$ the order $21$ is composite; elements of order $7$ act on an invariant plane through the subgroup of order $7$ of a Singer group, which is not covered by Theorem \ref{thm:class}; they were excluded by a computer search in [Bal26, Proposition 13]. For $p=11$, $p^2-p+1=111=3\cdot37$, and elements of order $37$ remain open.

## 8. The case $s=9$ {#sec:81}

Here $q=81$, $(m,n)=(32,41)$, and planar sets of this type have $32\cdot91=2912$ or $41\cdot73=2993$ points; only the second size is divisible by $|H|=73$. A union of $H$-orbits with $2993$ points is $\nu^{-1}(S)$ with $S\subseteq A=\Z_{91}$, $|S|=41$, and the condition is that all coefficients of $F=S\cdot\nu(\ell_1)^{(-1)}$ lie in $\{32,41\}$.

For an independent check we also use the dual set. Write $F=mA+(n-m)X$ with $X\subseteq A$; then $\nu^{-1}(X)$ indexes the $H$-orbits of lines of $\PG(2,s^2)$ that meet $K$ in $n$ points.

\begin{proof}[Proof of Lemma \ref{lem:dual}]
Let $\psi\ne1$. By \eqref{eq:F}, $s\psi(X)=-\psi(S)\overline{\psi(B)}^{\,2}$, and by Theorem \ref{thm:norm} (with $\ell_1$ chosen so that $a=1$) $\psi(\nu(\ell_1))=-\psi(B)^2$. Hence
$$
\psi\bigl(X^{(-1)}\nu(\ell_1)^{(-1)}\bigr)=\overline{\psi(X)}\cdot\bigl(-\overline{\psi(B)}^{\,2}\bigr)=\frac{\overline{\psi(S)}\,\psi(B)^2\,\overline{\psi(B)}^{\,2}}{s}=s\,\psi(S^{(-1)}),
$$
using $\psi(B)\overline{\psi(B)}=s$. So $X^{(-1)}\nu(\ell_1)^{(-1)}-sS^{(-1)}$ is a multiple of $A$. The last statement is Theorem \ref{thm:cong} applied to $X^{(-1)}$, since $|X^{(-1)}\cap aB|=|X\cap a^{-1}B^{(-1)}|$.
\end{proof}

\begin{proof}[Proof of Proposition \ref{prop:81}]
We used the cyclic model $A=\Z_{91}$ with the Singer difference set $D$ of $\PG(2,81)$ reduced modulo $91$ (which is $2A-B'\cdot B'$ for the trace-zero Singer difference set $B'$ attached to the same primitive element, by Theorem \ref{thm:norm} with $a=1$).

*Projection.* Write $\Z_{91}=\Z_7\times\Z_{13}$ and let $n_k=|S\cap(k+13\Z_{91})|\in\{0,\dots,7\}$ for $k\in\Z_{13}$. Summing the conditions over the seven $u\equiv t\pmod{13}$ gives $\sum_kn_k=41$ and $\sum_{d\in D}n_{(d+t)\bmod 13}\in\{224,233,\dots,287\}$, all congruent to $8$ modulo~$9$. Solving these congruences modulo $9$ (by elimination with unit pivots, then over $\F_3$) leaves $6$ free coordinates. Running over them and keeping those for which the full bound $224\le\sum_{d\in D}n_{(d+t)\bmod 13}\le287$ holds for every $t$ — the congruences alone leave more vectors — gives exactly $12090$ vectors $n$, in $314$ orbits under $k\mapsto mk+t$ with $m\in\{1,3,9\}$, the maps induced by translations and by the multipliers of $D$.

*Lifting with the congruence.* For each orbit representative we asked CP-SAT for $S$ with the prescribed $n_k$, all coefficients of $F$ in $\{32,41\}$, and, by Theorem \ref{thm:cong} with $j=e=2$, $|S\cap aB'|\in\{2,5,8\}$ for all $a$. CP-SAT reports all $314$ problems infeasible. With one CP-SAT worker, $284$ of them were decided in less than $10$ seconds (median $0.2$ seconds) and the slowest in $652$ seconds; three problems that had reached a first time limit of $120$ seconds were decided when rerun ($184$, $425$ and $467$ seconds). The whole lift took about one CPU hour.

*Check.* We solved all $314$ problems again with a second model, which adds $0/1$ variables for the set $X$ of Lemma \ref{lem:dual}, linked to $S$ by the line conditions, together with $|X|=50$ and, by Lemma \ref{lem:dual}, $|X\cap aB'^{(-1)}|\in\{2,5,8\}$ for all $a$. Again CP-SAT reports all $314$ problems infeasible. With a limit of $900$ seconds, $310$ were decided ($281$ in less than $10$ seconds); three of the other four were decided when rerun with a limit of one hour ($1032$, $2815$ and $2836$ seconds), and the last one, which was still undecided after an hour, in $1205$ seconds after adding the symmetry breaking $x_{i_0}=1$, where $x$ is the indicator of $S$ and $i_0=k_0$ is a point of a fibre $k_0$ with $0<n_{k_0}<7$ (the translations by multiples of $13$ fix every fibre, act transitively on it, and preserve all the conditions) and changing the random seed. Fourteen problems that were solved twice, by two processes, gave the same answer in nearly the same time. CaDiCaL, with either set of constraints, did not decide the first problem within ten minutes, so both models were solved with CP-SAT (one worker); a check with a different solver is described below.

*Controls.* All three programs, run for unitals (type $(1,10)$, $730$ points), find them; this also fixes the orientation of the lines $aB'$ used in the congruence (Theorem \ref{thm:cong} refers to $S\cdot B^{(-1)}$, and a wrong orientation would exclude the unitals). Without the congruence, the first lift had not been decided by CP-SAT after ten minutes, nor by CaDiCaL after four.

*Independent re-computation.* We repeated the computation with separately written programs. The sets $\nu(\ell_1)$ and $B$ were computed from one primitive element of $\F_{3^{12}}$, so that $\nu(\ell_1)=2A-B\cdot B$ holds with $a=1$ and the orientation of the lines in the congruence needs no choice. The projected vectors were enumerated by a meet-in-the-middle search instead of modular elimination, which again gives $12090$ vectors in $314$ orbits. The lifting problems (first model) were solved with the MIP solver HiGHS instead of CP-SAT: HiGHS reports all $314$ infeasible (one thread per problem, limit $600$ seconds; median $2.6$ seconds, slowest $380$ seconds, $1.1$ CPU hours in total), and the same model, set up for unitals, finds one. None of these computations produces a certificate of infeasibility that could be checked independently of the solver, so the last step of Proposition \ref{prop:81} rests on the solvers' reported statuses.

The consequence for $\PG(3,81)$ follows as in the proof of Corollary \ref{cor:3d}: $73$ is prime, $81$ has order $3$ modulo $73$, $73\nmid 4=|\mathrm{Aut}(\F_{81})|$, and $73^2\nmid81^2+81+1$, and the plane section has $2993$ points because $73\nmid2912$.
\end{proof}

## 9. The computations {#sec:computations}

Six computations enter the paper: the identity check of Remark \ref{rem:norm}(3), the exhaustive classification for $p\le5$ and $s=4$, the orbits of the index-$3$ subgroup for $s=16$, the check of the Baer family of Proposition \ref{prop:baer}, the projection for $s=9$, and the lifts for $s=9$. Each is described here with its model, its control and its limits; the programs and their logs are in the supplement (Section \ref{sec:data}), except those of the Baer check, which are in `verification/baer/` of the deposit.

*The identity.* For $s\in\{2,3,4,5,7,8,9,11,16\}$ the sets $\nu(\ell_1)$ and $B$ are computed from a single primitive element $w$ of $\F_{s^6}$ with $u=w^{s^3+1}$, and the identity $\nu(\ell_1)=2A-B\cdot B$ is checked coefficient by coefficient. For odd $s$ the conic $C=\{2b:b\in B\}$ is tested to be an oval, the tangents are enumerated, and the identities $B\cdot B=C+2\Ext(C)$ and $\nu(\ell_1)=C+2\Int(C)$ are checked exactly; for even $s$ the multiplicities $1$ are checked to be exactly $B$ and the multiplicities $2$ to be the points on none of the lines $yB$. Every check returns true.

*The exhaustive classification.* For $s=2,3,4,5$ all $2^{s^2+s+1}$ subsets $S\subseteq A$ are enumerated in Gray-code order by a C program, and the union $\nu^{-1}(S)$ is retained when the coefficients of $F$ take exactly two values. The output is classified by a Python driver as a line, the complement of a line, a coset of the subgroup of index $3$ (when $3\mid s^2+s+1$), the complement of such a coset, or other. The counts are $14$, $26$, $48$ and $62$ sets for $s=2,3,4,5$; for $s=2,3,5$ all are lines or complements of lines, and for $s=4$ the $48$ are the $21$ lines, their $21$ complements, the $3$ cosets of the order-$7$ subgroup and their $3$ complements, with types $(1,5)$, $(12,16)$, $(3,7)$ and $(10,14)$ respectively. The whole run takes about a minute. The modular search of Remark \ref{rem:comp}(2), in `classify_H.py`, fixes the common residue $c$ modulo $5$ of the line intersections and runs over the solutions of the resulting linear system — an affine space of dimension $15$ for each of the five residues — and returns the same $62$ sets.

*The index-3 orbits for $s=16$.* With the same single primitive element, the three cosets $S$ of the subgroup of index $3$ of $A$ are formed and the line intersection numbers of $\nu^{-1}(S)$ are computed: they are $75$ and $91$ in $\PG(2,256)$, the coset itself has $91$ points, and the lines of $\PG(2,16)$ meet it in $3$ or $7$ points, congruent to $91\equiv3$ modulo $4$, as Theorem \ref{thm:cong} requires.

*The Baer family.* For $s\in\{4,9,16,25,49,64,81\}$ the set $\nu^{-1}(U)$ is formed from one primitive element of $\F_{s^6}$ and its intersection numbers with a representative of each of the $s^2+s+1$ orbits of lines of $\PG(2,s^2)$ are computed (each orbit has $s^2-s+1$ lines and the set is $H$-invariant, so this covers every line): they are exactly $t+1$ and $s+t+1$, namely $(3,7)$, $(4,13)$, $(5,21)$, $(6,31)$, $(8,57)$, $(9,73)$ and $(10,91)$. The count at $s=4$ and $s=9$ was repeated by a second, unrelated program that intersects every line with the point set directly. The programs and their logs are in `verification/baer/` of the deposit.

*The projection and the lifts for $s=9$.* These are the computations of the proof of Proposition \ref{prop:81}: the modular elimination and the meet-in-the-middle enumeration of the $12090$ projected vectors in $314$ orbits, the two CP-SAT models, the HiGHS model, and the unital controls. The solvers report infeasibility without a certificate that could be checked independently of them. If those reported statuses are correct and the implementation matches the reduction, the exclusion of Proposition \ref{prop:81} follows; no independently checkable lift certificate is supplied.

## 10. Verification of the computations {#sec:verification}

*Prior art.* The novelty of each claim was checked against nine classes of source (arXiv, zbMATH,
Crossref and Semantic Scholar, Zenodo, Hexagon, GitHub code search, the Mathlib and atlas-lean trees,
competitor repositories, and general web search) before the review began; the result is the two paragraphs of Section \ref{sec:priorart}. The search could not reach MathSciNet or Google Scholar, two sources were read
only through their reviews, and "not found" is not a proof of absence; Section \ref{sec:limits} states
this again.

*Review.* The manuscript was read by three language models of different families, each blind to the
others — two against a checklist written for each part, and one in a single pass over the whole paper —
followed by a fresh read of the revised text by a fourth. The reports and their disposition are in `REVIEW_TRIAGE.md` of the deposit, and
the corrections that came out of them are listed in `CHANGE_LOG.md`. This is an AI-assisted editorial check
and a pre-review, not peer review by people; the dispositions record the reasons for each decision, with
any supporting calculation.

*Machine checking.* A Lean 4 development with Mathlib, in `lean/` of the deposit, formalises the setup of Section \ref{sec:setting}: the units of $\F_s$, $\F_{s^2}$ and $\F_{s^3}$ inside $\F_{s^6}$ as the fixed points of $x\mapsto x^{s^k}$, counted as $s^k-1$, the relative norm $x\mapsto x^{s^3+1}$, its constancy on the $\F_{s^2}$-cosets modulo $\F_s$, the induced homomorphism $G\to A$, its kernel $H$ and the fact that the fibres of $\nu$ are the $H$-cosets. The tree builds with no `sorry`, the two hundred and sixty-four declarations its gate names, of the two hundred and sixty-seven in the tree, rest only on the three standard axioms, and fifty-three planted defects are rejected by its gate. It proves Lemma \ref{lem:nu} up to the codomain: the induced homomorphism, its kernel, the fibres and the order $|H|=s^2-s+1$ are all there, with $\bar\nu$ landing in $E^*/F_s^*$ rather than in $A=K^*/F_s^*$, and surjectivity onto $A$ not stated as a declaration — and Lemma \ref{lem:singer} in the representative form in which the proof of Theorem \ref{thm:norm} uses it, and for every prime power $q$ with $|E|=q^3$, not only for the case $q=s^2$: for a nontrivial multiplicative character $\chi$ of $E^*$ that is trivial on $\F_q^*$ and an additive character of $E$ that factors through the relative trace $E\to\F_q$, the sum of $\chi$ over the trace-zero set is $(q-1)/q$ times its Gauss sum. It builds the quadratic-extension model $\F_q\subset\F_{q^2}$ --- the subfield of fixed points of $x\mapsto x^q$ inside $\F_{q^2}$, the relative trace $x+x^q$ and norm $x^{q+1}$ --- and proves the two counts of the elementary proof of Lemma \ref{lem:dh} in the case $m=2$ for odd $q$: $\#\{y\in\F_q:y(u-y)=v\}=1+\chi_2(u^2-4v)$ and $\#\{x\in\F_{q^2}:\Tr x=u,\ \N x=t\}=1-\chi_2(u^2-4t)$ for $u,t\in\F_q$. It then proves that case of the lemma for odd $q$: for every nontrivial multiplicative character $\chi$ of $\F_q^*$ and every additive character $\psi$ of $\F_q$, $g_{\F_{q^2}}(\chi\circ\N,\psi\circ\Tr)=-(g_{\F_q}(\chi,\psi))^2$ --- the sum over $\F_{q^2}$ decomposed over the trace fibres, the square of $g_{\F_q}$ expanded and reduced to the same inner sum, and the two matched, the sign carried exactly by $1-\chi_2$ against $1+\chi_2$. It also proves the trace-zero count that the proof of Theorem \ref{thm:norm} turns on: for a field with $q^3$ elements, $q=p^n$, the relative trace $x+x^q+x^{q^2}$ maps onto $\F_q$ and has exactly $q^2$ zeros, so the trace-zero units number $q^2-1$, and the units of $\F_q^*$ act freely on them by multiplication, leaving $q+1$ classes --- at $q=s^2$ the line $\ell_1$ of $s^2+1$ points, so that the trace-zero set is $s^2-1$ copies of it. In `Coefficients.lean` it builds the coefficient side of the identity: on $A=K^*/F_s^*$ the product $B\cdot B$ and the element $2A-B\cdot B$ as coefficient functions, with augmentations $|B|^2$ and $2|A|-|B|^2$, character sums $\psi(B)^2$ and $-\psi(B)^2$, the line $B$ itself with its $s+1$ points read off the orbit count of `Trace.lean`, the augmentation $2(s^2+s+1)-(s+1)^2=s^2+1$ of $2A-B\cdot B$ (the same augmentation as $\nu(\ell_1)$, whose coefficients sum to $s^2+1$), and the statement that these two invariants pin the element down: any integer-valued function on $A$ with augmentation $2|A|-|B|^2$ and character values $-\psi(B)^2$ at every nontrivial character is $2A-B\cdot B$. It is also proved for even $q$, in `HasseDavenportEven.lean`, where the quadratic character has to be replaced: in characteristic two every element of $\F_q$ is a square in $\F_{q^2}$, so $\chi_2\equiv1$ and the two counts are false as stated. The role of $\chi_2$ passes to the additive character of the absolute trace $\Tr_{q/2}(z)=z+z^2+\cdots+z^{2^{n-1}}$, and the counts become $\#\{y\in\F_q:y(u-y)=v\}=1+\epsilon(v/u^2)$ and $\#\{x\in\F_{q^2}:\Tr x=u,\ \N x=t\}=1-\epsilon(t/u^2)$ for $u\ne0$, with $\epsilon(c)=(-1)^{\Tr_{q/2}(c)}$, both being $1$ at $u=0$. The sign rests on $\Tr_{q/2}(\N x/(\Tr x)^2)=1$ for $\Tr x\ne0$: with $w=x/\Tr x$ one has $\N x/(\Tr x)^2=w+w^2$, and the absolute trace telescopes over the Frobenius, $\Tr_{q/2}(w+w^2)=w+w^{2^n}=w+w^q=1$. What replaces the count of square roots is the index-two structure of the image of $c\mapsto c^2+c$: a value has exactly the two preimages $c$ and $c+1$, and writing $I=\{c^2+c:c\in\F_q\}$ for the image of the additive map $c\mapsto c^2+c$, of index $2$ in $(\F_q,+)$, the sum $T(e)=2\sum_{z\in I+e}\chi(z)$ (with $\chi(0)=0$) has $T(0)+T(u)=0$ for $u\notin I$, because the two coset sums add up to the full character sum, which vanishes. With that the two inner sums of the decomposition are opposite, $\sum_{\Tr x=u}\chi(\N x)=-\chi(u^2)T(0)$ and $\sum_y\chi(y)\chi(u-y)=\chi(u^2)T(0)$ for $u\ne0$, where $T(e)=\sum_c\chi(c^2+c+e)$, and both vanish at $u=0$ because squaring is a bijection of $\F_q$; `hasse_davenport_two_even` concludes $g_{\F_{q^2}}(\chi\circ\N,\psi\circ\Tr)=-(g_{\F_q}(\chi,\psi))^2$ for every $q=2^n$. No Artin--Schreier theory is needed. The passage from the lemmas to Theorem \ref{thm:norm} is complete: the Fourier inversion is a theorem of the tree --- for a finite abelian group, two integer-valued functions with the same character sums at every nontrivial character and the same augmentation are equal --- and so is the identification of $\psi(\nu(\ell_1))$ with the character sum over $\ell_1$ (the character of a multiset image is the sum over the set, and the coefficients of $\nu(\ell_1)$ are the fibre counts of $\nu$), and so is the coefficient side. In `GaussIdentity.lean` it proves the Gauss sums of the chain: for a field with $q^3$ elements and a nontrivial character of its units trivial on $\F_q^*$, the sum over the trace-zero line is $g/q$ --- Lemma \ref{lem:singer} with the division by $q-1$ (`sum_orbits_eq_gauss_div`) --- applied at $E=\F_{s^6}$ (`sum_line_E`, the value $g_E/s^2$) and at $K=\F_{s^3}$ (`sum_line_K`, the value $g_K/s$), with the count $|K|=s^3$ that the second application needs (`card_Ksub_cubic`); and it assembles them (`line_sum_identity`): when the character of $E^*$ is the character of $K^*$ composed with the norm, the additive characters are matched through the trace, and Lemma \ref{lem:dh} gives $g_E=-g_K^2$, the two line sums satisfy $\sum_{\ell_1}\chi=-(\sum_B\psi)^2$. With `Transport.lean` the identification of the characters is formalised too: `chiTransport` is $\chi_E=\chi_K\circ\N$, with `normE_surjective` the surjectivity of the norm that makes it nontrivial whenever $\chi_K$ is (`chiTransport_ne_one`), and `chiTransport_trivial` its triviality on $\F_{s^2}^*$; `psiTransport` is $\psi_E=\psi\circ\Tr_{E/K}$, and `psiTransport_factors` shows that a character of $\F_s$ composed with the trace $K\to\F_s$ is also a character of $\F_s$ composed with the trace $E\to\F_{s^2}$, through the trace chain $\Tr_{K/\F}(\Tr_{E/K}x)=\Tr_{B/\F}(\Tr_{E/B}x)$, so that both Singer applications have the additive characters they need; `gauss_transport` is Lemma \ref{lem:dh} at the quadratic extension $E/K$, $g_E=-g_K^2$, and `line_sum_identity_transport` puts the four together, so that the line-sum identity holds with no character hypotheses left. `TransportLine.lean` carries the norm image across as well: `chiField` reads a character of $K^*/F_s^*$ on $K$ (its value on a unit is the character of its class), `normClass` is the class of the norm of a unit, `transCoeff` is the coefficient function of $\nu(\ell_1)$ on $K^*/F_s^*$ --- the number of points of $\ell_1$ of each norm class --- and its character sums are $-\psi(B)^2$ at every nontrivial character (`transCoeff_char_twoAminusBB`, from the line-sum identity of `Transport.lean` on one side and `lineB_sum` on the other) while its augmentation is $s^2+1$ (`transCoeff_aug`); Fourier inversion at $K^*/F_s^*$ then gives `transCoeff_eq_twoAminusBB`: $\nu(\ell_1)=2A-B\cdot B$, which is Theorem \ref{thm:norm} for the line $\ell_1$ with $a=1$. `TransportGeneral.lean` then gives the general line. `mulShift g f` is the coefficient function of $g\cdot X$ when $f$ is that of $X$ --- the coefficient of $[g]X$ at $a$ is $f(g^{-1}a)$ --- with `sum_mulShift` its augmentation and `mulShift_char` its character sums $\psi(gX)=\psi(g)\psi(X)$; `normClass_mul` is the multiplicativity of the class of the norm, $\nu(cx)=\nu(c)\nu(x)$ on units; `transCoeffMul` is the fibre-count function of $\nu(c\ell_1)$ itself, and `transCoeffMul_eq` identifies it with `mulShift (nu c) transCoeff`, the two counts being the points of $\ell_1$ classified by $\nu(c)\nu(y)$; with `transCoeff_eq_twoAminusBB` this gives `transCoeffMul_eq_mulShift_twoAminusBB`: $\nu(c\ell_1)=\nu(c)(2A-B\cdot B)$, and `exists_transCoeffMul` is its existential form. The lines of $\PG(2,s^2)$ are by definition the sets $c\ell_1$, so this reaches Theorem \ref{thm:norm} for every line, when $s$ is odd, for $B$ the trace-zero line; the passage to an arbitrary line $B$ is the group-ring shift $2A-(bB_0)^2=b^2(2A-B_0^2)$, which is not a declaration, and the conic description of the theorem's second sentence is not formalised at all. `Congruence.lean` then formalises the group-ring layer of the proof of Theorem \ref{thm:cong} and its final arithmetic step. `conv` is the product in $\Z[A]$ as a convolution of coefficient functions, with `sum_conv` its augmentation and `conv_char` its character law $\psi(fg)=\psi(f)\psi(g)$ --- the multiplication by $\psi(S)$ in the paper's $\psi(F)=-\psi(S)\overline{\psi(B)}^2$; `lineCount` is the paper's $F=S\cdot\nu(\ell_1)^{(-1)}$ and `lineCount_eq_count` identifies its coefficient at $\nu(c)$ with the number of points of $c\ell_1$ lying over $S$, that is with $|K\cap c\ell_1|$, while `char_lineCount` is the identity at every nontrivial character; `exists_zeroOne_of_two_values` writes such an $F$ as $mA+p^jX$ with $X$ a $0/1$ function; and `congruence_final` is the last step of the proof: from $N\,T(a)\equiv|T| \pmod{p^f}$, $N=s^2+s+1$, $|T|=|S|(s+1)$ and $f\le m$, every line count is congruent to $|S|$ modulo $p^f$, because $N\equiv s+1$ and $s+1$ is a unit, the integer bound $\max\{0,j-2e+2v\}+(e-v)\ge j/2$ being `valuation_arithmetic`. `Padic.lean` formalises the $\mathfrak p$-adic step itself at a prime $\mathfrak p$ above $p$: with $v$ the valuation (with values in $\Z$, as it is at an unramified prime), $p^j\mid\psi(S)\overline{\psi(B)}^2$ gives $v(\psi(S))\ge j-2v(\overline{\psi(B)})$ and $\psi(B)\overline{\psi(B)}=s$ gives $v(\psi(B))+v(\overline{\psi(B)})=e$, whence $v(\psi(T))\ge\lceil j/2\rceil$ (`padic_step`, with `padic_step_core`, `padic_step_div` its divisibility form and `ceil_half_le` the bound $\lceil j/2\rceil\le m$); `not_p_dvd_card` and `card_coprime_p` record that $p\nmid N$, since $N\equiv 1\pmod p$. `ValuationZN.lean` builds the valuation itself: at any height-one prime of a Dedekind domain the exponent of the prime in the principal ideal $(x)$ is a multiplicative, non-negative, integer-valued function (`heightOneVal`, `heightOneVal_mul`, `heightOneVal_nonneg`), and `padic_step_dedekind` runs the step on it; and `separable_cyclotomic_zmod` proves that $\Phi_N$ is separable modulo $p$ when $p\nmid N$, which is the algebraic content of $p$ being unramified. `DedekindStep.lean` then carries that separability to the value of the valuation: Dedekind's factorisation theorem in the form Mathlib proves it --- the primes over $p$ correspond to the monic factors of the minimal polynomial of a generator modulo $p$, with ramification index the multiplicity of the factor (`ramificationIdx_eq_one_of_separable_minpoly`) --- so a squarefree reduction gives index $1$ at every prime over $p$ (`multiplicity_eq_one_of_mem_normalizedFactors_squarefree` for the multiplicity, `count_coe_eq_count_normalizedFactors` and `heightOneVal_eq_ramificationIdx` for the identification of the valuation with the ramification index), and $\mathcal O$ has $v_{\mathfrak p}(p)=1$ at every prime over $p$ (`heightOneVal_algebraMap_eq_one_of_separable_minpoly`, and `heightOneVal_eq_one_of_adjoin_eq_top` when the generator hypothesis is the only input). What is **not** formalised is therefore no longer the factorisation step but the cyclotomic identification that specialises it: the tree states the step for the ring of integers of a number field generated by an element $\theta$, and the classical theorem that $\Z[\zeta_N]$ is the full ring of integers of $\Q(\zeta_N)$ for general $N$ --- Mathlib has it for prime-power levels only --- is the one input that connects that statement to the paper's $O=\Z[\zeta_N]$. Lemma \ref{lem:nm}'s divisibility is formalised in the form its proof uses --- for any finite projective plane of order $q$, hence in particular for $\PG(2,q)$ --- --- $q+1$ points on a line, $q+1$ lines through a point, a unique line through two points, a unique point on two lines --- a set meeting every line in $m$ or in $n>m$ points, both occurring, has $n-m\mid q$ (`DedekindStep.lean`'s companion `Lemma14.lean`: the two counting identities $x(n-m)=|K|-(q+1)m$ for $P\notin K$ and $y(n-m)=|K|-1-(q+1)(m-1)$ for $P\in K$, their difference $(y-x)(n-m)=q$, and `lemma14_divisibility`). The proof uses no Desarguesian input, so this is Lemma \ref{lem:nm} for every plane of order $q$; what it does not formalise is the second sentence of the lemma, that $n-m=1$ forces $K$ or its complement to be a single point. Theorem \ref{thm:cong} is therefore **not** machine-checked. Apart from Lemma \ref{lem:nu}, Lemma \ref{lem:singer}, Lemma \ref{lem:dh} in the case $m=2$ for every $q$, the divisibility of Lemma \ref{lem:nm}, the trace-zero count just described, and Theorem \ref{thm:norm} when $s$ is odd, no statement of this paper is machine-checked; the coverage table `lean/COVERAGE.md` records that statement by statement.

*Computational checks.* The numerical claims were re-run from the supplementary archive on a machine other
than the one that produced them: the identity check, the exhaustive classifications, the $s=16$
computation and the $s=9$ projection were re-executed from the archive's own programs, and the lift
problems were re-solved with HiGHS in four parallel batches. The re-run agrees with the archive on every
number it covers — $12090$ vectors in $314$ orbits, the counts $14$, $26$, $48$ and $62$, the types
$(3,7)$, $(10,14)$ and $(75,91)$ — and on the reported infeasibility of all $314$ lift problems, each of which completed within its time limit. The Baer family of Proposition \ref{prop:baer} was checked in the same way for $s\in\{4,9,16,25,49,64,81\}$, with a second, unrelated program repeating the count at $s=4$ and $s=9$. These are finite computations: they check numbers, not theorems.

*What was not re-run, and what it means.* The CP-SAT lifts were not repeated; only the independently
written HiGHS model was run again. Neither solver produces an infeasibility certificate that could be
checked independently of it, so the lifts — and with them the last step of Proposition \ref{prop:81} —
rest on the solvers' reported statuses, while the identity checks, the enumerations and the projection do
not. The literature search was not repeated by a second reader. The Lean tree described above covers the
statements listed there and no others. Section \ref{sec:layers} records which of the fifteen verification
layers were run on the part of the tree that exists, and which were not.

## 11. The fifteen layers {#sec:layers}

The series checks a paper in fifteen layers. Nine are properties of a Lean tree: that it builds, that it
has no hole, that every declaration rests on the standard axioms, that its hypotheses are used, that its
conclusions are used as stated, that no forbidden construct appears, that planted defects are rejected,
that mutants are killed, and that no contradiction follows. The other six concern the relation between the
paper and the tree, or between the paper and the literature: definition bridges (layer 10), name and line
anchors (11), the prose read against the code (12), a blind re-statement of the mathematics by a writer
who has seen neither the code nor the paper (13), a declaration-by-declaration audit of what each Lean
statement says against the sentence it is attached to (14), and a claim-by-claim comparison with the cited
sources (15).

The tree here is partial, and layers 10--15 are the ones that ask about the relation between the paper and
the tree rather than about the tree itself. Layers 4--9 are properties of the declarations that exist, and
a partial tree carries them for the declarations it has; they were run at the pin, on jack, and are
reported here as such rather than waived. What a partial tree cannot do is carry them for the statements it
does not contain, and the counts below say which of those checks reach how many declarations. The records
are in the deposit (`LEAN_BATTERY.md`, `verification/battery/`); the summary is this list.

- **Layer 1, build.** `lake build SingerNorm` at `ed6783d` (Lean 4 v4.25.0, Mathlib `1ccd71f89cbb`):
  3,291 jobs, exit 0 (`lean/BUILD.log`).
- **Layer 2, no hole.** No `sorry`, `admit` or `native_decide` anywhere in `SingerNorm/`; the gate's
  forbidden-token scan fails on any of them (`lean/gate.sh`).
- **Layer 3, axioms.** The 264 declarations the gate names --- of the 267 in the tree --- each get one
  `#print axioms` report, and all rest on a subset of `propext`, `Classical.choice`, `Quot.sound`
  (`lean/AXIOMS.log`).
- **Layer 4, hypotheses used.** Hypothesis ablation over the 146 of the 267 declarations that carry hypotheses: 274
  jobs, 272 needed, 0 skipped, 0 timeouts, every control compiled. Two hypotheses are unused --- `1 ≤ m` in
  `congruence_final` and the cardinality hypothesis of `lineB_sum` --- and both are recorded as unused
  rather than removed, since removing one strengthens a Lean statement and no sentence of this paper
  claims the stronger form. The unused-variable linter reports the same hypothesis twice and nothing else
  (`LEAN_BATTERY.md`).
- **Layer 5, conclusion used.** Conclusion mutation over the 211 theorems of the tree: 446 mutants, 443
  killed, 0 survived, and 3 killed only by timeout (named in the record, all of them transport lemmas at one
  mutation site). Twenty-six declarations generated no mutant, most of them membership and separation
  lemmas the generator cannot mutate into a well-typed statement; the formalised Lemma
  \ref{lem:nm}, `lemma14_divisibility`, had none until three mutants were written by hand against its
  statement --- changing its conclusion to $(n-m)\mid(q+1)$ and to $(n-m)\mid q^2$, and its hypothesis to
  $n<m$ --- and all three are rejected by Lean, so the declaration now carries killed-mutant evidence
  (`verification/galois/mutants/`). The other half of the layer --- witnesses that the hypotheses are
  inhabited --- was run: the harness states the existential over the binders in scope and a local model
  proposes witnesses that only Lean can accept, so every certificate is a compiled term. 129 of the 211
  theorems certify, among them 40 of the 139 that carry a hypothesis. The first pass left 110 unresolved,
  85 of them by one obstruction: a statement that prescribes the order or the characteristic of the
  ambient field needs a finite field to name, and at the pin `GaloisField` carries no `Fintype` instance.
  That instance is a library convenience, not a theorem --- `Fintype.ofFinite` supplies it --- and with it
  a model of every prime-power order can be named: 28 of the 85 are now certified by a compiled witness
  (`verification/galois/GALOIS_WITNESS.lean`), and the 57 that remain need more than a field --- a
  non-trivial multiplicative character, a character factoring through the trace, an element of prescribed
  trace or norm, or a quotient of units --- not an instance. Of the other 25, thirteen need an inhabited
  witness for the abstract plane of Lemma \ref{lem:nm} and nine a number field; three are witness-search
  misses. The half establishes non-vacuity where it reaches, and where it does not, the limit is the
  library rather than the paper.
- **Layer 6, forbidden constructs.** The gate's token scan finds no `sorry`, `admit` or `native_decide`;
  the linter's two warnings are the unused hypothesis of layer 4 and not a forbidden construct.
- **Layer 7, tamper.** Fifty-three planted defects, each a plausible misstatement of a step of this
  argument, all rejected, the tree restored byte-identically afterwards (`lean/tests/tamper.sh`).
- **Layer 8, mutation.** The same 446 mutants as layer 5, at the conclusion of each theorem: no survivor,
  three timeouts, and the twenty-six declarations without a mutant listed for manual reading.
- **Layer 9, contradiction.** The contradiction probe over the 211 theorems finds no contradictory
  hypothesis set: 152 probes with hypotheses, all satisfiable together, 59 statements with no hypotheses to combine, none invalid, none timed out (the $139/72$ split of Layer 5 is a different partition of the same $211$, taken by its own harness step, and the $146$ of Layer 4 counts declarations rather than theorems).
- **Layer 10, definition bridges.** Fourteen rows, one per notion the paper defines; three narrowings found
  (`nuBar`'s codomain, the line $\ell_1$ never being defined as a set of classes, the group ring being replaced
  by coefficient functions) and none that changes a sentence. `LAYER10_BRIDGES.md`; the automatic inventory
  flags 44 of 52 notions as unbridged, which measures the heuristic and not the tree.
- **Layer 11, name and line anchors.** Twelve modules and 54 declaration names, each resolved at the pin,
  no failures; the paper carries no `File.lean:NN` anchors, so the line half does not apply, and that is
  recorded rather than claimed as a pass. The numbers the record prints were re-derived; one stale table
  (`PIN.md`'s build hashes) was found and fixed. `paper/NAMECHECK.log`, `LAYER11_ANCHORS.md`.
- **Layer 12, prose against code.** The counts of this section were corrected against the tree: 264 gated
  declarations of 267, and the tree's Theorem \ref{thm:norm} only for odd `s`.
- **Layer 13, blind re-statement.** Eleven restatements by a writer that had the prose alone, compared with
  the statements at the pin: one same, four narrower, six with no Lean counterpart. The comparison is
  statement-level and **not** kernel-checked --- the writer had no Lean --- and that is the one layer this
  paper carries at reduced strength. `LAYER13_COMPARISON.md`.
- **Layer 14, restatement audit.** Every one of the 267 declarations, against the sentence it is attached
  to: 122 same, 10 narrower, 135 support, none stronger, different or orphan; the ten narrowings are listed
  with their disposition. `LAYER14_RESTATEMENT_AUDIT.md`.
- **Layer 15, claims against sources.** Nineteen claims against the twenty-one references and the search
  record, with the evidence level of each row; two wording corrections came out of it, and the two blind
  spots the earlier search left were closed by a second pass over zbMATH, arXiv and the open-access
  full texts of the 2017--2026 literature (`LAYER15_CLAIMS.md`, `NOVELTY_FULLTEXT.md`).

What layers 4--9 do not do is make the hand proofs machine-checked: they say that the proofs in the tree
use their hypotheses and their stated conclusions, that no mutant of a conclusion survives, that no
contradiction follows and that no forbidden construct appears --- for the declarations the tree contains.
They say nothing about the proofs of Sections 3 to 8, which remain hand proofs, and layers 10--15 add only
that the Lean statements say what the paper says where they exist, that the names the paper cites are real,
and that the claims are sourced. The one layer carried at reduced strength is 13, and its comparison is
textual. Proposition \ref{prop:baer}, added in this version, is outside the tree: it is proved by
hand in Section \ref{sec:class} and checked numerically in Section \ref{sec:computations}. The limits
section says the same in the paper's own voice.

## 12. Prior art and what is new {#sec:priorart}

The two-intersection sets of $\PG(2,q)$ and the parameters of the non-trivial sets of $\PG(3,q)$ are
Tallini Scafati's [TS72]; the complete arcs that are the $H$-orbits are Kestenband's and
Fisher--Hirschfeld--Thas's [Kes81; FHT86]; the characterisation of the $H$-fixed classical unital is
Cossidente--Ebert--Korchmáros's [CEK00], with Giuzzi's shorter proof [Giu02] and the coding-theoretic
characterisation of Blokhuis--Brouwer--Wilbrink [BBW91]; the quotient model by Hermitian curves is the
$H$-analogue of the model of Cossidente--Ebert--Korchmáros [CEK01]; the sets coming from orbits of Singer
subgroups with few intersection numbers were studied by Coykendall and Dover [CD01], who also introduced
the quotient plane of arc orbits and classical unitals that is the model of this paper, and, for the
index-$3$ case, by Brouwer; the three-valued Gauss periods and the group-ring identity behind
Theorem \ref{thm:norm} are those of Feng--Momihara--Xiang [FMX16, §4.1] and Momihara [Mom17]; two-weight
irreducible cyclic codes and the conjectural classification are Schmidt--White's [Sch02; SW02]; sets of
type $(a,b)$ from subgroups of $\Gamma L(1,p^R)$ are Hamilton--Penttila's [HP01]; the survey of
Momihara--Wang--Xiang [MWX19] collects the constructions and non-existence results for unions of cyclotomic
classes; and the $q=9$ case is the subject of Marshall's unrefereed computer-assisted proof [Mar26] and of
[Bal26], which also excludes order $7$ at $q=9$ and at $q=25$, and order $43$ at $q=49$, by search.

To our knowledge the norm interpretation of the identity $\nu(\ell)=a(2\PG(2,s)-B\cdot B)$ — the
multiplicity vector as the norm image of the line — and the description of the conic as the set $B^{[2]}$ of
squares counted once with its external points counted twice are new; so are the congruence of
Theorem \ref{thm:cong}, the classification of all $H$-invariant two-intersection sets for $p$ prime, the
collineation exclusion of Corollary \ref{cor:3d} and the $s=9$ exclusion of Proposition \ref{prop:81}. The
novelty claimed is thus that of the norm interpretation, Theorem \ref{thm:cong}, Theorem \ref{thm:class} and these applications; the reading in characteristic two is the second clause of Theorem \ref{thm:norm}, where
$B^{[2]}=B$ and the conic degenerates to a line, and it is not claimed as a separate construction. The
identity itself, in the equivalent Gauss-sum form $g_{E,N}=-(sB-\Z_N)^2$, and the reading of the three
multiplicities through a conic are [FMX16, §4.1]'s; the characterisation of the $H$-fixed classical unital
is [CEK00]'s, and Theorem \ref{thm:class} gives a second, independent proof of it for the planes
$\PG(2,p^2)$; the index-$3$ examples and their parameters are [CD01]'s and Brouwer's, and as two-weight
codes they are the classical semiprimitive case of Baumert--McEliece [BM72] and of Schmidt--White [SW02];
the Baer-subplane family of Proposition \ref{prop:baer} is the subfield family, whose $s=9$ case is
[DGM+08, Table 1], and we claim its derivation in this framework, not priority; the order-$7$ and order-$43$
exclusions of [Bal26] are recovered in the proof of Corollary \ref{cor:3d} for $p=3$ and $p=7$, which are
new proofs and not new exclusions; and the introduction's statement that the existence question for
non-trivial sets of type $(m,m+s)$ in $\PG(3,s^2)$ is open is subject to [Mar26]'s unrefereed claim for
$q=9$. We claim no priority over any of these.

## 13. Limits and open cases {#sec:limits}

Theorem \ref{thm:class} reduces the $H$-invariant two-intersection sets of $\PG(2,p^2)$ to the classical unitals by an argument modulo $p$ in the quotient plane. Two questions remain natural. First, the conclusion of Theorem \ref{thm:class} fails for every square $s=t^2$ because of the Baer subplanes of Proposition \ref{prop:baer}, and for $s=16$, $25$ and $64$ also because of the orbits of the subgroup of index $3$ (Remark \ref{rem:comp}(4)); for $s=4$ the two families coincide, since the subgroup of index $3$ has order $7$, and the Hermitian curves, their complements and the unions of one or two of these orbits are the only examples. For $s=9$ the Baer family is the family of index $7$: let $S=7\Z_{91}$ in $A=\Z_{91}$. Then $\nu^{-1}(S)$ is an orbit of the subgroup of index $7$ of $G$, contains $73\cdot13=949$ points, and has type $(4,13)$ --- the case $t=3$ of Proposition \ref{prop:baer} ---: projecting $A=\Z_{91}$ to $\Z_7$, the trace-zero Singer difference set $B$ of $\PG(2,9)$ has projections $(b_0,b_1,\dots,b_1)$ to the seven residues with $b_0+6b_1=10$, and $B\cdot B^{(-1)}=9[0]+A$ gives $b_0^2+6b_1^2=22$, so $(b_0,b_1)=(4,1)$; the projections of $\nu(\ell_1)=2A-B\cdot B$ are then $(4,13,\dots,13)$, which are exactly the intersection numbers of $\nu^{-1}(S)$. This set is neither a Hermitian curve nor its complement, and $3\nmid91$, so it is not an index-$3$ example; its parameters, the orbit of index $7$ at $q=81$ given as a $[949,3,936]_{81}$ code attaining the Griesmer bound, are in [DGM+08, Table 1]. An orbit of $G_3$ need not itself have two intersection numbers — the congruence $3\mid s^2+s+1$ only produces the subgroup — so the general question is to classify all $H$-invariant two-intersection sets, including the Baer subplanes and those arising from subgroups of other indices and unions of their orbits. For $s=9$ the congruence of Theorem \ref{thm:cong} does not suffice on its own (Remark \ref{rem:comp}(3)). Second, the prime divisors $r$ of $s^2-s+1$ with $r<s^2-s+1$ (such as $r=7$ for $s=5$ and $r=37$ for $s=11$) give quotients by smaller subgroups, for which the character values of the Singer difference set are no longer lifted from $\F_{s^3}$, and the argument only applies to the part of the Fourier transform supported on characters trivial on $H$.

The computational part carries three limits of its own. The lifts of Proposition \ref{prop:81} are infeasible as finite integer programs, and neither solver produces a certificate that could be checked without trusting it; a reader who does not accept the solver output does not get the $s=9$ exclusion from this paper. The exhaustive classification covers $p\le5$ and $s=4$ only, because the enumeration is over all subsets of a set of size $s^2+s+1$. And the paper's negative claim about the literature is a statement about a search, not a theorem: a private, unindexed or unrefereed statement of any of the results claimed here would be invisible to it.

## 14. Data, code and reproducibility {#sec:data}

The supplementary archive is the author's original tree, unmodified. It holds `code/` (Singer difference sets, the identity check, the exhaustive classification for $p\le5$, and the search for $s=9$), `data/` (the Singer difference sets and the projected vectors), `logs/` (every run's output), and `check/` — an independent re-computation written separately, which shares no code or data with `code/` and covers the identity for $s\in\{2,3,4,5,7,8,9,11,16\}$, the classification for $s\in\{2,3,4,5\}$, the index-$3$ orbits for $s=16$, the even-$s$ description, the meet-in-the-middle projection and the HiGHS lifts. Each program is run from `data/` and each log is named after its program. The deposit also holds `lean/`, the Lean tree of Section \ref{sec:verification}, with its gate, its receipt, its coverage table and its build and axiom logs, and `verification/baer/`, the programs and log of the check of Proposition \ref{prop:baer}. `SHA256SUMS` lists all $63$ files of the archive and verifies from the archive's own unpack; `CHANGES.md` records every edit between the first and the present version, and `backup/` holds the first version untouched.

## 15. Acknowledgements and use of AI

A large-language-model AI assistant was used to write the Lean proofs and the Python checking scripts, to run the prior-art searches, the numerical checks and the verification battery, and to draft this paper. The research idea, the choice of problem and the direction of the work were the author's, and the assistant worked under the author's direction throughout. The author reviewed the paper, checked each numbered statement against its informal counterpart by hand, and takes responsibility for all content. Every formalised statement is checked by the Lean kernel; where a numbered result has no Lean formalisation, the paper says so in its verification section. Of the numbered results, Lemmas \ref{lem:nu}, \ref{lem:singer}, \ref{lem:dh} and \ref{lem:nm} and Theorem \ref{thm:norm} are the ones the tree covers --- Lemma \ref{lem:dh} in the case $m=2$, Theorem \ref{thm:norm} for odd $s$, and the divisibility of Lemma \ref{lem:nm} only --- while Theorem \ref{thm:cong} is formalised in part --- its group-ring layer, the $\mathfrak p$-adic step and Dedekind's factorisation step, but not the identification $\mathcal O_{\Q(\zeta_N)}=\Z[\zeta_N]$ --- and Theorem \ref{thm:class}, Corollary \ref{cor:3d}, Lemma \ref{lem:modp}, Proposition \ref{prop:baer} and Proposition \ref{prop:81} rest on prose and computation and have no Lean counterpart; Section \ref{sec:verification} says statement by statement what is covered and Section \ref{sec:layers} which verification layers were run.

## References

::: {#refs}
1. [Bal26] J. Bald, *Symmetries of two-intersection sets with respect to lines in $\PG(3,q)$, $q$ an odd square: general restrictions, the case $q=25$, and a check for $q=9$*, v1.0.1, 2026, \url{https://github.com/jpbald93/two-intersection-sets-pg3q-symmetries}.
2. [BBW91] A. Blokhuis, A. E. Brouwer, H. A. Wilbrink, Hermitian unitals are code words, *Discrete Math.* 97 (1991) 63–68.
3. [BM72] L. D. Baumert, R. J. McEliece, Weights of irreducible cyclic codes, *Information and Control* 20 (1972) 158–175.
4. [CK86] R. Calderbank, W. M. Kantor, The geometry of two-weight codes, *Bull. London Math. Soc.* 18 (1986) 97–122.
5. [CD01] J. Coykendall, J. Dover, Sets with few intersection numbers from Singer subgroup orbits, *European J. Combin.* 22 (2001) 455–464, doi:10.1006/eujc.2000.0471.
6. [CEK00] A. Cossidente, G. L. Ebert, G. Korchmáros, A group-theoretic characterization of classical unitals, *Arch. Math.* 74 (2000) 1–5.
7. [CEK01] A. Cossidente, G. L. Ebert, G. Korchmáros, Unitals in finite Desarguesian planes, *J. Algebraic Combin.* 14 (2001) 119–125, doi:10.1023/A:1011981711246.
8. [DGM+08] A. A. Davydov, M. Giulietti, S. Marcugini, F. Pambianco, On sharply transitive sets in $\PG(2,q)$, *Innov. Incidence Geom.* 6 (2008) 139–151.
9. [FMX16] T. Feng, K. Momihara, Q. Xiang, Three-valued Gauss periods, circulant weighing matrices and association schemes, *J. Algebraic Combin.* 43 (2016) 851–875, doi:10.1007/s10801-016-0664-z.
10. [FHT86] J. C. Fisher, J. W. P. Hirschfeld, J. A. Thas, Complete arcs in planes of square order, *Ann. Discrete Math.* 30 (1986) 243–250.
11. [Giu02] L. Giuzzi, A characterisation of classical unitals, *J. Geom.* 74 (2002) 86–89.
12. [HP01] N. Hamilton, T. Penttila, Sets of type $(a,b)$ from subgroups of $\Gamma L(1,p^R)$, *J. Algebraic Combin.* 13 (2001) 67–76.
13. [Ih24] F. Ihringer, A survey of Cameron–Liebler sets and low degree Boolean functions in Grassmann graphs, arXiv:2411.16288 (2024).
14. [Kes81] B. C. Kestenband, Unital intersections in finite projective planes, *Geom. Dedicata* 11 (1981) 107–117.
15. [LN97] R. Lidl, H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia Math. Appl. 20, Cambridge University Press, 1997.
16. [Mar26] L. Marshall, No set of type $(2,5)$ with respect to lines in $\PG(3,9)$: computer-assisted proof with checkers, software and certificates, v1.0.1, 2026, \url{https://github.com/LeeMarshall1113/pg39-type25}, doi:10.5281/zenodo.24451165 (not peer reviewed).
17. [Mom17] K. Momihara, Construction of strongly regular Cayley graphs based on three-valued Gauss periods, arXiv:1705.07623 (2017).
18. [MWX19] K. Momihara, Q. Wang, Q. Xiang, Cyclotomy, difference sets, sequences with low correlation, strongly regular graphs, and related geometric substructures, survey, arXiv:1809.03007 (2018).
19. [Sch02] B. Schmidt, *Characters and Cyclotomic Fields in Finite Geometry*, Lecture Notes in Math. 1797, Springer, 2002.
20. [SW02] B. Schmidt, C. White, All two-weight irreducible cyclic codes?, *Finite Fields Appl.* 8 (2002) 1–17.
21. [TS72] M. Tallini Scafati, Calotte di tipo $(m,n)$ in uno spazio di Galois $S_{r,q}$, *Atti Accad. Naz. Lincei Rend. Cl. Sci. Fis. Mat. Natur.* (8) 53 (1972) 71–81.
:::
