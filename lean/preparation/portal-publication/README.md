# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Rigo–Stipulanti–Whiteland Question C on strict binomial complexity hierarchies (levels ℓ ≥ 2)

## Original statement

    Let $A=\{0,1,2,3\}$. For an infinite word $w\in A^{\mathbb N}$, let $L_n(w)$ be its set of distinct contiguous factors of length $n$, and let $p_w(n)=|L_n(w)|$. For finite words $u,x\in A^*$, let $\binom{u}{x}$ count the strictly increasing choices of positions in $u$ that spell $x$. Two factors $u,v$ are $k$-binomially equivalent if $\binom{u}{x}=\binom{v}{x}$ for every $x$ of length at most $k$. Write $b_w^{(k)}(n)$ for the number of these equivalence classes represented in $L_n(w)$. Write $f\prec g$ if $f(n)<g(n)$ for infinitely many $n$.
    
    For every integer $\ell\ge2$, does there exist such a word $w$, which may depend on $\ell$, whose first binomial complexity $b_w^{(1)}$ is unbounded and whose hierarchy satisfies
    $$
    b_w^{(j)}\prec b_w^{(j+1)}\quad(1\le j<\ell),
    \qquad b_w^{(\ell)}(n)=p_w(n)\quad\text{for every }n\ge0\,?
    $$

## Source or original work

    Michel Rigo, Manon Stipulanti, and Markus A. Whiteland, Characterizations of families of morphisms and words via binomial complexities, arXiv:2201.04603v2, 6 December 2022. §7.1, Question C, p. 30, existence part at heights ℓ ≥ 2. See also Remark 7.1 (p. 30) and the pure morphic follow-up (pp. 30–31).

## Definitions and assumptions

    The word is indexed by $\mathbb N=\{0,1,2,\ldots\}$ and may use any subset of $A$. The empty factor is included at length zero. Unboundedness means that for every $M\in\mathbb N$ there exists $n\in\mathbb N$ with $b_w^{(1)}(n)>M$.
