# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kok’s Conjecture 2.5(c) on linear Jaco graphs with three maximum-degree vertices

## Original statement

    Let $X_n$ be the set of all vertices of maximum degree in the finite linear Jaco graph $J_n(x)$. Kok conjectures that for every integer $n\ge 3$, $|X_n|=3$ if and only if there is an integer $t\ge 2$ with $n=a(t)$, where $a(t)=2\left\lfloor\frac{t(1+\sqrt{5})^2}{4}\right\rfloor-(t+2)$. The floor applies to the entire fraction. This is OEIS A134859 at its original index $t$, with the term $a(1)=1$ omitted. The first retained orders are $6,9,14,19,22,27,30$. The accompanying $p$-graphical clause writes $p(G)=|X|=3$ for this case. In terms of the numerical realization defined in Section 1, the parameter is the graph order $p(G)=|V(G)|$ on the family selected by $|X_n|=3$, and each retained term is realized by $J_{a(t)}(x)$.

## Source or original work

    Johan Kok, arXiv:2507.16500v1 (22 July 2025), §2.2, Conjecture 2.5(c), printed p. 5, and its accompanying clause on p. 6.

## Definitions and assumptions

    $J_n(x)$ is the simple undirected graph on $v_1,\ldots,v_n$ in Section 2, with linear rule $f(i)=i$. Start with the path $v_1v_2v_3$ and isolate the higher labels. For $i=3,\ldots,n-1$ in order, join $v_i$ to the longest initial segment of $v_{i+1},\ldots,v_n$ for which its degree is at most $i$. Equivalently, let $d_i=\#\{k:1\le k<i,\ i\le r_k\}$ and $r_i=2i-d_i$. For $1\le i<j\le n$ put an edge between $v_i$ and $v_j$ exactly when $j\le r_i$. Degrees and their maximum are computed in the finite graph.
