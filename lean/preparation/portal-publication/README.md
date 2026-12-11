# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Matching to a sparse paving matroid with one additional ground element

## Original statement

    Let $G$ be a torsion-free abelian group, and let $M$ and $N$ be finite loopless matroids over $G$ of the same positive rank $n$. Suppose that $N$ is sparse paving, $0\notin E(N)$, and
    $$|E(M)|+1=|E(N)|.$$
    Is $M$ matched to $N$? In other words, must every ordered basis $(a_1,\ldots,a_n)$ of $M$ admit an ordered basis $(b_1,\ldots,b_n)$ of $N$ satisfying
    $$a_i+b_i\notin E(M)\qquad(1\le i\le n)?$$
    This is the first cardinality alternative in Question 2.7 of Aliabadi and Zerbib.

## Source or original work

    Mohsen Aliabadi and Shira Zerbib, Matchings in matroids over abelian groups, Journal of Algebraic Combinatorics (2024), DOI 10.1007/s10801-024-01308-z. In arXiv version 2202.07719v3, Section 2, page 5, Question 2.7, first cardinality alternative. The conventions and definitions appear in Section 1.2 on page 2.

## Definitions and assumptions

    A matroid over $G$ has a finite ground set $E(M)\subseteq G$. A matroid is loopless if each ground element belongs to a basis. The group is written additively, and torsion-free means that $kx=0$ for a positive integer $k$ implies $x=0$. A rank-$r$ matroid $P$ is paving if every $(r-1)$-element subset of $E(P)$ is independent. It is sparse paving if both $P$ and its dual $P^*$ are paving, where the dual bases are the complements in $E(P)$ of the bases of $P$. The matchability condition refers to the whole source ground set and quantifies over every ordered source basis, with a possibly different ordered target basis for each source basis.
