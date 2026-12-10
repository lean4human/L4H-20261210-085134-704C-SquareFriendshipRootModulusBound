# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Root-modulus bound for square friendship graphs (Jahari–Alikhani, Question 2)

## Original statement

    For each positive integer $n$, form $F_{4,n}$ from $n$ disjoint copies of the cycle $C_4$ by identifying one vertex from each copy into a common hub. Write $D_n(z)$ for its domination polynomial.
    
    Jahari and Alikhani ask for a good upper bound on the moduli of the roots of $D_n$. Prove the following bound for every $n\ge 1$, every real $t>0$, and every complex root $z$ of $D_n$.
    
    $$
    |z|\le \max\left\{8,\ 1+e^t,\ \frac{3+\sqrt{21+8n/t}}{2}\right\}.
    $$

## Source or original work

    Somayeh Jahari and Saeid Alikhani, Domination polynomial of generalized friendship and generalized book graphs, arXiv:1501.05856v1, 23 January 2015. DOI 10.48550/arXiv.1501.05856. §2, Question 2, printed and PDF p. 6. “What is a good upper bound on the modulus of the roots of F4,n?”

## Definitions and assumptions

    A vertex subset $S$ dominates $F_{4,n}$ if every vertex lies in $S$ or has a neighbor in $S$. If $\mathcal{D}_n$ denotes the set of dominating vertex subsets, the domination polynomial is $D_n(z)=\sum_{S\in\mathcal{D}_n}z^{|S|}$.
