# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Weak coset-likeness of divisible partition lattices

## Original statement

    Let $J$ be the set of join-irreducible elements of $L$ and let $J_x=\{j\in J:j\le x\}$ for $x\in L$. Write $\mu$ for the Möbius function of $L$. The probabilistic zeta function is
    $$P(L,s)=\sum_{x\in L\setminus\{\hat 0\}}\mu(x,\hat 1)\left(\frac{|J|}{|J_x|}\right)^{-s},\qquad s\in\mathbb C.$$
    Here a positive real base raised to a complex power uses the real logarithm of the base.
    
    Is $L$ weakly coset-like for every such pair $d,n$? That is, for each pair, do there exist an integer $N\ge 1$ and complex coefficients $a_1,\ldots,a_N$ such that
    $$P(L,s)=\sum_{m=1}^N a_m m^{-s}\qquad\text{for every }s\in\mathbb C?$$

## Source or original work

    Besfort Shala, The Probabilistic Zeta Function of a Finite Lattice, sixth arXiv version. The second sentence of Question Seven dot Four appears on page sixteen.

## Definitions and assumptions

    Let $d$ and $n$ be positive integers. Let $L=\Pi^d_{dn}$ consist of the partitions of $\{1,\ldots,dn\}$ into blocks whose sizes are divisible by $d$. Order the partitions by refinement and adjoin an artificial bottom element $\hat 0$. The one-block partition is the top element $\hat 1$.
