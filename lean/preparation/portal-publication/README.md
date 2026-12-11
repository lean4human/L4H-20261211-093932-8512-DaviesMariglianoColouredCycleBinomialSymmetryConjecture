# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Davies–Marigliano conjecture on binomial relations for edge-coloured cycles

## Original statement

    For every integer $n\ge 3$, give the simple undirected cycle $C_n$ any edge colouring and give all vertices one common colour. Let $L$ be its complex matrix space and $L^{-1}$ its reciprocal variety, defined below. The conjecture asserts that every binomial linear form in the vanishing ideal $I(L^{-1})$ is induced by a colour-preserving automorphism of the cycle.
    
    Explicitly, let $x_{ij}$ be the coordinate of a symmetric matrix at the unordered pair $\{i,j\}$. For any two distinct coordinate pairs $\{i,j\}$ and $\{k,\ell\}$, with repeated vertices allowed within a pair, take any $a,b\in\mathbb C\setminus\{0\}$. If $a x_{ij}-b x_{k\ell}$ vanishes on $L^{-1}$, then $a=b$ and there is a colour-preserving automorphism $\sigma$ with $\{\sigma(i),\sigma(j)\}=\{k,\ell\}$. Thus the form is a nonzero scalar multiple of the coordinate difference induced by $\sigma$. The coordinate pairs may be diagonals, edges or nonedges.

## Source or original work

    Isobel Davies and Orlando Marigliano, Coloured Graphical Models and their Symmetries, fifth arXiv version, January 2025. Section Four, Conjecture Four dot Two, page eleven.

## Definitions and assumptions

    An edge colouring is a partition of the edge set into colour classes. Give each edge colour $c$ an independent complex parameter $\lambda_c$ and give the single vertex colour a complex parameter $t$. The space $L$ consists of all complex symmetric matrices $A$ with $A_{ii}=t$, $A_{ij}=\lambda_c$ on an edge of colour $c$, and $A_{ij}=0$ on off-diagonal nonedges, as the parameters vary over all complex values.
    
    The reciprocal variety is the Zariski closure of $\{A^{-1}:A\in L,\ \det A\ne 0\}$ in the space of complex symmetric matrices. Its vanishing ideal consists of the polynomials that vanish on this closure. A colour-preserving automorphism is a permutation of the vertices that preserves adjacency and each edge colour. The common vertex colour is preserved by every vertex permutation.
