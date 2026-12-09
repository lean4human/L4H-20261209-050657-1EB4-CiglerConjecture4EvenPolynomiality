# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cigler’s Conjecture 4 on polynomiality for even Catalan convolution powers

## Original statement

    For each integer $k\ge 1$, each integer $j$ with $0\le j<k$, and each integer shift $m$, prove that there is a polynomial $P_{k,m,j}\in\mathbb Q[X]$ such that
    
    $$
    P_{k,m,j}(n)=(-1)^{n\binom{k}{2}}D_{2k,m}(kn+j)
    \qquad\text{for all }n\in\mathbb Z_{\ge 0}.
    $$

## Source or original work

    Johann Cigler, Some experimental observations about Hankel determinants of convolution powers of Catalan numbers, arXiv:2308.07642v2 (2023), DOI 10.48550/arXiv.2308.07642. §2, Conjecture 4 on p. 3, even-power equation (16) and polynomiality conclusion on p. 4. Definitions (1) and (2) are on p. 1.

## Definitions and assumptions

    For $r\ge1$, let $C_{r,t}$ be the coefficient of degree $t$ in the $r$th power of the Catalan generating function, with negative indices extended by zero. Equation (1) gives
    
    $$
    C_{r,t}=\begin{cases}
    \dfrac{r}{2t+r}\binom{2t+r}{t},&t\ge 0,\\
    0,&t<0.
    \end{cases}
    $$
    
    For $m\in\mathbb Z$ and $N\ge0$, use the Hankel determinant with integer shift $m$.
    
    $$
    D_{r,m}(N)=\det\bigl(C_{r,i+j+m}\bigr)_{0\le i,j<N},
    \qquad D_{r,m}(0)=1.
    $$
    
    The same polynomial must work for every $n\ge0$ at fixed $k,m,j$. The zero polynomial is allowed.
