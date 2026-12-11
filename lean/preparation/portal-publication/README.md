# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Uniform convergence for two-term moving-average records under Pareto laws

## Original statement

    For each $\theta>0$, let $X_1,X_2,\ldots$ be independent and identically distributed with density $f_\theta(x)=\theta x^{-1-\theta}$ for $x>1$ and zero elsewhere. Set $Y_j=X_{j-1}+X_j$ for $j\ge 2$. For each integer $n\ge 3$, define the strict record probability
    $$
    Q_n(\theta)=\Pr\!\left(Y_n>Y_j\ \text{for every }2\le j<n\right).
    $$
    
    Does $nQ_n(\theta)$ converge to $3/2$ from below as $\theta$ tends to zero through positive values, uniformly in $n\ge 3$? More precisely, for every $\varepsilon>0$, does there exist $\delta>0$ such that for every $0<\theta<\delta$ and every integer $n\ge 3$,
    $$
    0\le \frac32-nQ_n(\theta)<\varepsilon?
    $$

## Source or original work

    Claude Godrèche and Jean-Marc Luck, Records for the moving average of a time series. ArXiv version two, page thirty-one, the final sentence of Section Six, subsection Six. Figure One and Table One specify the power-law family.

## Definitions and assumptions

    The observations are independent for each fixed positive tail index $\theta$ and have the same Pareto law with lower endpoint $1$. Records use strict comparison and start with the first complete two-term sum $Y_2$.
