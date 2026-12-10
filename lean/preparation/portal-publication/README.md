# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kotěšovec’s root-limit conjecture for OEIS A092687

## Original statement

    Prove the following limit of the real nth roots of the sequence defined below.
    
    $$\lim_{n\to\infty} a(n)^{1/n}=3.$$

## Source or original work

    OEIS A092687, revision 18, comment at line 6 by Václav Kotěšovec on June 29, 2015. Paul D. Hanna created the entry in 2004 and supplied the recurrence in the formula at line 8 in 2006. Lines 15 and 19 give the base case and starting offset, respectively.

## Definitions and assumptions

    Let $a:\mathbb{N}\to\mathbb{N}$ be defined by $a(0)=1$ and the following recurrence for all positive integers $n$.
    
    $$a(n)=\sum_{k=0}^{\lfloor n/2\rfloor}\binom{n-k}{k}\,2^{n-2k}\,a(k).$$
    
    Each index $k$ in the sum is strictly less than $n$, so the recurrence defines a unique sequence. Take the roots in the real numbers for positive $n$.
