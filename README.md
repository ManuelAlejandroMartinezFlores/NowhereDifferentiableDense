# Nowhere Differentiable Functions Are Dense in $`C(\mathbb{R}, \mathbb{R})`$


## Overview

This project formalizes the theorem that the set of nowhere differentiable functions,

```math
\{ f \in C(\mathbb{R}, \mathbb{R}) : f \text{ is nowhere differentiable} \},
```

is dense in the space of real-valued continuous functions on the real line, $`C(\mathbb{R}, \mathbb{R})`$, equipped with the compact uniform convergence topology.


## Proof Strategy

The formal proof leverages two existing results in Lean's **Mathlib**:

1. **Concrete Nowhere Differentiable Function:** Mathlib provides a bounded, continuous, nowhere differentiable Weierstrass-type function:
   ```math
   W(x) = \Sigma_{n \in \mathbb{N}_0} (0.9)^n \cos(7^n \pi x).
   ```
2. **Density of Smooth Functions:** The space of smooth functions $`C^\infty(\mathbb{R}, \mathbb{R})`$ is dense in $`C(\mathbb{R}, \mathbb{R})`$.

### Construction

Given any continuous function $`f \in C(\mathbb{R}, \mathbb{R})`$, a compact set $`K \subset \mathbb{R}`$, and $`\varepsilon > 0`$:

1. Choose a smooth function $`g \in C^\infty(\mathbb{R}, \mathbb{R})`$ such that:
   ```math
   \sup_K |f - g| < \varepsilon.
   ```
2. Define $`h := g + \varepsilon W`$. Since $`g`$ is smooth and $`W`$ is nowhere differentiable, their sum $`h`$ is also nowhere differentiable.
3. Bound the uniform distance on $`K`$ using the triangle inequality:
   ```math
   \sup_K |f - h| \le \sup_K |f - g| + \varepsilon \sup_K |W| \le \left(1 + \sup_K |W|\right)\varepsilon.
   ```



## Formalization Details

* **Completeness:** The formalization contains no `sorry`s or unfinished proofs.
* **Explicit Proofs:** All initial `grind` tactic calls were replaced with explicit `rw` or `calc` blocks for clarity and stability.
* **Key Tactics:** The `continuity` and `positivity` tactics proved particularly useful throughout the formalization.
* **Explicit Bounds:** Keeping constants in the inequality bounds explicit simplified the algebraic manipulations.
* **Proof by Contradiction:** Because "nowhere differentiable" is expressed as a negation, proofs by contradiction were used effectively to establish that $`g + \varepsilon W`$ retains nowhere differentiability.
* **Adaptation of Existing Code:** Most formalization techniques were adapted directly from Mathlib's `ContinuousMap.dense_setOf_contDiff` implementation and its nowhere-differentiable counterexample source.


## References

* [Mathlib `Counterexamples.NowhereDifferentiable` Documentation](https://leanprover-community.github.io/mathlib4_docs/Counterexamples/NowhereDifferentiable.html)
* [Mathlib `ContinuousMap.dense_setOf_contDiff` Documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/BumpFunction/SmoothApprox.html#ContinuousMap.dense_setOf_contDiff)
