# Nowhere Differentiable Functions Are Dense in $`C(E, F)`$


## Overview

This project formalizes the theorem that for any nontrivial finite-dimensional real normed space $`E`$ and any nontrivial real Banach space $`F`$, the set of nowhere differentiable functions,

```math
\{ f \in C(E, F) : f \text{ is nowhere differentiable} \},
```

is dense in the space of continuous functions $`C(E, F)`$, equipped with the compact uniform convergence topology.


## Proof Strategy

The formal proof generalizes the classical one-dimensional construction by combining Mathlib's Weierstrass counterexample, smooth approximation in normed spaces, and Hahn–Banach dual functionals:

1. **Concrete Nowhere Differentiable Function:** Mathlib provides a bounded, continuous, nowhere differentiable Weierstrass-type function on $`\mathbb{R}`$ with global bound $`\vert{}W(t)\vert{} \le 10`$:
```math
W(t) = \sum_{n \in \mathbb{N}_0} (0.9)^n \cos(7^n \pi t).
```
2. **Density of Smooth Functions:** For finite-dimensional $`E`$ and complete $`F`$, the space of smooth functions $`C^\infty(E, F)`$ is dense in $`C(E, F)`$ (`ContinuousMap.dense_setOfPred_contDiff`).
3. **Separating Dual Vectors (Hahn–Banach):** Since $`E`$ and $`F`$ are nontrivial, we can pick unit vectors $`u \in E`$ and $`v \in F`$ ($`\Vert{}u\Vert{} = \Vert{}v\Vert{} = 1`$) together with a continuous linear functional $`\varphi \in E^*`$ (`StrongDual ℝ E`) satisfying $`\varphi(u) = 1`$.

### Construction

Given any continuous function $`f \in C(E, F)`$, a compact set $`K \subset E`$, and $`\varepsilon > 0`$:

1. Choose a smooth function $`G \in C^\infty(E, F)`$ such that for all $`x \in K`$:
```math
\|G(x) - f(x)\| < \frac{\varepsilon}{2}.
```
2. Lift $`W : \mathbb{R} \to \mathbb{R}`$ to $`C(E, F)`$ by composing with $`\varphi`$ and scaling along $`v`$, and perturb $`G`$ by defining:
```math
H(x) := G(x) + \left(\frac{\varepsilon}{80} W(\varphi(x))\right) v.
```
3. **Nowhere Differentiability:**
   - Precomposing $`W \circ \varphi`$ with the affine line $`\gamma(t) = x + (t - \varphi(x)) u'`$ (where $`\varphi(u') = 1`$) recovers $`W`$, showing via the chain rule that $`W \circ \varphi`$ is nowhere differentiable on $`E`$.
   - Scaling by $`\frac{\varepsilon}{80} \ne 0`$ and multiplying by $`v \ne 0`$ preserves nowhere differentiability (verified by postcomposing with a separating dual functional on $`F`$).
   - Adding the smooth function $`G`$ preserves nowhere differentiability, so $`H`$ is nowhere differentiable on $`E`$.
4. **Uniform Bound on $`K`$:** Using the triangle inequality, $`\Vert{}v\Vert{} = 1`$, and the global bound $`\vert{}W(\varphi(x))\vert{} \le 10`$, for every $`x \in K`$:
```math
\|H(x) - f(x)\| \le \|G(x) - f(x)\| + \frac{\varepsilon}{80} |W(\varphi(x))| \|v\| < \frac{\varepsilon}{2} + \frac{10\varepsilon}{80} < \varepsilon.
```


## Formalization Details

- The formalization contains no `sorry`s or unfinished proofs.
- All initial `grind` tactic calls were replaced with explicit `rw`, `abel_nf`, `gcongr`, and `calc` blocks for clarity and stability.
- The `SeparatingDual.exists_eq_one` (Hahn–Banach) theorem and `ContinuousLinearMap.exists_ne_zero` were used to bridge between the 1D Weierstrass function $`W`$ and arbitrary normed spaces $`E`$ and $`F`$.
- The `continuity`, `positivity`, and `linarith` tactics streamlined the topological and inequality proofs, while keeping constants explicit (such as the global bound $`|W(t)| \le 10`$ and scaling factor $`\varepsilon / 80`$) simplified the `calc` chain.
- Most formalization techniques were adapted directly from Mathlib's `ContinuousMap.dense_setOf_contDiff` implementation and its nowhere-differentiable counterexample source.


## References

- [Mathlib `Counterexamples.NowhereDifferentiable` Documentation](https://leanprover-community.github.io/mathlib4_docs/Counterexamples/NowhereDifferentiable.html)
- [Mathlib `ContinuousMap.dense_setOf_contDiff` Documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/BumpFunction/SmoothApprox.html#ContinuousMap.dense_setOf_contDiff)
- K. Weierstrass, *Über continuirliche Functionen eines reellen Arguments, die für keinen Werth des letzeren einen bestimmten Differentialquotienten besitzen* (1895)
- G. H. Hardy, *Weierstrass's Non-Differentiable Function*, Trans. Amer. Math. Soc. 17 (1916), 301–325
