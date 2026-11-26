/-
Copyright (c) 2026 Manuel Martinez Flores. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manuel Martinez Flores
-/
module

public import Counterexamples.NowhereDifferentiable
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# Nowhere differentiable functions are dense in the set of continuous functions on the real line

## References

* [Weierstrass, Karl, *Über continuirliche Functionen eines reellen Arguments, die für keinen Werth
  des letzeren einen bestimmten Differentialquotienten besitzen*][weierstrass1895]
* [G. H. Hardy, *Weierstrass's Non-Differentiable Function*][hardyweierstrass]
-/

@[expose] public section

namespace NowhereDifferentiableDense

open NowhereDifferentiable
open Real Topology Filter ContDiff
open Set Metric MeasureTheory

/--
A concrete nowhere differentiable function.
-/
noncomputable def W (x : ℝ) := weierstrass 0.9 7 x

/--
If `f` is not differentiable at `x` and `c ≠ 0`, then `c • f` is not differentiable at `x`.
-/
theorem not_differentiableAt_const_smul {c : ℝ} {hc : c ≠ 0} {f : ℝ → ℝ}
    (x : ℝ) (hf : ¬ DifferentiableAt ℝ f x) :
    ¬ DifferentiableAt ℝ (c• f) x := by
    by_contra h
    apply hf
    rw [←show (1/c) • c • f = f from by simp [hc]]
    apply DifferentiableAt.const_smul h

/--
If `f` is differentiable at `x` and `g` is not differentiable at `x`,
then `f + g` is not differentiable at `x`.
-/
theorem not_differentiableAt_of_differentiableAt_add_not_differentiableAt
    {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : ¬ DifferentiableAt ℝ g x) : ¬ DifferentiableAt ℝ (f + g) x := by
    by_contra h
    apply hg
    simpa using h.sub hf

/--
The function `W` is bounded by `10`.
-/
theorem abs_W_le_ten (x : ℝ) : |W x| ≤ 10 := by
    apply HasSum.norm_le_of_bounded (f := fun n : ℕ => (0.9)^n * cos (7 ^ n * π * x))
        (g := fun n : ℕ => (0.9)^n)
    ·   apply HasSumUniformlyOn.hasSum (hasSumUniformlyOn_weierstrass (a := 0.9) (by norm_num) 7)
        trivial
    ·   rw [show (10 : ℝ) = (1 - 0.9)⁻¹ from by ring]
        apply hasSum_geometric_of_abs_lt_one (r := 0.9) (by norm_num)
    ·   intro n
        norm_num
        apply abs_cos_le_one

/--
The set of nowhere differentiable functions is dense in the set of
smooth functions with respect to the uniform metric.
-/
theorem dense_setOf_contDiff_nowhereDifferentiable (ε : ℝ) (hε : ε > 0) (f : C(ℝ, ℝ))
    {hf : ContDiff ℝ ∞ f} : ∃ g : C(ℝ, ℝ), (∀ x : ℝ, ¬ DifferentiableAt ℝ g x) ∧
    (∀ x, |f x - g x| < ε) := by
    use ⟨f + (ε/40) • W, by
        apply Continuous.add
        · continuity
        · apply Continuous.const_smul
          · apply UniformContinuous.continuous
            apply uniformContinuous_weierstrass (a:= 0.9) (by norm_num) 7⟩
    constructor
    · intro x
      apply not_differentiableAt_of_differentiableAt_add_not_differentiableAt
      · refine ContDiffAt.differentiableAt (ContDiff.contDiffAt hf) (by simp)
      · apply not_differentiableAt_const_smul
        · positivity
        · exact not_differentiableAt_weierstrass_seven x
    · intro x
      simp only [ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sub_add_cancel_left, abs_neg, abs_mul]
      nth_rw 2 [show ε = (ε/20) * 20 from by simp]
      exact mul_lt_mul'' (by rw [abs_of_pos (by positivity)]; linarith)
        (by linarith [abs_W_le_ten x]) (by simp) (by simp)

/--
For any compact set `K`, the set of smooth functions is dense in `C(K, ℝ)`
with respect to the sup norm.
-/
theorem dense_setOf_continuous_contDiff (K : Set ℝ) (hK : IsCompact K) (ε : ℝ) (hε : ε > 0)
    (f : C(ℝ, ℝ)) :
    ∃ g : C(ℝ, ℝ), (ContDiff ℝ ∞ g ∧ (∀ x ∈ K, |g x - f x| < ε)) := by
    have h : f ∈ closure {f : C(ℝ, ℝ) | ContDiff ℝ ∞ f} := ContinuousMap.dense_setOfPred_contDiff f
    rw [mem_closure_iff_nhds_basis
    (nhds_basis_uniformity uniformity_basis_dist.compactConvergenceUniformity)] at h
    simp only [mem_ofPred_eq, dist_eq, SetRel.mem_ball, and_imp, Prod.forall] at h
    obtain ⟨g, hgDiff, hg⟩ := h K ε hK hε
    use g

/--
The set of nowhere differentiable functions is dense in `C(ℝ, ℝ)`.
-/
theorem dense_setOf_continuous_nowhereDifferentiable :
    Dense {f : C(ℝ, ℝ) | ∀ x, ¬ DifferentiableAt ℝ f x} := by
    intro f
    rw [mem_closure_iff_nhds_basis
    (nhds_basis_uniformity uniformity_basis_dist.compactConvergenceUniformity)]
    simp only [mem_ofPred_eq, SetRel.mem_ball, and_imp, Prod.forall]
    intro K ε hK hε
    obtain ⟨G, hGdiff, hGK⟩ :=
        dense_setOf_continuous_contDiff K (hK := hK) (ε/2) (by positivity) f
    obtain ⟨g, hgdiff, hg⟩ :=
        dense_setOf_contDiff_nowhereDifferentiable (ε/2) (by positivity) G (hf := hGdiff)
    use g
    simp only [hgdiff, not_false_eq_true, implies_true, dist_eq, true_and]
    intro x hxK
    calc
      |g x - f x| = |(g x - G x) + (G x - f x)| := by ring_nf
      _ ≤ |g x - G x| + |G x - f x| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := by
            refine add_lt_add ?_ ?_
            · rw [abs_sub_comm]; exact hg x
            · exact hGK x hxK
      _ = ε := by ring


end NowhereDifferentiableDense
