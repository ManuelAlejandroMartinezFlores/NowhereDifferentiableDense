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
# Nowhere Differentiable functions are dense in the set of continuous functions on the real line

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


noncomputable def W (x : ℝ) := weierstrass 0.9 7 x

theorem not_differentiableAt_W (x : ℝ) : ¬ DifferentiableAt ℝ W x :=
    not_differentiableAt_weierstrass_seven x

theorem not_differentiableAt_const_smul {c : ℝ} {hc : c ≠ 0} {f : ℝ → ℝ}
    (x : ℝ) (hf : ¬ DifferentiableAt ℝ f x) :
    ¬ DifferentiableAt ℝ (c• f) x := by
    by_contra h
    apply hf
    rw [←show (1/c) • c • f = f from by simp [hc]]
    apply DifferentiableAt.const_smul h


theorem notDiff_of_diff_add_notDiff {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : ¬ DifferentiableAt ℝ g x) : ¬ DifferentiableAt ℝ (f + g) x := by
    by_contra h
    apply hg
    simpa using h.sub hf

theorem not_differentiableAt_epsW {ε : ℝ} {hε : ε > 0} {x : ℝ} :
    ¬ DifferentiableAt ℝ (ε • W) x := by
    apply not_differentiableAt_const_smul (hc := hε.ne') x (not_differentiableAt_W x)

theorem bounded_W (x : ℝ) : |W x| ≤ 10 := by
    apply HasSum.norm_le_of_bounded (f := fun n : ℕ => (0.9)^n * cos (7 ^ n * π * x))
        (g := fun n : ℕ => (0.9)^n)
    ·   apply HasSumUniformlyOn.hasSum (hasSumUniformlyOn_weierstrass (a := 0.9) (by norm_num) 7)
        trivial
    ·   rw [show (10 : ℝ) = (1 - 0.9)⁻¹ from by ring]
        apply hasSum_geometric_of_abs_lt_one (r := 0.9) (by norm_num)
    ·   intro n
        norm_num
        apply abs_cos_le_one

theorem metricDense_setOfCont_notDiff (ε : ℝ) (hε : ε > 0) (f : C(ℝ, ℝ)) {hf : ContDiff ℝ ∞ f} :
    ∃ g : C(ℝ, ℝ), (∀ x : ℝ, ¬ DifferentiableAt ℝ g x) ∧ (∀ x, |f x - g x| < ε) := by
    let G :=  f + (ε/40) • W
    have : Continuous G := by
        apply Continuous.add
        · continuity
        · apply Continuous.const_smul
          · apply UniformContinuous.continuous
            apply uniformContinuous_weierstrass (a:= 0.9) (by norm_num) 7
    use ⟨G, this⟩
    constructor
    · intro x
      apply notDiff_of_diff_add_notDiff
      · refine ContDiffAt.differentiableAt (ContDiff.contDiffAt hf) (by simp)
      · apply not_differentiableAt_epsW
        · positivity
    · intro x
      simp only [ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sub_add_cancel_left, abs_neg, abs_mul, G]
      nth_rw 2 [show ε = (ε/20) * 20 from by simp]
      exact mul_lt_mul'' (by grind) (by linarith [bounded_W x]) (by simp) (by simp)


theorem metricDense_setOfCont_contDiff (K : Set ℝ) (hK : IsCompact K) (ε : ℝ) (hε : ε > 0)
    (f : C(ℝ, ℝ)) :
    ∃ g : C(ℝ, ℝ), (ContDiff ℝ ∞ g ∧ (∀ x ∈ K, |g x - f x| < ε)) := by
    have h : f ∈ closure {f : C(ℝ, ℝ) | ContDiff ℝ ∞ f} := ContinuousMap.dense_setOfPred_contDiff f
    rw [mem_closure_iff_nhds_basis
    (nhds_basis_uniformity uniformity_basis_dist.compactConvergenceUniformity)] at h
    simp only [mem_ofPred_eq, dist_eq, SetRel.mem_ball, and_imp, Prod.forall] at h
    obtain ⟨g, _⟩ := h K ε hK hε
    use g


theorem dense_setOfCont_notDiff : Dense {f : C(ℝ, ℝ) | ∀ x, ¬ DifferentiableAt ℝ f x} := by
    intro f
    rw [mem_closure_iff_nhds_basis
    (nhds_basis_uniformity uniformity_basis_dist.compactConvergenceUniformity)]
    simp only [mem_ofPred_eq, SetRel.mem_ball, and_imp, Prod.forall]
    intro K ε hK hε
    obtain ⟨G, hGdiff, hGK⟩ :=
        metricDense_setOfCont_contDiff K (hK := hK) (ε/2) (hε := by linarith) f
    obtain ⟨g, hgdiff, hg⟩ :=
        metricDense_setOfCont_notDiff (ε/2) (hε := by linarith) G (hf := hGdiff)
    use g
    simp only [hgdiff, not_false_eq_true, implies_true, dist_eq, true_and]
    intro x hxK
    grind


end NowhereDifferentiableDense
