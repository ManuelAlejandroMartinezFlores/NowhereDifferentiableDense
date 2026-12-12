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
# Nowhere differentiable functions are dense in the set of continuous functions

Let `E` be a nontrivial finite-dimensional real normed space and let `F` be a nontrivial real Banach
space. Then, the set `{f : C(E, F) | f is nowhere differentiable}` is dense in `C(E, F)`.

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
If `f : E → ℝ` is not differentiable at `x` and `c ≠ 0`, then `c • f` is not differentiable at `x`.
-/
theorem not_differentiableAt_const_smul (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {c : ℝ} {hc : c ≠ 0} {f : E → ℝ}
    (x : E) (hf : ¬ DifferentiableAt ℝ f x) :
    ¬ DifferentiableAt ℝ (c • f) x := by
    by_contra h
    apply hf
    rw [←show (1/c) • c • f = f from by simp [hc]]
    apply DifferentiableAt.const_smul h


/--
If `f : E → ℝ` is not differentiable at `x` and `v ≠ 0`, then `f • v` is not differentiable at `x`.
-/
theorem not_differentiableAt_const_smul_E (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [Nontrivial F] {f : E → ℝ} {x : E} (hf : ¬ DifferentiableAt ℝ f x)
    (v : F) (hv : v ≠ 0) :
    ¬ DifferentiableAt ℝ (fun x => (f x) • v) x := by
    by_contra h
    apply hf
    obtain ⟨φ, hφv⟩ := SeparatingDual.exists_eq_one (V := F) (R := ℝ) hv
    rw [←show (fun x => φ ((f x) • v)) = f from by simp [hφv]]
    apply DifferentiableAt.comp
    · simp
    · assumption

/--
If `f` is differentiable at `x` and `g` is not differentiable at `x`,
then `f + g` is not differentiable at `x`.
-/
theorem not_differentiableAt_of_differentiableAt_add_not_differentiableAt (E : Type*)
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [Nontrivial F]
  {f g : E → F} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : ¬ DifferentiableAt ℝ g x) : ¬ DifferentiableAt ℝ (f + g) x := by
    by_contra h
    apply hg
    simpa using h.sub hf

/--
Given `φ` in the strong dual of `E` such that `φ ≠ 0`, and a not differentiable function
`f : ℝ → ℝ` at `φ x`. Then `f ∘ φ` is not differentiable at `x`.
-/
theorem not_differentiableAt_of_not_differentiableAt_comp_StrongDual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (φ : StrongDual ℝ E) (hφ : φ ≠ 0) {x : E} {f : ℝ → ℝ} (hf : ¬ DifferentiableAt ℝ f (φ x)) :
    ¬ DifferentiableAt ℝ (f ∘ φ) x := by
  by_contra h
  apply hf
  obtain ⟨u₀, hu₀⟩ := ContinuousLinearMap.exists_ne_zero hφ
  let u : E := (φ u₀)⁻¹ • u₀
  have hu : φ u = 1 := by simp [u,hu₀]
  let γ : ℝ → E := (fun t => x + (t - φ x) • u)
  rw [←show (f ∘ φ) ∘ γ = f from by ext t; simp [γ, hu]]
  have : γ (φ x) = x := by simp [γ]
  rw [←show γ (φ x) = x from by simp [γ]] at h
  apply DifferentiableAt.comp
  · assumption
  · apply DifferentiableAt.comp
    · simp only [sub_self, zero_smul]
      apply DifferentiableAt.add
      · exact differentiableAt_const x
      · exact differentiableAt_id
    · simp

/--
The function `W` is bounded by `10`.
-/
theorem abs_W_le_ten (x : ℝ) : |W x| ≤ 10 := by
    apply HasSum.norm_le_of_bounded (f := fun n : ℕ => (0.9)^n * cos (7 ^ n * π * x))
        (g := fun n : ℕ => (0.9)^n)
    · apply HasSumUniformlyOn.hasSum (hasSumUniformlyOn_weierstrass (a := 0.9) (by norm_num) 7)
      trivial
    · rw [show (10 : ℝ) = (1 - 0.9)⁻¹ from by ring]
      apply hasSum_geometric_of_abs_lt_one (r := 0.9) (by norm_num)
    · intro n
      norm_num
      apply abs_cos_le_one

/--
For any compact set `K ⊆ E`, the set of smooth functions is dense in `C(K, F)`
with respect to the sup norm.
-/
theorem dense_setOf_continuous_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [Nontrivial F] (K : Set E) (hK : IsCompact K) (ε : ℝ) (hε : ε > 0)
  (f : C(E, F)) :
  ∃ g : C(E, F), (ContDiff ℝ ∞ g ∧ (∀ x ∈ K, ‖g x - f x‖ < ε)) := by
    have h : f ∈ closure {f : C(E, F) | ContDiff ℝ ∞ f} := ContinuousMap.dense_setOfPred_contDiff f
    rw [mem_closure_iff_nhds_basis
    (nhds_basis_uniformity uniformity_basis_dist.compactConvergenceUniformity)] at h
    simp only [mem_ofPred_eq, SetRel.mem_ball, and_imp, Prod.forall] at h
    obtain ⟨g, hgDiff, hg⟩ := h K ε hK hε
    use g
    constructor
    · assumption
    · intro x hxK
      simpa [dist_eq_norm] using hg x hxK


/--
Nowhere differentiable functions are dense in `C(E, F)`
-/
theorem dense_setOf_continuous_nowhereDifferentiable₁
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [Nontrivial F] :
    Dense {f : C(E, F) | ∀ x : E, ¬ DifferentiableAt ℝ f x} := by
  intro f
  rw [mem_closure_iff_nhds_basis
    (nhds_basis_uniformity uniformity_basis_dist.compactConvergenceUniformity)]
  simp only [mem_ofPred_eq, SetRel.mem_ball, and_imp, Prod.forall]
  intro K ε hK hε
  obtain ⟨G, hGdiff, hG⟩ := dense_setOf_continuous_contDiff K hK (ε/2) (by positivity) f
  obtain ⟨v, hv⟩ := exists_norm_eq F zero_le_one
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  obtain ⟨φ, hφv⟩ := SeparatingDual.exists_eq_one (V := E) (R := ℝ) (x := u) (by
    simp only [ne_eq]; rw[←norm_eq_zero, hu]; simp)
  use ⟨(fun x => G x + ((ε/80) * (W (φ x))) • v), by
    refine Continuous.add (by continuity) ?_
    refine Continuous.fun_smul ?_ (by continuity)
    apply Continuous.const_mul
    apply Continuous.comp
    · exact UniformContinuous.continuous (uniformContinuous_weierstrass (a:= 0.9) (by norm_num) 7)
    · continuity⟩
  constructor
  · intro x
    apply not_differentiableAt_of_differentiableAt_add_not_differentiableAt
    · exact ContDiffAt.differentiableAt (ContDiff.contDiffAt hGdiff) (by simp)
    · apply not_differentiableAt_const_smul_E
      · apply not_differentiableAt_const_smul
        · simp [hε.ne']
        · apply not_differentiableAt_of_not_differentiableAt_comp_StrongDual
          · by_contra hφ
            simp [hφ] at hφv
          exact not_differentiableAt_weierstrass_seven (φ x)
      · simp only [ne_eq]; rw [←norm_eq_zero, hv]; simp
  · intro x hxK
    simp only [ContinuousMap.coe_mk, dist_eq_norm]
    calc
      ‖G x + (ε / 80 * W (φ x)) • v - f x‖ = ‖(G x - f x) + (ε / 80 * W (φ x)) • v‖ := by abel_nf
      _ ≤ ‖G x - f x‖ + ‖(ε / 80 * W (φ x)) • v‖ := by apply norm_add_le
      _ = ‖G x - f x‖ + |ε / 80 * W (φ x)| * ‖v‖ := by rw [←Real.norm_eq_abs, norm_smul]
      _ < ε/2 + ε/2 := by
        gcongr
        · exact hG x hxK
        · simp only [abs_mul, hv, mul_one]
          rw [show ε/2 = (ε/40) * 20 from by ring]
          gcongr
          · rw [abs_of_pos]
            · linarith
            · positivity
          · linarith [abs_W_le_ten (φ x)]
      _ = ε := by ring

end NowhereDifferentiableDense
