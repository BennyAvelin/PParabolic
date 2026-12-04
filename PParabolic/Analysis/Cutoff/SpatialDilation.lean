/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
import PParabolic.Equation.Scaling.Geometry
import PParabolic.Analysis.SmoothCompactCutoff
import Batteries.Tactic.GeneralizeProofs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Fixed smooth spatial cutoffs and their dilations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace PParabolic.Analysis.Internal

/-- The fixed smooth cutoff on the unit Euclidean ball. -/
noncomputable def unitBallCutoff (n : ℕ) : PParabolic.Space n → ℝ :=
  Classical.choose (show
    ∃ χ : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ PParabolic.euclideanBall (n := n) 2 ∧
      (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ x, PParabolic.spatialLength x ≤ 1 → χ x = 1) from by
    let e := PParabolic.HilbertVec.continuousLinearEquivVec n
    let K : Set (PParabolic.Space n) := e '' Metric.closedBall (0 : PParabolic.HilbertVec n) 1
    have hKcompact : IsCompact K := by
      exact (isCompact_closedBall (0 : PParabolic.HilbertVec n) 1).image e.continuous
    have hKball : K ⊆ PParabolic.euclideanBall (n := n) 2 := by
      rintro x ⟨y, hy, rfl⟩
      have hy' : ‖y‖ ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hy
      have hlen : PParabolic.spatialLength (e y) = ‖y‖ := by
        change PParabolic.spatialLength (PParabolic.HilbertVec.toVec y) = ‖y‖
        rw [PParabolic.Analysis.spatialLength_eq_norm,
          PParabolic.HilbertVec.ofVec_toVec]
      change PParabolic.spatialLength (e y) < 2
      rw [hlen]
      linarith
    obtain ⟨χ, hχd, hχc, hχs, hχ01, hχone⟩ :=
      PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hKcompact
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) 2) hKball
    refine ⟨χ, hχd, hχc, hχs, hχ01, ?_⟩
    intro x hx
    have hxK : x ∈ K := by
      refine ⟨PParabolic.HilbertVec.ofVec x, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, ← PParabolic.Analysis.spatialLength_eq_norm]
        exact hx
      · change PParabolic.HilbertVec.toVec (PParabolic.HilbertVec.ofVec x) = x
        exact PParabolic.HilbertVec.toVec_ofVec x
    · exact hχone.self_of_nhdsSet x hxK)

/-- The radius-`r` cutoff is the fixed unit cutoff composed with centered dilation by `r⁻¹`. -/
noncomputable def scaledBallCutoff {n : ℕ} (r : ℝ)
    (x : PParabolic.Space n) : ℝ := unitBallCutoff n (r⁻¹ • x)

/-- The fixed unit cutoff has compact support in `B₂` and equals one on `B̄₁`. -/
theorem unit_ball_cutoff_spec (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (unitBallCutoff n) ∧
    HasCompactSupport (unitBallCutoff n) ∧
    tsupport (unitBallCutoff n) ⊆ PParabolic.euclideanBall (n := n) 2 ∧
    (∀ x, unitBallCutoff n x ∈ Icc 0 1) ∧
    (∀ x, PParabolic.spatialLength x ≤ 1 → unitBallCutoff n x = 1) := by
  unfold unitBallCutoff
  generalize_proofs h
  exact Classical.choose_spec h

private theorem scaled_gradient_chain_rule {n : ℕ} (r : ℝ)
    (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient
        (scaledBallCutoff (n := n) r) x =
      r⁻¹ • PParabolic.FunctionSpaces.smoothSpatialGradient
        (unitBallCutoff n) (r⁻¹ • x) := by
  let χ := unitBallCutoff n
  let f : PParabolic.Space n → PParabolic.Space n := fun y => r⁻¹ • y
  have hlin : HasFDerivAt f (r⁻¹ • ContinuousLinearMap.id ℝ (PParabolic.Space n)) x := by
    change HasFDerivAt (fun y : PParabolic.Space n => r⁻¹ • y)
      (r⁻¹ • ContinuousLinearMap.id ℝ (PParabolic.Space n)) x
    exact (hasFDerivAt_id (𝕜 := ℝ) x).const_smul r⁻¹
  have hderiv : fderiv ℝ (χ ∘ f) x =
      (fderiv ℝ χ (f x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ (PParabolic.Space n)) :=
    ((unit_ball_cutoff_spec n).1.differentiable (by simp) (f x)
      |>.hasFDerivAt.comp x hlin).fderiv
  have hcoord :
      (fun i : Fin n => fderiv ℝ (χ ∘ f) x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        r⁻¹ • (fun i : Fin n =>
          fderiv ℝ χ (f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    funext i
    rw [hderiv]
    change fderiv ℝ χ (f x)
      ((r⁻¹ • ContinuousLinearMap.id ℝ (PParabolic.Space n))
        (PParabolic.FunctionSpaces.Internal.basisVec i)) = _
    change fderiv ℝ χ (f x) (r⁻¹ • PParabolic.FunctionSpaces.Internal.basisVec i) =
      r⁻¹ * fderiv ℝ χ (f x) (PParabolic.FunctionSpaces.Internal.basisVec i)
    rw [map_smul, smul_eq_mul]
  change PParabolic.FunctionSpaces.smoothSpatialGradient (χ ∘ f) x = _
  rw [PParabolic.FunctionSpaces.smoothSpatialGradient,
    PParabolic.FunctionSpaces.smoothSpatialGradient, hcoord]
  apply PiLp.ext
  intro i
  rfl

private theorem exists_cutoff_gradient_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : PParabolic.Space n,
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient (unitBallCutoff n) x‖ ≤ C := by
  have hχ1 : ContDiff ℝ 1 (unitBallCutoff n) := by
    exact (unit_ball_cutoff_spec n).1.of_le (by norm_num)
  obtain ⟨C, hC⟩ :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      hχ1).norm.bddAbove_range_of_hasCompactSupport
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient
        (unit_ball_cutoff_spec n).2.1).norm
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (mem_range_self (0 : PParabolic.Space n)))
  exact ⟨C, hC0, fun x => hC (mem_range_self x)⟩

/-- A smooth compact cutoff on each spatial ball, with its dilation gradient
formula and bound; see (manuscript, `sec:g-rough-sec`). -/
theorem scaled_ball_cutoff_spec {n : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 0 < r →
      ContDiff ℝ (⊤ : ℕ∞) (scaledBallCutoff (n := n) r) ∧
      HasCompactSupport (scaledBallCutoff (n := n) r) ∧
      tsupport (scaledBallCutoff (n := n) r) ⊆ PParabolic.euclideanBall (n := n) (2 * r) ∧
      (∀ x, scaledBallCutoff (n := n) r x ∈ Icc 0 1) ∧
      (∀ x, PParabolic.spatialLength x ≤ r → scaledBallCutoff (n := n) r x = 1) ∧
      (∀ x, PParabolic.FunctionSpaces.smoothSpatialGradient (scaledBallCutoff (n := n) r) x =
        r⁻¹ • PParabolic.FunctionSpaces.smoothSpatialGradient (unitBallCutoff n) (r⁻¹ • x)) ∧
      (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (scaledBallCutoff (n := n) r) x‖ ≤ C / r) := by
  obtain ⟨C, hC0, hC⟩ := exists_cutoff_gradient_bound n
  refine ⟨C, hC0, fun r hr => ?_⟩
  have hspec := unit_ball_cutoff_spec n
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph
    (0 : PParabolic.Space n) hr
  have he_symm : e.symm = fun x : PParabolic.Space n => r⁻¹ • x := by
    funext x
    rw [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph_symm_apply]
    simp only [sub_zero]
  have hcomp : scaledBallCutoff (n := n) r = unitBallCutoff n ∘ e.symm := by
    funext x
    change unitBallCutoff n (r⁻¹ • x) = unitBallCutoff n (e.symm x)
    rw [he_symm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcomp]
    rw [he_symm]
    exact hspec.1.comp (by fun_prop)
  · rw [hcomp]
    exact hspec.2.1.comp_homeomorph e.symm
  · rw [hcomp, tsupport_comp_eq_preimage]
    intro x hx
    have hx' : e.symm x ∈ tsupport (unitBallCutoff n) := hx
    have hball := hspec.2.2.1 hx'
    have hsymm : e.symm x = r⁻¹ • x := by exact congrFun he_symm x
    rw [hsymm] at hball
    change PParabolic.spatialLength (r⁻¹ • x) < 2 at hball
    rw [PParabolic.Analysis.spatialLength_smul] at hball
    rw [abs_of_pos (inv_pos.mpr hr)] at hball
    change PParabolic.spatialLength x < 2 * r
    have hm := mul_lt_mul_of_pos_left hball hr
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at hm
    simpa only [mul_comm] using hm
  · intro x
    exact hspec.2.2.2.1 (r⁻¹ • x)
  · intro x hx
    change unitBallCutoff n (r⁻¹ • x) = 1
    apply hspec.2.2.2.2 (r⁻¹ • x)
    rw [PParabolic.Analysis.spatialLength_smul, abs_of_pos (inv_pos.mpr hr), mul_comm,
      ← div_eq_mul_inv]
    apply (div_le_iff₀ hr).2
    simpa only [one_mul] using hx
  · intro x
    exact scaled_gradient_chain_rule r x
  · intro x
    rw [scaled_gradient_chain_rule r x, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), div_eq_mul_inv]
    calc
      r⁻¹ * ‖PParabolic.FunctionSpaces.smoothSpatialGradient (unitBallCutoff n) (r⁻¹ • x)‖ ≤
          r⁻¹ * C := mul_le_mul_of_nonneg_left (hC (r⁻¹ • x)) (inv_pos.mpr hr).le
      _ = C / r := by rw [div_eq_mul_inv, mul_comm]

end PParabolic.Analysis.Internal
