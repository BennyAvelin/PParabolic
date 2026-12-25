/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Calculus.Scalar
public import PParabolic.Equation.Weak.Basic.Restriction
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
public import PParabolic.Regularity.Caccioppoli.Integrability
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! Separate integrability of entropy diffusion and cutoff-error densities. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace Wiener.LocalEnergy.Entropy.Estimate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The principal entropy diffusion is integrable from the original physical
Lp gradient and the globally proved curvature bound; no signed-sum argument is
used to infer integrability. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integrable_entropy_principal {n : ℕ} (p : PParabolic.Exponent)
    {e : ℝ} (he : 0 ≤ e) {u q : X → ℝ} {G : X → PParabolic.HilbertVec n}
    (hu : AEStronglyMeasurable u μ) (hG : MemLp G p.q μ)
    (hq : AEStronglyMeasurable q μ) (hq1 : ∀ᵐ x ∂μ, |q x| ≤ 1) :
    Integrable (fun x => PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e (u x) * ‖G x‖ ^ p.val * q x) μ := by
  have hcu := (PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_curvature e).comp_aestronglyMeasurable hu
  have hcb : ∀ᵐ x ∂μ, ‖PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e (u x)‖ ≤ e :=
    ae_of_all μ (fun x => PParabolic.Regularity.Internal.LocalEnergy.Entropy.abs_curvature_le he (u x))
  have hi := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.integrable_norm_rpow_weighted p hG hcu hcb
  have h := hi.mul_bdd hq hq1
  apply h.congr
  filter_upwards with x
  change ‖G x‖ ^ p.val * PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e (u x) * q x =
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e (u x) * ‖G x‖ ^ p.val * q x
  rw [mul_comm (‖G x‖ ^ p.val) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e (u x))]

/-- The cross term has its own genuine Holder integrability. Nonnegative
states give the actual slope bound1, and a bounded compact-cutoff gradient has
finite Lp on the selected finite interior cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integrable_entropy_cross [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent)
    {e : ℝ} (he : 0 ≤ e) {u : X → ℝ} {G d : X → PParabolic.HilbertVec n}
    (hu : AEStronglyMeasurable u μ) (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hG : MemLp G p.q μ) (hd : AEStronglyMeasurable d μ)
    {K : ℝ} (hdb : ∀ᵐ x ∂μ, ‖d x‖ ≤ K) :
    Integrable (fun x => PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e (u x) * inner ℝ (PParabolic.Equation.pFlux p (G x)) (d x)) μ := by
  have hdp : MemLp d p.q μ := MemLp.of_bound hd K hdb
  have hi := PParabolic.Equation.Internal.integrable_pFlux_inner p hG hdp
  apply hi.bdd_mul ((PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_slope e).comp_aestronglyMeasurable hu)
  filter_upwards [hu0] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_nonneg he hx)]
  exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_le_one hx

/-- The literal raw-local source data produce both separate space-time
integrabilities on every chosen interior window. Neither energy density is a
new field or supplied hypothesis of the local weak solution. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integrable_entropy_densities_of_local {n : ℕ} {p : PParabolic.Exponent}
    {D U : Set (PParabolic.Space n)} {b T a c : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T V G)
    (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    (hba : b < a) (hac : a < c) (hcT : c < T)
    {e : ℝ} (he : 0 ≤ e)
    (hnonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hφ01 : ∀ x, φ x ∈ Icc 0 1) :
    Integrable (fun y => PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e (V y) * ‖G y‖ ^ p.val * φ y.1)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ∧
    Integrable (fun y => PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e (V y) * inner ℝ (PParabolic.Equation.pFlux p (G y))
      (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) := by
  have hE := h.localEnergy U hU hcU hUD a c hba hac hcT
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr (hcU.isBounded.subset subset_closure).measure_lt_top.ne
  have : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict U).prod (volume.restrict (Ioo a c))))
  have hV0 := ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
    (fun _ ht => ⟨hba.trans ht.1, ht.2.trans hcT⟩)) hnonneg
  obtain ⟨K, hK⟩ := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient hφ).norm.bddAbove_range_of_hasCompactSupport (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcφ).norm
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integrable_entropy_principal p he hE.value_memLp.aestronglyMeasurable hE.gradient_memLp
    (hφ.continuous.comp continuous_fst).aestronglyMeasurable ?_,
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integrable_entropy_cross p he hE.value_memLp.aestronglyMeasurable hV0 hE.gradient_memLp (K := K)
      ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient hφ).comp continuous_fst).aestronglyMeasurable ?_⟩
  · filter_upwards with y
    rw [abs_of_nonneg (hφ01 y.1).1]
    exact (hφ01 y.1).2
  · exact ae_of_all _ (fun y => hK (mem_range_self y.1))

end Wiener.LocalEnergy.Entropy.Estimate
