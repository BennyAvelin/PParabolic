/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContactFluxAndProductTests
import PParabolic.Equation.Weak.PrimitiveDifference.Constant
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
open Wiener.Comparison Wiener.LocalEnergy.Weak
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_product_test_from_riesz_representation_open {n : ℕ}
    (p : PParabolic.Exponent) (D0 : Set (PParabolic.Space n)) (b : ℝ) (P : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (μ : Measure ((D0 ×ˢ Set.Ioi b))) [IsLocallyFiniteMeasure μ]
    (hRiesz : ∀ φ : PParabolic.Analysis.smoothTestSubmodule ((D0 ×ˢ Set.Ioi b)),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict ((D0 ×ˢ Set.Ioi b))) ∧
      (∫ z in (D0 ×ˢ Set.Ioi b), PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
        ∫ z : (D0 ×ˢ Set.Ioi b), φ.val z.val ∂μ)
    (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ D0)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Set.Ioi b)
    (hPint : Integrable (fun z => P z * (η z.1 * deriv θ z.2))
      (volume.restrict ((D0 ×ˢ Set.Ioi b)))) :
    Integrable (fun z : (D0 ×ˢ Set.Ioi b) => η z.val.1 * θ z.val.2) μ ∧
    Integrable (fun z => θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1))
      (volume.restrict ((D0 ×ˢ Set.Ioi b))) ∧
    (∫ z : (D0 ×ˢ Set.Ioi b), η z.val.1 * θ z.val.2 ∂μ) =
      -(∫ z in (D0 ×ˢ Set.Ioi b), P z * (η z.1 * deriv θ z.2)) +
      ∫ z in (D0 ×ˢ Set.Ioi b),
        θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
  let U : Set (PParabolic.Space n × ℝ) := (D0 ×ˢ Set.Ioi b)
  let test : PParabolic.Analysis.smoothTestSubmodule U :=
    ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hη hθ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcη hcθ,
      fun z hz => by
        rcases (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hz) with ⟨hx,ht⟩
        exact ⟨hsη hx, hsθ ht⟩⟩
  have hf (z : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G test.val z =
      -P z * (η z.1 * deriv θ z.2) +
        θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
    change PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ) z = _
    unfold PParabolic.Equation.LocalEnergy.Weak.weakIntegrand
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hη hθ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hη hθ, inner_smul_right]
  have hi : Integrable (fun z : U => η z.val.1 * θ z.val.2) μ := by
    exact PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ test
  have hw : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G test.val) (volume.restrict U) := (hRiesz test).1
  have hflux : Integrable (fun z => θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1))
      (volume.restrict U) := by
    apply (hw.add hPint).congr
    filter_upwards with z
    change PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G test.val z + P z * (η z.1 * deriv θ z.2) = _
    rw [hf]
    ring
  refine ⟨hi,hflux,?_⟩
  calc
    (∫ z : U, η z.val.1 * θ z.val.2 ∂μ) = ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G test.val z := (hRiesz test).2.symm
    _ = ∫ z in U, (-P z * (η z.1 * deriv θ z.2) + θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hf
    _ = -(∫ z in U, P z * (η z.1 * deriv θ z.2)) + ∫ z in U, θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := by
      simpa only [Pi.add_apply, Pi.neg_apply, neg_mul, integral_neg] using
        (integral_add hPint.neg hflux)


/-- Bounded source potentials give the product time-test integrability. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_time_test_integrable_open {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (P : PParabolic.Space n × ℝ → ℝ) (A : ℝ)
    (hPmeas : AEStronglyMeasurable P (volume.restrict U))
    (hPbound : ∀ᵐ z ∂volume.restrict U, ‖P z‖ ≤ A)
    (η : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ) :
    Integrable (fun z => P z * (η z.1 * deriv θ z.2)) (volume.restrict U) := by
  let q : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hη hθ
  have hq1 : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have hcq : HasCompactSupport q := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcη hcθ
  have htest := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative hq1 hcq (Set.univ : Set (PParabolic.Space n))
  have htest' : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) volume := by
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using htest
  have hmul := htest'.restrict.bdd_mul hPmeas hPbound
  apply hmul.congr
  filter_upwards with z
  rw [show q = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ from rfl,
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hη hθ]

end Wiener.Necessity
end
