/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceWeak
import PParabolic.Equation.Weak.JointTest
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Operator.FluxLpContinuity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Filter Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Fubini for the original weak tensor equation, retaining the original
solution and its identified gradient on the actual time carrier. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_original_tensor_equation_iterated {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) u)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) u G)
    (hGp : MemLp G p.q (volume.restrict (PParabolic.spaceTimeCylinder D a b)))
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a b), |u z| ≤ M)
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D) (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo a b) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, θ t.val * (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
      (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, deriv θ t.val * (∫ x, u (x,t.val) * ψ x
      ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = 0 := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  have hμ : μ = volume.restrict (PParabolic.spaceTimeCylinder D a b) := by
    rw [show μ = (volume.restrict D).prod (volume.restrict (Ioo a b)) from rfl,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b)))
    infer_instance
  let φ := PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest ψ θ
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := PParabolic.Equation.Internal.LocalEnergy.Weak.contDiff_tensorTest hψ hθ
  have hcφ : HasCompactSupport φ := PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_tensorTest hcψ hcθ
  have hu2 : MemLp u 2 μ := by
    apply MemLp.of_bound (C := |M|)
    · rw [hμ]
      exact hu.1.1
    · have hm : ∀ᵐ z ∂μ, |u z| ≤ M := by rw [hμ]; exact hM
      filter_upwards [hm] with z hz
      rw [Real.norm_eq_abs]
      exact hz.trans (le_abs_self M)
  have hGp' : MemLp G p.q μ := by rw [hμ]; exact hGp
  have huST : MemLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => u (z.1,z.2.val)) 2
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2 hu2
  have hGST : MemLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => G (z.1,z.2.val)) p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2 hGp'
  have hdt : MemLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (z.1,z.2.val)) 2
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2
        (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hφ hcφ 2 μ)
  have hgrad : MemLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (z.1,z.2.val)) p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2
        (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hφ hcφ p.q μ)
  let A : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun z =>
    inner ℝ (PParabolic.Equation.pFlux p (G (z.1,z.2.val))) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (z.1,z.2.val))
  let B : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun z => u (z.1,z.2.val) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (z.1,z.2.val)
  have hAi : Integrable A (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hGST) hgrad
  have hBi : Integrable B (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := huST.integrable_mul hdt
  have heq : (∫ z, A z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) - ∫ z, B z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b = 0 := by
    rw [← integral_sub hAi hBi]
    have hweak := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_original_gradient_tensor_equation p hD u G hu hG ψ hψ hcψ hsψ θ hθ hcθ hsθ
    rw [← hμ] at hweak
    calc
      _ = ∫ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b,
          (-u (z.1,z.2.val) * (ψ z.1 * deriv θ z.2.val) +
            θ z.2.val * inner ℝ (PParabolic.Equation.pFlux p (G (z.1,z.2.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ z.1))
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b := by
        apply integral_congr_ae
        filter_upwards with z
        simp only [A,B,φ,PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest (hψ.of_le (by simp)) (hθ.of_le (by simp)),
          PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest (hψ.of_le (by simp)) (hθ.of_le (by simp)),inner_smul_right]
        ring
      _ = ∫ y, -u y * (ψ y.1 * deriv θ y.2) +
          θ y.2 * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ y.1) ∂μ :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D a b (fun y => -u y * (ψ y.1 * deriv θ y.2) +
          θ y.2 * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ y.1))
      _ = 0 := hweak
  change (∫ z, A z ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) -
    (∫ z, B z ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) = 0 at heq
  rw [integral_prod_symm A hAi, integral_prod_symm B hBi] at heq
  have hAeq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, θ t.val * (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
      (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, A (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards with t
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [A,φ,PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest (hψ.of_le (by simp)) (hθ.of_le (by simp)),inner_smul_right]
  have hBeq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, deriv θ t.val * (∫ x, u (x,t.val) * ψ x
      ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, B (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards with t
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [B,φ,PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest (hψ.of_le (by simp)) (hθ.of_le (by simp))]
    ring
  rw [hAeq,hBeq]
  exact heq
end Wiener.Resolutivity.Dirichlet
