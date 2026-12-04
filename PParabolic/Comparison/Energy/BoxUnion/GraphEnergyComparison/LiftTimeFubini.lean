/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.LiftPairing
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.TensorTime
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.TimeIntegrable
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.FubiniSupport
import PParabolic.Equation.Evolution.PositiveDifferenceTestDensity
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet
section
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.timeGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.timeGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
/-- The distributional derivative of the fixed lift gives its weak time
integral on every compact smooth tensor. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_lift_graph_time_fubini {a b : ℝ}
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b) (F : PParabolic.Space n × ℝ → ℝ) (hF : Continuous F)
    (hU : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F (x,t.val))
    (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hdist : ∀ (v : PParabolic.MixedGraph p hD) (θ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (z : PParabolic.MixedGraph p hD) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hz : (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a b) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (θ t.val • z) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ y : PParabolic.Space n × ℝ, F y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (fun z : PParabolic.Space n × ℝ => φ z.1 * θ z.2) y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume) := by
  let ψ : PParabolic.Space n × ℝ → ℝ := fun y => φ y.1 * θ y.2
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := (hφ.comp contDiff_fst).mul (hθ.comp contDiff_snd)
  have hcψ : HasCompactSupport ψ := (hcφ.prod hcθ).of_isClosed_subset (isClosed_tsupport _)
    (PParabolic.Equation.Internal.Evolution.tsupport_mul_tensor_subset_source φ θ)
  have hsψ : tsupport ψ ⊆ univ ×ˢ Ioo a b :=
    (PParabolic.Equation.Internal.Evolution.tsupport_mul_tensor_subset_source φ θ).trans (Set.prod_mono (subset_univ _) hsθ)
  have hi := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_continuous_lift_time_test_integrable D F hF ψ hψ hcψ
  have hzero : ∀ t ∉ Ioo a b, ∀ x, F (x,t)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (x,t) = 0 := by
    intro t ht x
    have hn : (x,t) ∉ tsupport ψ := fun h => ht ((hsψ h).2)
    have hdt : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (x,t) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hn (tsupport_fderiv_apply_subset ℝ (0,1) h)
    rw [hdt,mul_zero]
  have hfub := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_graph_time_fubini_of_support D a b
    (fun y => F y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y) hi hzero
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t z * θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
      apply integral_congr_ae
      filter_upwards with t
      rw [map_smul]
      simp only [smul_eq_mul,mul_comm]
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)*deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hdist z θ hθ hcθ hsθ
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, F (x,t.val)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (x,t.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      rw [PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_lift_graph_pairing p hD U F hU z φ hz (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      rw [PParabolic.Comparison.Internal.Resolutivity.Dirichlet.tensor_test_time_derivative φ θ hφ hθ x t.val]
      change F (x,t.val) * φ x * deriv θ t.val = F (x,t.val) * (φ x * deriv θ t.val)
      ring
    _ = _ := congrArg Neg.neg hfub
end
end Wiener.Resolutivity.Dirichlet
end
