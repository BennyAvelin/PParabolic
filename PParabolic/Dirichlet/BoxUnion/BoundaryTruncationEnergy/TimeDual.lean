/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.DualDistribution
import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
import PParabolic.Equation.Weak.Basic.Adapters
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

/-- Scalar compact-time tests identify a dual profile on the actual time
carrier, with a single almost-everywhere set of functional equality. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dual_time_profiles_ae_eq_of_tests {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : ℝ}
    (f g : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (htest : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, φ t.val * f t v ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, φ t.val * g t v ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :
    f =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] g := by
  classical
  let F : ℝ → StrongDual ℝ V := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f
  let G : ℝ → StrongDual ℝ V := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g
  have hF : IntegrableOn F (Ioo a b) volume := by
    apply memLp_one_iff_integrable.mp
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).1
    have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => F t.val) = f := by
      funext t
      simp only [F, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property]
    rw [he]
    exact memLp_one_iff_integrable.mpr hf
  have hG : IntegrableOn G (Ioo a b) volume := by
    apply memLp_one_iff_integrable.mp
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).1
    have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => G t.val) = g := by
      funext t
      simp only [G, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property]
    rw [he]
    exact memLp_one_iff_integrable.mpr hg
  have hs : ∀ v φ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      (∫ t in Ioo a b, φ t * F t v) = ∫ t in Ioo a b, φ t * G t v := by
    intro v φ hφ hc hsup
    rw [← integral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Ioo,
      ← integral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Ioo]
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, φ t.val * f t v ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
        apply integral_congr_ae
        filter_upwards with t
        simp only [F, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property]
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, φ t.val * g t v ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := htest v φ hφ hc hsup
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with t
        simp only [G, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property]
  have h := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dual_profiles_ae_eq_of_time_tests F G hF hG hs
  have ha := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff).2 h
  filter_upwards [ha] with t ht
  simpa only [F, G, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property] using ht
end Wiener.Resolutivity.Dirichlet
