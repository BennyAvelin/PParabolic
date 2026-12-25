/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.ProductGradientLimit
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The norm of a jointly represented field is the Bochner norm of its
identified spatial sections, with no change of source representatives. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_joint_time_eLpNorm_eq {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → E) (hv : MemLp v r (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b))
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → Lp E r (PParabolic.FunctionSpaces.spatialMeasure D)) (hw : MemLp w r (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w t) :
    eLpNorm w r (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = eLpNorm v r (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := by
  obtain ⟨e,he,_⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D a b (E := E) r hrt
  have hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (hv.toLp v) (x,t) = v (x,t) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hv.coeFn_toLp)
  have hEq : e (hv.toLp v) = hw.toLp w := by
    apply Lp.ext
    filter_upwards [he (hv.toLp v), hw.coeFn_toLp, hsec, hrep] with t ht hw' hv' hrep'
    rw [hw']
    apply Lp.ext
    filter_upwards [ht,hv',hrep'] with x hx hx' hrepr
    exact hx.trans (hrepr.trans hx')
  have hn := e.norm_map (hv.toLp v)
  rw [hEq] at hn
  rw [Lp.norm_toLp, Lp.norm_toLp] at hn
  exact (ENNReal.toReal_eq_toReal_iff' hw.eLpNorm_ne_top hv.eLpNorm_ne_top).mp hn
end Wiener.Resolutivity.Dirichlet
end
