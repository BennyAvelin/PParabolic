/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.JointTimeLimit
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

/-- An a.e. strongly measurable joint field belongs to Lp when its sections
are those of an identified Bochner Lp path. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_joint_memLp_of_time_sections {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → E) (hvm : AEStronglyMeasurable v (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b))
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → Lp E r (PParabolic.FunctionSpaces.spatialMeasure D)) (hw : MemLp w r (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w t) :
    MemLp v r (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := by
  obtain ⟨e,_he,hrev⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D a b (E := E) r hrt
  let S : Lp E r (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := e.symm (hw.toLp w)
  let V := hvm.mk v
  have hvV : v =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b] V := hvm.ae_eq_mk
  have hVsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w t := by
    have hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hvV)
    filter_upwards [hrep,hsec] with t he hs
    exact he.symm.trans hs
  have hSsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (w t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => S (x,t) := by
    filter_upwards [hrev (hw.toLp w),hw.coeFn_toLp] with t ht hw'
    rw [hw'] at ht
    exact ht
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hmeas : MeasurableSet {z | V z = S z} :=
    measurableSet_eq_fun hvm.stronglyMeasurable_mk.measurable (Lp.stronglyMeasurable S).measurable
  have hEq : V =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b] S := by
    apply (Measure.ae_prod_iff_ae_ae hmeas).2
    apply (Measure.ae_ae_comm hmeas).2
    filter_upwards [hVsec,hSsec] with t hv' hs'
    exact hv'.trans hs'
  exact (Lp.memLp S).ae_eq (hvV.trans hEq).symm
end Wiener.Resolutivity.Dirichlet
end
