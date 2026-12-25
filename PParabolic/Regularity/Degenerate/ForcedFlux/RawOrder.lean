/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RawReplacement
public import PParabolic.Equation.Weak.Trace.LocalPath
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open Evolution

/-- Transfer the original order and bound to the SAME two actual raw fields;
no continuous replacement representative or positive bound is assumed. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.raw_forced_difference_order {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) {b T : ℝ}
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (A V : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hA : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A Gu)
    (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V Gv)
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t))
    (hb : ∃ H : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → |U y| ≤ H)
    (hv : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ V (y.1,y.2.val) ∧ V (y.1,y.2.val) ≤ U y) :
    ∃ H : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ V y ∧ V y ≤ A y ∧ A y-V y ≤ H := by
  obtain ⟨H,hH⟩ := hb
  have ha := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hA.value_memLp).aestronglyMeasurable
  have hvstrong := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hV.value_memLp).aestronglyMeasurable
  have hvs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hv
  have hsection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      V (x,t.val) ≤ A (x,t.val) ∧ A (x,t.val)-V (x,t.val) ≤ H := by
    filter_upwards [hs,hvs] with t ht hvt
    filter_upwards [ht,hvt,ae_restrict_mem ho.measurableSet] with x hx hvx hxD
    rw [hx]
    exact ⟨hvx.2,by linarith [hvx.1,(le_abs_self (U (x,t))).trans (hH (x,t) hxD)]⟩
  have hlo := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => V (y.1,y.2.val)) (fun y => A (y.1,y.2.val)) hvstrong ha
    (hsection.mono fun _ h => h.mono fun _ k => k.1)
  have hup := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => A (y.1,y.2.val)-V (y.1,y.2.val)) (fun _ => H) (ha.sub hvstrong) aestronglyMeasurable_const
    (hsection.mono fun _ h => h.mono fun _ k => k.2)
  refine ⟨H,PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp ?_⟩
  filter_upwards [hv,hlo,hup] with y hy hloy hupy
  exact ⟨hy.1,hloy,hupy⟩
end Wiener.Necessity
