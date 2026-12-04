/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Lower.RawOrder
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! Passing proved closed-time L2 slice bounds to the literal canonical lower limit.
This is an order helper; the singular energy lower estimate is a separate theorem. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular.Lower

/-- Actual path slice bounds on an open time neighborhood suffice for canonical
pointwise bounds. The raw field need only share the path at almost every time. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf_of_path_slices {n : ℕ}
    (D U : Set (PParabolic.Space n)) (hU : IsOpen U) (hUD : U ⊆ D)
    (b T a c : ℝ) (hba : b ≤ a) (hcT : c ≤ T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (V : PParabolic.Space n × ℝ → ℝ)
    (hV : AEStronglyMeasurable V (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hVP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (P.interior t : PParabolic.Space n → ℝ))
    (f : ℝ → ℝ) (hf : Continuous f)
    (hbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      t.val ∈ Ioo a c → ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, f t.val ≤ P t x)
    (z : PParabolic.spaceTimeCylinder D b T) (hz : z.val ∈ PParabolic.spaceTimeCylinder U a c) :
    (f z.val.2 : EReal) ≤ PParabolic.essLiminf (PParabolic.spaceTimeCylinder D b T) V z := by
  have htimeSub : Ioo a c ⊆ Ioo b T := fun _ ht =>
    ⟨hba.trans_lt ht.1,ht.2.trans_le hcT⟩
  have hreal : ∀ᵐ t ∂volume.restrict (Ioo b T), ∀ ht : t ∈ Ioo b T,
      (fun x => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (P.interior ⟨t,ht⟩ : PParabolic.Space n → ℝ) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hVP] with t ht
    intro ht'
    exact ht
  have hlocal : ∀ᵐ t ∂volume.restrict (Ioo a c), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
      f t ≤ V (x,t) := by
    have hshare := ae_restrict_of_ae_restrict_of_subset htimeSub hreal
    filter_upwards [hshare, ae_restrict_mem measurableSet_Ioo] with t ht hta
    let τ : PParabolic.FunctionSpaces.Evolution.Time b T := ⟨t,htimeSub hta⟩
    have hmatch : (fun x => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        (P.interior τ : PParabolic.Space n → ℝ) :=
      ae_restrict_of_ae_restrict_of_subset hUD (ht τ.property)
    have hlower := hbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) hta
    filter_upwards [hmatch,hlower] with x hx hl
    exact hx.symm ▸ hl
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
    Measure.prod_mono (Measure.restrict_mono hUD le_rfl)
      (Measure.restrict_mono htimeSub le_rfl)
  exact PParabolic.Regularity.LocalEnergy.Singular.Lower.continuous_time_lower_le_essLiminf (PParabolic.spaceTimeCylinder D b T) U hU a c V f hf
    (hV.mono_measure hmeasure) hlocal z hz

end Wiener.LocalEnergy.Singular.Lower
