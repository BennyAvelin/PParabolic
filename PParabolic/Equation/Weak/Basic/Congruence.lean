/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Equation.Weak.Basic.Restriction
import PParabolic.Equation.Weak.RawCoherentAdapters
import PParabolic.Equation.Weak.RawEnergyAdapters
import PParabolic.Regularity.Moser.Cutoff.Measures

/-! Representative invariance for weak solutions on open domains. -/

public section

open Set MeasureTheory
open scoped Topology

namespace PParabolic.IsWeakSolution

/-- A function that agrees pointwise on an open set with a weak solution and
is a.e. strongly measurable for the restricted volume is also a weak solution
on that set. -/
theorem congr_on_open {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {q v : PParabolic.Space n × ℝ → ℝ}
    (hq : PParabolic.IsWeakSolution p U q)
    (hvMeas : AEStronglyMeasurable v (volume.restrict U))
    (heq : ∀ z ∈ U, q z = v z) : PParabolic.IsWeakSolution p U v := by
  rcases hq with ⟨_hqLocal, G, hG, hqEq⟩
  have hGv : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U v G := by
    refine ⟨hG.1, ?_⟩
    intro D hD a b hab hc hs
    have hEqCyl : q =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] v := by
      rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
      apply (ae_restrict_iff' (hD.prod isOpen_Ioo).measurableSet).2
      filter_upwards [] with z hz
      exact heq z (hs (subset_closure hz))
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (hG.2 D hD a b hab hc hs) hEqCyl Filter.EventuallyEq.rfl
  have hLocalV := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hvMeas hGv
  refine ⟨hLocalV.localBochnerSobolev, G, hGv, ?_⟩
  intro φ
  calc
    (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z) =
      ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p q G φ.val z := by
        apply integral_congr_ae
        apply (ae_restrict_iff' hU.measurableSet).2
        filter_upwards [] with z hz
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
        rw [← heq z hz]
    _ = 0 := hqEq φ

end PParabolic.IsWeakSolution
