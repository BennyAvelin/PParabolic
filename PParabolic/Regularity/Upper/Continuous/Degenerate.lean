/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Continuous.Degenerate.Exhaustion
import PParabolic.Regularity.Upper.Physical.Degenerate
import PParabolic.Regularity.LocalEnergy.Weak.Continuous.CompactCylinder
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Continuous
end Wiener.LocalEnergy.Upper.Continuous
namespace Wiener.LocalEnergy.Upper.Continuous.Degenerate
end Wiener.LocalEnergy.Upper.Continuous.Degenerate


/-! Continuous local upper bounds for nonnegative weak solutions on the open
physical cylinder. The mass may be infinite; no global boundedness or uniform
L¹ hypothesis is imposed. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Upper.Continuous.Degenerate
/-- For a nonnegative local weak solution continuous on the open cylinder, the
local upper bound holds even when the outer spatial average is infinite. The
constant depends only on `n` and `p`; the average and time supremum are
ENNReal-valued. -/
private theorem exists_extended_upper_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x0 : PParabolic.Space n) (t0 R T : ℝ), 0 < R → 0 < T →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R))
        t0 (t0+T) u g →
      ContinuousOn u (PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R)) t0 (t0+T)) →
      (∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R)) t0 (t0+T), 0 ≤ u y) →
      ∀ τ : ℝ, 0 < τ → τ ≤ T →
      ∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) (t0+τ/2) (t0+τ),
      ENNReal.ofReal (u y) ≤
        ENNReal.ofReal (C * (R^p.val/τ)^(1/(p.val-2))) +
        ENNReal.ofReal (C*τ/R^p.val) *
          PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.maximalAverage x0 (2*R) t0 (t0+τ) u ^ (p.val-1) := by
  obtain ⟨C0,hC0,hphysical⟩ := PParabolic.IsWeakSubsolution.localUpperBound_degenerate n hn p hp
  let C := C0 * ((2:ℝ)^(1/(p.val-2)) + (2:ℝ)^p.val * ((2:ℝ)^n)^(p.val-1))
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x0 t0 R T hR hT u g H hu hu0 τ hτ hτT y hy
  have hq : 0 < p.val-1 := sub_pos.mpr p.one_lt
  have hRpow : 0 < R^p.val := Real.rpow_pos_of_pos hR _
  by_cases hA : PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.maximalAverage x0 (2*R) t0 (t0+τ) u = ⊤
  · rw [hA, ENNReal.top_rpow_of_pos hq,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (div_pos (mul_pos hC hτ) hRpow)).ne',
      add_top]
    exact le_top
  · obtain ⟨r,a,c,hr,hrR,hRr,ha,hac,hc,hd,hdτ,hyr⟩ :=
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.compact_receiver_parameters x0 t0 hR hτ hy
    have hcl : closure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r)) ⊆
        PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R) :=
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.closure_physicalBall_subset x0 (mul_lt_mul_of_pos_left hrR (by norm_num))
    have hcompact : IsCompact (closure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r))) :=
      PParabolic.Regularity.Internal.LocalEnergy.Power.isCompact_closure_spatialLength_ball x0 (2*r)
    have hcompact_source : closure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r)) ×ˢ Icc a c ⊆
        PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R)) t0 (t0+T) := by
      intro z hz
      exact ⟨hcl hz.1, ha.trans_le hz.2.1,
        hz.2.2.trans_lt (hc.trans_le (add_le_add le_rfl hτT))⟩
    have huc := hu.mono hcompact_source
    obtain ⟨M,hM0,hM⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bound_compact_cylinder hcompact huc
    have hsmall_source : PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r)) a c ⊆
        PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R)) t0 (t0+T) := by
      intro z hz
      exact hcompact_source ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
    have hrange : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r)) a c,
        0 ≤ u z ∧ u z ≤ M := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem
        ((PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 (2*r)).prod isOpen_Ioo).measurableSet] with z hz
      exact ⟨hu0 z (hsmall_source hz),
        (le_abs_self (u z)).trans (hM z ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩)⟩
    have Hsmall := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.restrict (h := H) (subset_closure.trans hcl) ha.le
      (hc.le.trans (add_le_add le_rfl hτT)))
    have hphys := hphysical x0 a r (c-a) (c-a) hr (sub_pos.mpr hac) le_rfl
      u g (by simpa only [add_sub_cancel] using (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.toSubsolution (h := Hsmall))) M
      (by simpa only [add_sub_cancel] using hrange)
    have hmass := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.compact_maximalAverage_le x0 hr hrR.le hRr hac
      (fun t ht => ⟨ha.trans ht.1,ht.2.trans hc⟩) u
      (fun t ht x hx => hu0 (x,t) (hsmall_source ⟨hx,ht⟩))
      (fun t ht => (PParabolic.Regularity.Internal.LocalEnergy.Weak.integrable_slice_compact_cylinder hcompact huc
        ⟨ht.1.le,ht.2.le⟩).aestronglyMeasurable) hA
    rw [add_sub_cancel] at hphys
    have hrecvsource : PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r) (a+(c-a)/2) c ⊆
        PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r)) a c := by
      intro z hz
      refine ⟨(show PParabolic.spatialLength (z.1-x0) < r from hz.1).trans_le (by linarith only [hr]), ?_, hz.2.2⟩
      exact (lt_add_of_pos_right a (half_pos (sub_pos.mpr hac))).trans hz.2.1
    have hrecvm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r) (a+(c-a)/2) c ≤
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r)) a c := by
      apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
      · intro x hx
        exact (show PParabolic.spatialLength (x-x0) < r from hx).trans_le (by linarith only [hr])
      · intro t ht
        exact ⟨(lt_add_of_pos_right a (half_pos (sub_pos.mpr hac))).trans ht.1,ht.2⟩
    have hrecv : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r) (a+(c-a)/2) c,
        0 ≤ u z ∧ u z ≤ M := ae_mono hrecvm hrange
    have hrecvbound := hrecv.mono (fun _ hz => hz.2)
    have hrecvae := (ae_le_essSup (isBoundedUnder_of_eventually_le hrecvbound)).mono
      (fun _ hz => hz.trans hphys)
    have hyc : y ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r) (a+(c-a)/2) c := by
      simpa only [add_sub_cancel] using hyr
    have hpoint := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.pointwise_le_of_ae (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 r)
      (hu.mono (hrecvsource.trans hsmall_source)) hrecvae y hyc
    have hfull := hpoint.trans (PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.compact_estimate_le n hp hC0 hr hrR.le hRr hτ hd hdτ
      hmass.1 hmass.2 ENNReal.toReal_nonneg)
    exact PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.extended_bound_of_real (mul_nonneg hC.le (Real.rpow_nonneg (div_pos hRpow hτ).le _))
      (div_pos (mul_pos hC hτ) hRpow).le hq.le hA hfull


/-- For a nonnegative continuous local weak solution, finiteness of the maximal
spatial average gives the corresponding real-valued upper estimate. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.exists_finite_upper_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x0 : PParabolic.Space n) (t0 R T : ℝ), 0 < R → 0 < T →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R))
        t0 (t0+T) u g →
      ContinuousOn u (PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R)) t0 (t0+T)) →
      (∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R)) t0 (t0+T), 0 ≤ u y) →
      ∀ τ : ℝ, 0 < τ → τ ≤ T →
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.maximalAverage x0 (2*R) t0 (t0+τ) u ≠ ⊤ →
      ∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) (t0+τ/2) (t0+τ),
      u y ≤ C * (R^p.val/τ)^(1/(p.val-2)) +
        (C*τ/R^p.val) * (PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.maximalAverage x0 (2*R) t0 (t0+τ) u).toReal ^ (p.val-1) := by
  obtain ⟨C,hC,hmain⟩ := Wiener.LocalEnergy.Upper.Continuous.Degenerate.exists_extended_upper_constant n hn p hp
  refine ⟨C,hC,?_⟩
  intro x0 t0 R T hR hT u g H hu hu0 τ hτ hτT hA y hy
  exact PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.real_bound_of_extended
    (mul_nonneg hC.le (Real.rpow_nonneg (div_pos (Real.rpow_pos_of_pos hR _) hτ).le _))
    (div_pos (mul_pos hC hτ) (Real.rpow_pos_of_pos hR _)).le
    (sub_pos.mpr p.one_lt).le hA (hmain x0 t0 R T hR hT u g H hu hu0 τ hτ hτT y hy)

end Wiener.LocalEnergy.Upper.Continuous.Degenerate
