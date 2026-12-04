/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.IntrinsicCapacityChoices
public import PParabolic.Boundary.Necessity.TracesAndIntrinsicTerms
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Capacity
open scoped ENNReal

/-- The original inner core inherits the failed intrinsic capacity test. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_source_core_capacity {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a R0 : ℝ) (ha : 0 < a)
    (j : ℕ) (hj : 1 ≤ j) (q : ℝ) (hq : 0 < q) (hqa : q ≤ a)
    (hωq : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j < q) :
    let ρ := PParabolic.intrinsicRadius p j q hq
    let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
      Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
    let C := PParabolic.Capacity.Internal.Necessity.innerCore E ρ
    let dK := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
    ∃ dC : PParabolic.CapacityDatum n,
      dC.radius = dK.radius ∧ dC.bottom = dK.bottom ∧ dC.top = dK.top ∧
      dC.height = a ∧ dC.compactSet = C ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dC).toReal ≤ T.threshold*q*ρ^n := by
  let ρ := PParabolic.intrinsicRadius p j q hq
  let E : Set (PParabolic.Space n × ℝ) := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
    Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
  let C := PParabolic.Capacity.Internal.Necessity.innerCore E ρ
  let dK := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  have hsource := PParabolic.Boundary.Internal.Necessity.source_innerCore_in_intrinsicCompact_and_failed_test hn p hp T a ha j hj R0 q hq hqa hωq
  have hsub : C ⊆ dK.compactSet := hsource.1
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hclosed : IsClosed {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} := isClosed_le hlen continuous_const
  have hE : IsClosed E := T.isOpen.isClosed_compl.inter (hclosed.prod isClosed_Icc)
  have hC : IsClosed C := hE.inter (isClosed_le (hlen.comp continuous_fst) continuous_const)
  have hcompact : IsCompact C := dK.isCompact.of_isClosed_subset hC hsub
  let dC : PParabolic.CapacityDatum n := {dK with compactSet := C, isCompact := hcompact, subset := hsub.trans dK.subset}
  have hmono := (PParabolic.Boundary.Internal.Legacy.Necessity.necessity_capacity_monotonicity_use hn p hp dK C hcompact hsub).1
  have hfin : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dK < ⊤ :=
    (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp dK).2.2.2.2.1
  have hreal := ENNReal.toReal_mono hfin.ne hmono
  have hcap : (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dK).toReal ≤ T.threshold*q*ρ^n := by
    simpa only [dK,ρ,PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity,PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a] using hsource.2
  exact ⟨dC,rfl,rfl,rfl,rfl,rfl,hreal.trans hcap⟩

end Wiener.Necessity
