/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CompactCapacity
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonGeneralParagraph
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity
open scoped Topology ENNReal

/-- The unit-height comparison display for the original compact source. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.unit_height_comparison_display (p : PParabolic.Exponent) (hp : 2 < p.val)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.CapacityDatum n)
      (ell : ℝ) (hell : 0 < ell) (_hellone : ell ≤ 1),
      let dell : PParabolic.CapacityDatum n := { d with height := ell, height_pos := hell }
      let d₁ : PParabolic.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dell < ⊤ ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d₁ < ⊤ ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dell).toReal ≤
        C * (ell^(p.val-1)+ell^(1/(p.val-1))) *
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d₁).toReal := by
  obtain ⟨C,hC,hgeneral⟩ := PParabolic.Capacity.Internal.Necessity.height_general_compact_paragraph_conditional hn p hp
  refine ⟨C,hC,?_⟩
  intro d ell hell hellone
  obtain ⟨_Kj,_hc,_hsub,_hboxes,_hcontains,_hanti,_hinter,_hcommon,
    _hsupport,_hsupportell,_hsupportone,_hmassj,_hmassell,_hmassone,
    _hlimell,_hlimone,_hcapell,_hcapone,_hsteps,hbound⟩ := hgeneral d ell hell hellone
  exact ⟨(PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p
    (Or.inr hp) { d with height := ell, height_pos := hell }).2.2.2.2.1,
    (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p
    (Or.inr hp) { d with height := 1, height_pos := by norm_num }).2.2.2.2.1, hbound⟩

end Wiener.Necessity
end
