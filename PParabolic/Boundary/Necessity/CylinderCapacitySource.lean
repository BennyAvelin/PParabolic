/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.CylinderCapacityParagraph
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Wiener
open scoped ENNReal
namespace Wiener.Necessity

/-- The finite-cylinder and whole-space capacities of the source cylinder obey
one upper bound with a constant chosen before the radius, height and times. -/
theorem _root_.PParabolic.parabolicCapacity_cylinder_le {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
      ∀ R s a b t c : ℝ, 0 < R → 0 < s → 0 < a → b < t → t+s < c →
      ∃ d : PParabolic.CapacityDatum n,
        d.radius = 2*R ∧ d.bottom = b ∧ d.top = c ∧ d.height = a ∧
        d.compactSet = {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ Icc t (t+s) ∧
        PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d < ⊤ ∧
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal ≤
          C*(a*R^n + a^(p.val-1)*(s*R^((n:ℝ)-p.val))) ∧
        PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ d.compactSet d.height d.isCompact d.height_pos < ⊤ ∧
        (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ d.compactSet d.height d.isCompact d.height_pos).toReal ≤
          C*(a*R^n + a^(p.val-1)*(s*R^((n:ℝ)-p.val))) := by
  obtain ⟨_C₀,_C₁,C,_hC₀,_hC₁,hC,hcut⟩ := PParabolic.Boundary.Internal.Necessity.cylinder_capacity_paragraph hn p hp
  refine ⟨C,hC,?_⟩
  intro R s a b t c hR hs ha hbt htc
  obtain ⟨d,δ,η,ζ,hdR,hdb,hdc,hda,hdK,hδ,hδs,hb,hc,hlen,
    hη,hηc,hηs,hηb,hηone,hηgrad,hζ,hζc,hζs,hζb,hζone,hζi,hζl,
    H,hraw,hid,hfirst,hsecond,hy,hbound,hwhole⟩ :=
      hcut R s a b t c hR hs ha hbt htc
  have hfinite : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d < ⊤ :=
    (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p (Or.inr hp) d).2.2.2.2.1
  have hwholefinite := (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn ⟨p,hp⟩ d.compactSet d.height
    d.isCompact d.height_pos).2.2
  exact ⟨d,hdR,hdb,hdc,hda,hdK,hfinite,hbound,hwholefinite,hwhole⟩

end Wiener.Necessity
