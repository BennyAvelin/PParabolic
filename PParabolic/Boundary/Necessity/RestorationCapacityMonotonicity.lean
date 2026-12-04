/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.CapacityDomainMonotonicityParent
public import PParabolic.Capacity.CompactCapacityHeightConsistency
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Capacity
open scoped ENNReal

/-- Height and reference monotonicity on the same compact set. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.restoration_whole_height_le_finite {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp2 : 2 < p.val) (d : PParabolic.CapacityDatum n) (h : ℝ) (hh : 0 < h)
    (hha : h ≤ d.height) :
    PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ d.compactSet h d.isCompact hh ≤
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d ∧
    (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ d.compactSet h d.isCompact hh).toReal ≤
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d).toReal := by
  let dh : PParabolic.CapacityDatum n := { d with height := h, height_pos := hh }
  have hclose : closure (PParabolic.euclideanBall (n := n) d.radius) ⊆ PParabolic.euclideanBall (d.radius+1) := by
    have hlenc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hcl : closure (PParabolic.euclideanBall (n := n) d.radius) ⊆ {x | PParabolic.spatialLength x ≤ d.radius} :=
      closure_minimal (fun _ hx => (show PParabolic.spatialLength _ < d.radius from hx).le)
        (isClosed_Iic.preimage hlenc)
    intro x hx
    change PParabolic.spatialLength x < d.radius+1
    have hxle : PParabolic.spatialLength x ≤ d.radius := hcl hx
    linarith
  have hdom := PParabolic.Boundary.Internal.Legacy.Necessity.capacity_domain_monotonicity_parent_source hn p (Or.inr hp2)
    d.radius (d.radius+1) d.bottom d.top (d.bottom-1) (d.top+1) h
    d.radius_pos (by linarith [d.radius_pos]) hclose (by linarith) d.bottom_lt_top
    (by linarith) hh d.compactSet d.isCompact d.subset
  have hmono := PParabolic.Capacity.Internal.Capacity.compactCapacity_height_monotonicity hn p (Or.inr hp2) d h d.height
    hh d.height_pos hha
  have hraw : PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ d.compactSet h d.isCompact hh ≤
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d := by
    exact ((hdom.2.2 hp2).1).trans hmono.1
  have hfin : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d < ⊤ :=
    (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p (Or.inr hp2) d).2.2.2.2.1
  exact ⟨hraw,ENNReal.toReal_mono hfin.ne hraw⟩

end Wiener.Necessity
