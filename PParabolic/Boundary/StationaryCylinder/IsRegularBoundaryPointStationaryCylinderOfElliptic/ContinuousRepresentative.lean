/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.SquaredDatumBounds
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineTimeContinuousSlice

import PParabolic.Elliptic.Dirichlet.StationaryLift
import PParabolic.Analysis.MeasureTheory.ContinuousAEOrder

/-! A continuous representative of the squared-datum affine load on the spatial domain. -/

public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open PParabolic.Internal.TierE

namespace PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

/-- Choose one continuous
spatial representative of a fixed squared-datum affine load witness and
upgrade its essential bound to a pointwise bound on the open domain. -/
theorem exists_continuous_squared_datum_representative {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (f : ℝ)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hb : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D PParabolic.Elliptic.squaredRadialDatum f b) :
    ∃ u : PParabolic.Space n → ℝ,
      u =ᵐ[volume.restrict D] b.toFun ∧
      ContinuousOn u D ∧
      ∃ M : ℝ, ∀ x ∈ D, |u x| ≤ M := by
  obtain ⟨M, _hM, hbM⟩ :=
    ae_bounded_of_squared_datum hn p hp hpn hD hDb f b hb
  obtain ⟨U, hUeq, hUpara⟩ :=
    exists_continuous_unit_strip_lift_of_squared_datum hn p hp hpn hD hDb f b hb
  obtain ⟨_t, _ht, u, hueq, hucont, _huformula⟩ :=
    PParabolic.Elliptic.Internal.Comparison.exists_continuous_representative_of_affine_lift p f b U hUeq hUpara
  have huBound_ae : ∀ᵐ x ∂volume.restrict D, |u x| ≤ M := by
    filter_upwards [hueq, hbM] with x hxu hbx
    rw [hxu]
    exact hbx
  have huUpper_ae : u ≤ᵐ[volume.restrict D] fun _ => M := by
    filter_upwards [huBound_ae] with x hx
    exact (abs_le.mp hx).2
  have huLower_ae : (fun _ => -M) ≤ᵐ[volume.restrict D] u := by
    filter_upwards [huBound_ae] with x hx
    exact (abs_le.mp hx).1
  have huUpper : ∀ x ∈ D, u x ≤ M :=
    PParabolic.Analysis.continuousOn_le_of_ae_le_space hD u (fun _ => M)
      hucont continuousOn_const huUpper_ae
  have huLower : ∀ x ∈ D, -M ≤ u x :=
    PParabolic.Analysis.continuousOn_le_of_ae_le_space hD (fun _ => -M) u
      continuousOn_const hucont huLower_ae
  refine ⟨u, hueq, hucont, M, ?_⟩
  intro x hx
  exact abs_le.mpr ⟨huLower x hx, huUpper x hx⟩

end PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

end
