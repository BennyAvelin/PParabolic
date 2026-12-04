/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.IsRegularBoundaryPoint
public import PParabolic.Perron.API.IsRegularBoundaryPoint
import PParabolic.Boundary.Geometry.StationaryCylinder
import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.Barrier
import PParabolic.Boundary.Regular.BarrierCharacterization
import PParabolic.Boundary.Regular.PastRegularity
import Mathlib.Tactic.NormNum

/-! Final proof-specific assembly transferring past-cylinder regularity to the full cylinder. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped Topology

namespace PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

/--  (manuscript, `sec:g-rough-sec`): Elliptic
regularity at the spatial origin gives parabolic regularity at the origin of
the full stationary cylinder. -/
theorem is_regular_stationary_cylinder_of_elliptic {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (hreg : PParabolic.Elliptic.IsRegularBoundaryPoint p D hD hDb ⟨0, h0⟩) :
    PParabolic.IsRegularBoundaryPoint p (D ×ˢ Set.Ioo (-1 : ℝ) 1)
      ⟨0, by
        rw [frontier_prod_eq]
        exact Or.inr ⟨h0, subset_closure (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)⟩⟩ := by
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Boundary.stationaryUnitCylinder D
  let Upast : Set (PParabolic.Space n × ℝ) := PParabolic.Boundary.stationaryPastUnitCylinder D
  let ξ : PParabolic.Space n × ℝ := ((0 : PParabolic.Space n), (0 : ℝ))
  obtain ⟨hUopen, hUbdd, hUne, hξU, hUpastOpen, hUpastBdd, hUpastNe,
      hξpast, hpastEq⟩ := PParabolic.Boundary.stationary_unit_cylinder_geometry D hD hDb h0
  have hpastEq' : Upast =
      PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U := by
    simpa only [Upast, U] using hpastEq
  have hξpast' : ξ ∈ frontier
      (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U) := by
    rw [← hpastEq']
    simpa only [Upast, ξ] using hξpast
  have hNegOpen : IsOpen
      (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U) := by
    rw [← hpastEq']
    exact hUpastOpen
  have hNegBdd : Bornology.IsBounded
      (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U) := by
    rw [← hpastEq']
    exact hUpastBdd
  have hNegNe :
      (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U).Nonempty := by
    rw [← hpastEq']
    exact hUpastNe
  obtain ⟨w, hw⟩ :=
    exists_strong_stationary_barrier_family hn p hp hpn D hD hDb h0 hreg
  have hw' : PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily
      p Upast ξ w := by
    simpa only [Upast, ξ] using hw
  have hstrongNeg : PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily
      p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U) ξ w := by
    simpa only [← hpastEq'] using hw'
  have hregPast :
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p
        (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U)
        ⟨ξ, hξpast'⟩ := by
    exact (PParabolic.Boundary.Internal.Comparison.barrier_characterization_source
      hn p (Or.inr hp)
      (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart U)
      hNegNe hNegOpen hNegBdd ξ hξpast').2.mpr ⟨w, hstrongNeg⟩
  have hregFull :
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U
        ⟨ξ, by simpa only [ξ] using hξU⟩ :=
    (PParabolic.Boundary.Internal.Comparison.past_regularity_source
      hn p (Or.inr hp) U hUne hUopen hUbdd
      (by simpa only [ξ] using hξU)).1 hξpast' hregPast
  have htargetFront : (0 : PParabolic.Space n × ℝ) ∈
      frontier (D ×ˢ Set.Ioo (-1 : ℝ) 1) := by
    rw [frontier_prod_eq]
    exact Or.inr ⟨h0, subset_closure (by norm_num :
      (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)⟩
  have hpairZero : ((0 : PParabolic.Space n), (0 : ℝ)) =
      (0 : PParabolic.Space n × ℝ) := by
    ext <;> simp
  have hsourceFront : ξ ∈ frontier (D ×ˢ Set.Ioo (-1 : ℝ) 1) := by
    simpa only [ξ] using (hpairZero.symm ▸ htargetFront)
  let ζsrc : frontier (D ×ˢ Set.Ioo (-1 : ℝ) 1) :=
    ⟨ξ, hsourceFront⟩
  let ζtarget : frontier (D ×ˢ Set.Ioo (-1 : ℝ) 1) := ⟨0, htargetFront⟩
  have hζeq : ζsrc = ζtarget := by
    apply Subtype.ext
    exact hpairZero
  have hregular : PParabolic.IsRegularBoundaryPoint p
      (D ×ˢ Set.Ioo (-1 : ℝ) 1) ζsrc := by
    change ∀ f : ContinuousMap (frontier U) ℝ,
      Tendsto (PParabolic.upperPerronEnvelope p U f)
        (𝓝[U] ξ) (𝓝 (f ⟨ξ, by simpa only [ξ] using hξU⟩ : EReal))
    exact hregFull
  change PParabolic.IsRegularBoundaryPoint p
    (D ×ˢ Set.Ioo (-1 : ℝ) 1) ζtarget
  exact hζeq ▸ hregular

end PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

end
