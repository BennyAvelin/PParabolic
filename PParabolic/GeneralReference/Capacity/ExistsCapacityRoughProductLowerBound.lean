-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.EllipticCapacity
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.ReferenceCylinder

public import PParabolic.GeneralReference.Capacity.ExistsCapacityRoughProductLowerBound.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

/-- The product-capacity lower bound applies to arbitrary compact spatial sets
as in (manuscript, `lem:g-rough-product`). -/
theorem exists_capacity_rough_product_lower_bound {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (Q : ReferenceCylinder n)
      (H : Set (Space n)) (hH : IsCompact H) (hHG : H ⊆ Q.domain.carrier)
      (a : ℝ) (ha : 0 < a) (s t : ℝ) (hJ : Icc s t ⊆ Ioo Q.bottom Q.top),
      let d : CapacityDatum n :=
        { Q with
          height := a
          height_pos := ha
          compactSet := H ×ˢ Icc s t
          isCompact := hH.prod isCompact_Icc
          subset := by
            rintro ⟨x,τ⟩ ⟨hx,hτ⟩
            exact ⟨hHG hx, hJ hτ⟩ }
      ENNReal.ofReal c0 * ENNReal.ofReal a ^ (p.val-1) * volume (Icc s t) *
        ellipticCapacity p hp Q.domain.carrier Q.domain.geometry.1 H hH hHG ≤
          parabolicCapacity hn p (Or.inr hp) d :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierC.exists_capacity_rough_product_lower_bound (hpn := hpn) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END
