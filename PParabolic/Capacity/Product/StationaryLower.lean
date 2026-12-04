/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Series.DyadicRadius
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Elliptic.Capacity.ComplementBall
public import PParabolic.Boundary.StationaryCylinder.IntrinsicData
public import PParabolic.GeneralReference.EllipticCapacity

import PParabolic.Boundary.API.CapacitySetMonotonicity
import PParabolic.Capacity.Product.StationaryDatum
import PParabolic.Capacity.Intrinsic.BallMass
import PParabolic.GeneralReference.Capacity.EllipticComparison
import PParabolic.GeneralReference.OfBall
import PParabolic.GeneralReference.ParabolicCapacity
import PParabolic.GeneralReference.Capacity.EllipticCapacityLtTop
import PParabolic.GeneralReference.Capacity.ExistsCapacityRoughProductLowerBound
import PParabolic.GeneralReference.Capacity.ParabolicCapacityOfBall
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform stationary lower bounds for the intrinsic product capacity. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace PParabolic.Capacity.Internal

/-- (manuscript, `sec:g-rough-sec`): One product constant works for every valid
stationary frame, and the lower bound is transferred to the actual intrinsic
test capacity. -/
theorem exists_stationary_product_capacity_lower_bound {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
        (D : Set (PParabolic.Space n)) (hD : IsOpen D)
        (hDb : Bornology.IsBounded D)
        (h0 : (0 : PParabolic.Space n) ∈ frontier D)
        (a : ℝ) (ha : 0 < a) (j k : ℕ) (_hj : 3 ≤ j)
        (q : ℝ) (hq : 0 < q)
        (_hR : PParabolic.Analysis.dyadicRadius k ≤ PParabolic.intrinsicRadius p j q hq),
        2 * c₀ * a ^ (p.val - 1) * PParabolic.intrinsicTime j *
            (PParabolic.GeneralReference.ellipticCapacity p hp Set.univ isOpen_univ
              (PParabolic.Elliptic.closedComplementBall D (PParabolic.Analysis.dyadicRadius k))
              (PParabolic.Elliptic.closed_complement_ball_properties D hD (PParabolic.Analysis.dyadicRadius k)
                ((PParabolic.Elliptic.closed_complement_ball_properties D hD 1 zero_lt_one).2.2.2.1 k)).1
              (Set.subset_univ _)).toReal ≤
          PParabolic.Capacity.Sufficiency.capc_a hn p (Or.inr hp)
            (PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0)
            a ha j q hq := by
  classical
  obtain ⟨c₀, hc₀, hproduct⟩ :=
    PParabolic.GeneralReference.exists_capacity_rough_product_lower_bound hn p hp hpn
  refine ⟨c₀, hc₀, ?_⟩
  intro L Cstar hL hC D hD hDb h0 a ha j k _hj q hq _hR
  let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0
  let r := PParabolic.intrinsicRadius p j q hq
  let s := PParabolic.intrinsicTime j
  let R := PParabolic.Analysis.dyadicRadius k
  let H := PParabolic.Elliptic.closedComplementBall D R
  let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  let K := H ×ˢ Set.Icc (-4 * s) (-2 * s)
  let Q := (PParabolic.GeneralReference.ofBall d).toReferenceCylinder
  have hslab := PParabolic.Capacity.Sufficiency.stationary_intrinsic_capacity_datum_spec p hp L Cstar hL hC D hD hDb h0 a ha j _hj q hq
  dsimp only [T, r, s, H, d] at hslab
  rcases hslab with
    ⟨hcompactSet, hdRadius, hdBottom, hdTop, hr, hs, hleft, hright,
      htime, hHactual, hspace, h2r, hactualSubset⟩
  have hRpos : 0 < R := by
    dsimp [R]
    exact (PParabolic.Elliptic.closed_complement_ball_properties D hD 1 zero_lt_one).2.2.2.1 k
  have hHcompact : IsCompact H :=
    (PParabolic.Elliptic.closed_complement_ball_properties D hD R hRpos).1
  have hHball : H ⊆ {x | PParabolic.spatialLength x ≤ R} :=
    (PParabolic.Elliptic.closed_complement_ball_properties D hD R hRpos).2.1
  have hHnest : H ⊆ PParabolic.Elliptic.closedComplementBall D r :=
    (PParabolic.Elliptic.closed_complement_ball_properties D hD R hRpos).2.2.1 r _hR
  have hRlt : R < d.radius := by
    rw [hdRadius]
    nlinarith [hL, hr, _hR]
  have hHG : H ⊆ Q.domain.carrier := by
    intro x hx
    change PParabolic.spatialLength x < d.radius
    exact (hHball hx).trans_lt hRlt
  have hKcompact : IsCompact K := hHcompact.prod isCompact_Icc
  have hKsub : K ⊆ d.compactSet := by
    rw [hcompactSet]
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨hHnest hx, ht⟩
  let dSmall : PParabolic.CapacityDatum n := { d with compactSet := K, isCompact := hKcompact, subset := hKsub.trans d.subset }
  have hsmallMono :=
    PParabolic.parabolicCapacity_mono hn p (Or.inr hp) d K hKcompact hKsub
  have hballSmall := PParabolic.GeneralReference.parabolicCapacity_ofBall
    hn p (Or.inr hp) dSmall
  have hrough := hproduct Q H hHcompact hHG
    a ha (-4 * s) (-2 * s) htime
  have hroughBall :
      ENNReal.ofReal c₀ * ENNReal.ofReal a ^ (p.val - 1) *
          volume (Set.Icc (-4 * s) (-2 * s)) *
          PParabolic.GeneralReference.ellipticCapacity p hp Q.domain.carrier Q.domain.geometry.1
            H hHcompact hHG ≤
        PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp)
          (PParabolic.GeneralReference.ofBall dSmall) := by
    simpa only [dSmall, d, T, r, s, H, K, Q, PParabolic.GeneralReference.ofBall,
      PParabolic.Capacity.Sufficiency.intrinsicCapacityData] using hrough
  have hwhole := PParabolic.GeneralReference.elliptic_capacity_univ_le p hp Q.domain.carrier
    Q.domain.geometry.1 H hHcompact hHG
  have hfactor :
      0 ≤ ENNReal.ofReal c₀ * ENNReal.ofReal a ^ (p.val - 1) *
        volume (Set.Icc (-4 * s) (-2 * s)) := by
    positivity
  have hrough' :
      ENNReal.ofReal c₀ * ENNReal.ofReal a ^ (p.val - 1) *
          volume (Set.Icc (-4 * s) (-2 * s)) *
          PParabolic.GeneralReference.ellipticCapacity p hp Set.univ isOpen_univ
            H hHcompact (Set.subset_univ H) ≤
        PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp)
          (PParabolic.GeneralReference.ofBall dSmall) := by
    calc
      _ ≤ ENNReal.ofReal c₀ * ENNReal.ofReal a ^ (p.val - 1) *
          volume (Set.Icc (-4 * s) (-2 * s)) *
          PParabolic.GeneralReference.ellipticCapacity p hp Q.domain.carrier
            Q.domain.geometry.1 H hHcompact hHG := by
          exact mul_le_mul_of_nonneg_left hwhole hfactor
      _ ≤ _ := hroughBall
  have hcapSmall :
      PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp)
          (PParabolic.GeneralReference.ofBall dSmall) ≤
        PParabolic.parabolicCapacity hn p (Or.inr hp) d := by
    rw [hballSmall]
    exact hsmallMono.1
  have hmass := PParabolic.Capacity.Sufficiency.intrinsic_capacity_eq_ball_and_counted_mass hn p hp T a q ha hq j
  have hcapnonneg := hmass.2.2.1
  have hcapActual := hmass.2.2.2.2
  dsimp only [d, T, PParabolic.GeneralReference.parabolicCapacity] at hcapActual ⊢
  have htotal :
      ENNReal.ofReal c₀ * ENNReal.ofReal a ^ (p.val - 1) *
          volume (Set.Icc (-4 * s) (-2 * s)) *
          PParabolic.GeneralReference.ellipticCapacity p hp Set.univ isOpen_univ
            H hHcompact (Set.subset_univ H) ≤ ENNReal.ofReal
          (PParabolic.Capacity.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq) := by
    exact hrough'.trans (hcapSmall.trans_eq hcapActual)
  have hEllFinite :
      PParabolic.GeneralReference.ellipticCapacity p hp Set.univ isOpen_univ
        H hHcompact (Set.subset_univ H) < ⊤ :=
    PParabolic.GeneralReference.ellipticCapacity_lt_top p hp Set.univ isOpen_univ
      H hHcompact (Set.subset_univ H)
  have hvol : volume (Set.Icc (-4 * s) (-2 * s)) = ENNReal.ofReal (2 * s) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have hleftReal :
      ENNReal.ofReal c₀ * ENNReal.ofReal a ^ (p.val - 1) *
          volume (Set.Icc (-4 * s) (-2 * s)) *
          PParabolic.GeneralReference.ellipticCapacity p hp Set.univ isOpen_univ
            H hHcompact (Set.subset_univ H) =
        ENNReal.ofReal (2 * c₀ * a ^ (p.val - 1) * s *
          (PParabolic.GeneralReference.ellipticCapacity p hp Set.univ isOpen_univ
            H hHcompact (Set.subset_univ H)).toReal) := by
    rw [hvol, ENNReal.ofReal_rpow_of_pos ha]
    have haRpow : 0 ≤ a ^ (p.val - 1) := Real.rpow_nonneg ha.le _
    have hcRpow : 0 ≤ c₀ * a ^ (p.val - 1) := mul_nonneg hc₀.le haRpow
    have hcRs : 0 ≤ c₀ * a ^ (p.val - 1) * (2 * s) :=
      mul_nonneg hcRpow (by positivity)
    rw [← ENNReal.ofReal_mul hc₀.le]
    rw [← ENNReal.ofReal_mul hcRpow]
    rw [← ENNReal.ofReal_toReal hEllFinite.ne]
    rw [← ENNReal.ofReal_mul hcRs]
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1
    ring
  rw [hleftReal] at htotal
  exact (ENNReal.ofReal_le_ofReal_iff hcapnonneg).mp htotal

end PParabolic.Capacity.Internal
