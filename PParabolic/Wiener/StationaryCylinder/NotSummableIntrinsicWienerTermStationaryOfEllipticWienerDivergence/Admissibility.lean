/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.API.IntrinsicCriterion
public import PParabolic.Boundary.StationaryCylinder.IntrinsicData
public import PParabolic.Wiener.StationaryCylinder.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence.IncrementScale
public import PParabolic.Wiener.StationaryCylinder.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence.SignedClock

import PParabolic.Analysis.Series.DyadicRadius
import PParabolic.Elliptic.Capacity.ComplementBall
import PParabolic.Elliptic.Capacity.WienerDensityBounds
import PParabolic.GeneralReference.EllipticCapacity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The selected forward increments meet the stationary reception threshold and intrinsic test bound. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped ENNReal

namespace PParabolic.Internal.TierE.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence

/-- (manuscript, `sec:g-rough-sec`): For each positive retained increment `q`, the
capacity of its exact intrinsic test strictly exceeds `Cstar * q * r ^ n`, where
`r` is the test radius. -/
theorem reception_threshold_lt_intrinsic_test_capacity {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (a : ℝ) (ha : 0 < a) :
    let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0
    let q := scaledWienerDensity
      (incrementScale hn p hp hpn Cstar) a p hp D hD
    ∀ k : {k : ℕ // is_retained_clock_index p.val q k},
      Cstar * q k.val *
          PParabolic.intrinsicRadius p (retainedClock p.val q k)
            (q k.val) k.property.1 ^ n <
        PParabolic.Capacity.Sufficiency.capc_a hn p (Or.inr hp) T a ha
          (retainedClock p.val q k) (q k.val) k.property.1 := by
  dsimp only
  let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0
  let q : ℕ → ℝ := scaledWienerDensity
    (incrementScale hn p hp hpn Cstar) a p hp D hD
  intro k
  let j : ℕ := retainedClock p.val q k
  let qk : ℝ := q k.val
  let ε : ℝ := incrementScale hn p hp hpn Cstar
  let c₀ : ℝ := productLowerConstant hn p hp hpn
  let α : ℝ := p.val - 1
  let δ : ℝ := (n : ℝ) - p.val
  let R : ℝ := PParabolic.Analysis.dyadicRadius k.val
  let H : Set (PParabolic.Space n) := PParabolic.Elliptic.closedComplementBall D R
  let r : ℝ := PParabolic.intrinsicRadius p j qk k.property.1
  let s : ℝ := PParabolic.intrinsicTime j
  let b : ℝ := PParabolic.Elliptic.wienerDensity p hp D hD k.val
  let cap : ℝ≥0∞ := PParabolic.GeneralReference.ellipticCapacity (n := n) p hp Set.univ
    isOpen_univ H (PParabolic.Elliptic.closed_complement_ball_properties D hD R
      ((PParabolic.Elliptic.closed_complement_ball_properties D hD 1 zero_lt_one).2.2.2.1 k.val)).1 (Set.subset_univ H)
  change Cstar * qk * r ^ n <
    PParabolic.Capacity.Sufficiency.capc_a hn p (Or.inr hp) T a ha j qk k.property.1

  have hinc := scaled_wiener_density_bounds hn p hp hpn Cstar hC
  have hε : 0 < ε := by simpa only [ε] using hinc.1
  have hc₀ : 0 < c₀ := by
    simpa only [c₀] using (product_lower_constant_spec hn p hp hpn).1
  have hα : 0 < α := by dsimp [α]; linarith
  have hδ : 0 < δ := by dsimp [δ]; exact sub_pos.mpr hpn
  have hq : 0 < qk := k.property.1
  have hqeq : qk = ε * a * b := by
    dsimp [qk, q, ε, b, scaledWienerDensity]
  have hstrict : Cstar < 2 * c₀ * ε ^ (-α) * (2 : ℝ) ^ (-δ / p.val) := by
    simpa only [c₀, ε, α, δ] using hinc.2.2.1

  have hclock := retained_clock_spec p.val q hp
  have hj : 3 ≤ j := by
    simpa only [j, retainedClock] using (hclock.2 k).1
  have hbin := intrinsic_radius_mem_signed_clock_bin p hp k.val qk hq k.property.2
  have hR0 : 0 < R :=
    (PParabolic.Elliptic.closed_complement_ball_properties D hD 1 zero_lt_one).2.2.2.1 k.val
  have hRle : R ≤ r := by
    dsimp only [R, r]
    exact hbin.2.1
  have hrhi : r < (2 : ℝ) ^ (1 / p.val) * R := by
    dsimp only [R, r]
    exact hbin.2.2
  have hrad := PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity
    p j qk hq
  have hs : 0 < s := by simpa only [s] using hrad.1
  have hr : 0 < r := by simpa only [r] using hrad.2.1
  have hradpow : qk ^ (p.val - 2) * s = r ^ p.val := by
    calc
      qk ^ (p.val - 2) * s =
          qk ^ (p.val - 2) * (qk ^ (2 - p.val) * r ^ p.val) := by
            rw [hrad.2.2]
      _ = (qk ^ (p.val - 2) * qk ^ (2 - p.val)) * r ^ p.val := by ring
      _ = r ^ p.val := by
        rw [← Real.rpow_add hq, show (p.val - 2) + (2 - p.val) = 0 by ring,
          Real.rpow_zero]
        ring

  have hbpos : 0 < b := by
    have hεa : 0 < ε * a := mul_pos hε ha
    have hmul : 0 < (ε * a) * b := by simpa only [hqeq] using hq
    exact (mul_pos_iff_of_pos_left hεa).mp hmul
  have hcompact : IsCompact H :=
    (PParabolic.Elliptic.closed_complement_ball_properties D hD R hR0).1
  have hdensity := PParabolic.Elliptic.wiener_density_eq_capacity_and_nonneg p hp D hD k.val
  have hdensityFormula : b = (cap.toReal / R ^ δ) ^ (1 / α) := by
    simpa only [b, cap, R, H, α, δ] using hdensity.1
  have hdenpos : 0 < R ^ δ := Real.rpow_pos_of_pos hR0 δ
  have hratioNonneg : 0 ≤ cap.toReal / R ^ δ :=
    div_nonneg ENNReal.toReal_nonneg hdenpos.le
  have hratioNe : cap.toReal / R ^ δ ≠ 0 := by
    intro hz
    have hβ : 0 < 1 / α := one_div_pos.mpr hα
    have hbzero : b = 0 := by
      calc
        b = (cap.toReal / R ^ δ) ^ (1 / α) := hdensityFormula
        _ = 0 := by rw [hz, Real.zero_rpow (ne_of_gt hβ)]
    exact (ne_of_gt hbpos) hbzero
  have hratioPos : 0 < cap.toReal / R ^ δ :=
    lt_of_le_of_ne hratioNonneg (Ne.symm hratioNe)
  have hdensityPower : b ^ α = cap.toReal / R ^ δ := by
    calc
      b ^ α = ((cap.toReal / R ^ δ) ^ (1 / α)) ^ α := by
        rw [hdensityFormula]
      _ = ((cap.toReal / R ^ δ) ^ α⁻¹) ^ α := by
        congr 1
        simp
      _ = cap.toReal / R ^ δ := Real.rpow_inv_rpow hratioNonneg (ne_of_gt hα)
  have hcapReal : cap.toReal = b ^ α * R ^ δ := by
    calc
      cap.toReal = (cap.toReal / R ^ δ) * R ^ δ := by
        field_simp [ne_of_gt hdenpos]
      _ = b ^ α * R ^ δ := by rw [← hdensityPower]

  have hqPower : qk ^ α = ε ^ α * a ^ α * b ^ α := by
    calc
      qk ^ α = (ε * a * b) ^ α := by rw [hqeq]
      _ = (ε * a) ^ α * b ^ α :=
        Real.mul_rpow (mul_nonneg hε.le ha.le) hbpos.le
      _ = ε ^ α * a ^ α * b ^ α := by
        rw [Real.mul_rpow hε.le ha.le]
  have habPower : a ^ α * b ^ α = ε ^ (-α) * qk ^ α := by
    calc
      a ^ α * b ^ α = (ε ^ (-α) * ε ^ α) * (a ^ α * b ^ α) := by
        rw [← Real.rpow_add hε, show -α + α = 0 by ring, Real.rpow_zero]
        ring
      _ = ε ^ (-α) * (ε ^ α * a ^ α * b ^ α) := by ring
      _ = ε ^ (-α) * qk ^ α := by rw [← hqPower]
  have hcapacityFactor :
      2 * c₀ * a ^ α * s * cap.toReal =
        (2 * c₀ * ε ^ (-α)) * (qk ^ α * s * R ^ δ) := by
    calc
      2 * c₀ * a ^ α * s * cap.toReal =
          2 * c₀ * a ^ α * s * (b ^ α * R ^ δ) := by rw [hcapReal]
      _ = 2 * c₀ * s * (a ^ α * b ^ α) * R ^ δ := by ring
      _ = 2 * c₀ * s * (ε ^ (-α) * qk ^ α) * R ^ δ := by rw [habPower]
      _ = (2 * c₀ * ε ^ (-α)) * (qk ^ α * s * R ^ δ) := by ring

  have hqRadius : qk * r ^ (n : ℝ) = qk ^ α * s * r ^ δ := by
    have hnexp : p.val + δ = (n : ℝ) := by dsimp [δ]; ring
    have hrpowN : r ^ (n : ℝ) = r ^ p.val * r ^ δ := by
      calc
        r ^ (n : ℝ) = r ^ (p.val + δ) := by rw [hnexp]
        _ = r ^ p.val * r ^ δ := Real.rpow_add hr p.val δ
    have hmulpow : qk * qk ^ (p.val - 2) = qk ^ α := by
      calc
        qk * qk ^ (p.val - 2) = qk ^ (1 : ℝ) * qk ^ (p.val - 2) := by
          rw [Real.rpow_one]
        _ = qk ^ (1 + (p.val - 2)) := (Real.rpow_add hq 1 (p.val - 2)).symm
        _ = qk ^ α := by
          congr 1
          dsimp [α]
          ring
    calc
      qk * r ^ (n : ℝ) = qk * (r ^ p.val * r ^ δ) := by rw [hrpowN]
      _ = (qk * qk ^ (p.val - 2)) * s * r ^ δ := by
        rw [← hradpow]
        ring
      _ = qk ^ α * s * r ^ δ := by rw [hmulpow]

  have hRpower : (2 : ℝ) ^ (-δ / p.val) * r ^ δ < R ^ δ := by
    have hpow := Real.rpow_lt_rpow hr.le hrhi hδ
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hR0.le,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpow
    have hconst : (2 : ℝ) ^ (1 / p.val * δ) = (2 : ℝ) ^ (δ / p.val) := by
      congr 1
      ring
    rw [hconst] at hpow
    calc
      (2 : ℝ) ^ (-δ / p.val) * r ^ δ <
          (2 : ℝ) ^ (-δ / p.val) * ((2 : ℝ) ^ (δ / p.val) * R ^ δ) :=
        mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos (by norm_num) _)
      _ = R ^ δ := by
        calc
          (2 : ℝ) ^ (-δ / p.val) * ((2 : ℝ) ^ (δ / p.val) * R ^ δ) =
              ((2 : ℝ) ^ (-δ / p.val) * (2 : ℝ) ^ (δ / p.val)) * R ^ δ := by ring
          _ = R ^ δ := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              show -δ / p.val + δ / p.val = 0 by ring, Real.rpow_zero]
            ring

  have hcoeff : 0 < 2 * c₀ * ε ^ (-α) := by positivity
  have hfactor : 0 < qk ^ α * s * r ^ δ := by positivity
  have hfactorBase : 0 < 2 * c₀ * ε ^ (-α) * qk ^ α * s := by positivity
  have hthreshold :
      Cstar * (qk ^ α * s * r ^ δ) <
        (2 * c₀ * ε ^ (-α)) * (qk ^ α * s * R ^ δ) := by
    calc
      Cstar * (qk ^ α * s * r ^ δ) <
          (2 * c₀ * ε ^ (-α) * (2 : ℝ) ^ (-δ / p.val)) *
            (qk ^ α * s * r ^ δ) := mul_lt_mul_of_pos_right hstrict hfactor
      _ = (2 * c₀ * ε ^ (-α)) *
            ((2 : ℝ) ^ (-δ / p.val) * (qk ^ α * s * r ^ δ)) := by ring
      _ = (2 * c₀ * ε ^ (-α) * qk ^ α * s) *
            ((2 : ℝ) ^ (-δ / p.val) * r ^ δ) := by ring
      _ < (2 * c₀ * ε ^ (-α) * qk ^ α * s) * R ^ δ :=
        mul_lt_mul_of_pos_left hRpower hfactorBase
      _ = (2 * c₀ * ε ^ (-α)) * (qk ^ α * s * R ^ δ) := by ring

  have hcapacityLower :
      2 * c₀ * a ^ α * s * cap.toReal ≤
        PParabolic.Capacity.Sufficiency.capc_a hn p (Or.inr hp) T a ha j qk hq := by
    exact (product_lower_constant_spec hn p hp hpn).2
      L Cstar hL hC D hD hDb h0 a ha j k.val hj qk hq hRle

  have hthreshold' :
      Cstar * (qk ^ α * s * r ^ δ) < 2 * c₀ * a ^ α * s * cap.toReal := by
    calc
      Cstar * (qk ^ α * s * r ^ δ) <
          (2 * c₀ * ε ^ (-α)) * (qk ^ α * s * R ^ δ) := hthreshold
      _ = 2 * c₀ * a ^ α * s * cap.toReal := hcapacityFactor.symm
  have hthreshold'' : Cstar * qk * r ^ (n : ℝ) <
      2 * c₀ * a ^ α * s * cap.toReal := by
    calc
      Cstar * qk * r ^ (n : ℝ) = Cstar * (qk * r ^ (n : ℝ)) := by ring
      _ = Cstar * (qk ^ α * s * r ^ δ) := by rw [hqRadius]
      _ < 2 * c₀ * a ^ α * s * cap.toReal := hthreshold'
  have hfinal := lt_of_lt_of_le hthreshold'' hcapacityLower
  simpa only [← Real.rpow_natCast] using hfinal


/-- (manuscript, `sec:g-rough-sec`):
each retained increment for the fixed forward sequence is admissible for the
stationary cylinder and is bounded by its intrinsic Wiener supremum. -/
theorem increment_le_intrinsic_wiener_term {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (a : ℝ) (ha : 0 < a) :
    let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0
    let q := scaledWienerDensity
      (incrementScale hn p hp hpn Cstar) a p hp D hD
    ∀ k : {k : ℕ // is_retained_clock_index p.val q k},
      q k.val ∈ PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet
        hn p (Or.inr hp) T a ha (retainedClock p.val q k) ∧
      q k.val ≤ PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha
        (retainedClock p.val q k) := by
  dsimp only
  let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0
  let q : ℕ → ℝ := scaledWienerDensity
    (incrementScale hn p hp hpn Cstar) a p hp D hD
  intro k
  let j : ℕ := retainedClock p.val q k
  let qk : ℝ := q k.val

  have hclock := retained_clock_spec p.val q hp
  have hj : 3 ≤ j := by
    simpa only [j] using (hclock.2 k).1
  have hq : 0 < qk := by
    simpa only [qk, q] using k.property.1

  have hincrement := scaled_wiener_density_bounds hn p hp hpn Cstar hC
  have hqle : qk ≤ a := by
    have hqle' := (hincrement.2.2.2 a ha D hD k.val).2.1
    simpa only [qk, q, scaledWienerDensity] using hqle'

  have hthreshold := reception_threshold_lt_intrinsic_test_capacity hn p hp hpn L Cstar hL hC
    D hD hDb h0 a ha
  dsimp only at hthreshold
  have hcap : Cstar * qk *
      PParabolic.intrinsicRadius p j qk hq ^ n <
        PParabolic.Capacity.Sufficiency.capc_a hn p (Or.inr hp) T a ha j qk hq := by
    simpa only [T, q, j, qk, scaledWienerDensity, retainedClock] using
      hthreshold k

  have hadm : qk ∈ PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet
      hn p (Or.inr hp) T a ha j := by
    change 1 ≤ j ∧ ∃ hq' : 0 < qk,
      qk ≤ a ∧
        PParabolic.Capacity.Sufficiency.capc_a hn p (Or.inr hp) T a ha j qk hq' >
          T.threshold * qk * (PParabolic.intrinsicRadius p j qk hq') ^ n
    refine ⟨le_trans (by norm_num : 1 ≤ 3) hj, hq, hqle, ?_⟩
    simpa only [T, PParabolic.stationaryCylinderIntrinsicData] using hcap

  refine ⟨hadm, ?_⟩
  exact (PParabolic.Capacity.Sufficiency.intrinsic_wiener_term_bounds hn p (Or.inr hp) T a ha j).2.2.2.1 qk hadm


end PParabolic.Internal.TierE.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence

end
