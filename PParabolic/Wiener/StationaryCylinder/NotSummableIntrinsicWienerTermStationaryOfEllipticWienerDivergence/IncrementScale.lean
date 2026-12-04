/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.WienerDensity
public import PParabolic.Analysis.Series.DyadicRadius
public import PParabolic.Elliptic.Capacity.ComplementBall
public import PParabolic.Elliptic.Capacity.WienerDensityBounds
public import PParabolic.Boundary.StationaryCylinder.IntrinsicData
public import PParabolic.Capacity.Product.StationaryLower

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed product constant, scale, and density sequence for the forward Wiener argument. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace PParabolic.Internal.TierE.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence

/-- (manuscript, `sec:g-rough-sec`): One fixed product-lower constant, selected
from the uniform product estimate. -/
noncomputable def productLowerConstant {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) : ℝ :=
  Classical.choose (PParabolic.Capacity.Internal.exists_stationary_product_capacity_lower_bound hn p hp hpn)

/-- (manuscript, `sec:g-rough-sec`): The selected constant has the positivity and
uniform finite-cylinder product lower bound exported. -/
theorem product_lower_constant_spec {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    0 < productLowerConstant hn p hp hpn ∧
      ∀ (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
        (D : Set (PParabolic.Space n)) (hD : IsOpen D)
        (hDb : Bornology.IsBounded D)
        (h0 : (0 : PParabolic.Space n) ∈ frontier D)
        (a : ℝ) (ha : 0 < a) (j k : ℕ) (_hj : 3 ≤ j)
        (q : ℝ) (hq : 0 < q)
        (_hR : PParabolic.Analysis.dyadicRadius k ≤ PParabolic.intrinsicRadius p j q hq),
        2 * productLowerConstant hn p hp hpn * a ^ (p.val - 1) *
            PParabolic.intrinsicTime j *
            (PParabolic.GeneralReference.ellipticCapacity p hp Set.univ isOpen_univ
              (PParabolic.Elliptic.closedComplementBall D (PParabolic.Analysis.dyadicRadius k))
              (PParabolic.Elliptic.closed_complement_ball_properties D hD (PParabolic.Analysis.dyadicRadius k)
                ((PParabolic.Elliptic.closed_complement_ball_properties D hD 1 zero_lt_one).2.2.2.1 k)).1
              (Set.subset_univ _)).toReal ≤
          PParabolic.Capacity.Sufficiency.capc_a hn p (Or.inr hp)
            (PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0)
            a ha j q hq := by
  simpa only [productLowerConstant] using
    (Classical.choose_spec (PParabolic.Capacity.Internal.exists_stationary_product_capacity_lower_bound hn p hp hpn))

/-- (manuscript, `sec:g-rough-sec`): The one scale selected from the uniform
density bound and the fixed product-lower constant. -/
noncomputable def incrementScale {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (Cstar : ℝ) : ℝ :=
  let B := PParabolic.Elliptic.wienerDensityCutoffBound n p
  let c₀ := productLowerConstant hn p hp hpn
  let α := p.val - 1
  let A := 2 * c₀ * (2 : ℝ) ^ (-((n : ℝ) - p.val) / p.val)
  min (1 / (B + 1)) ((A / (Cstar + 1)) ^ α⁻¹)

/-- (manuscript, `sec:g-rough-sec`): The fixed increment sequence
`q_k = ε a b_k` for the given domain and level `a`. -/
def scaledWienerDensity {n : ℕ} (ε a : ℝ) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (D : Set (PParabolic.Space n)) (hD : IsOpen D) : ℕ → ℝ :=
  fun k => ε * a * PParabolic.Elliptic.wienerDensity p hp D hD k

/-- (manuscript, `sec:g-rough-sec`): Positivity, the density-bound constraint,
the strict threshold for the one fixed scale, and the exact bounds for every
increment `q_k = ε a b_k`. -/
theorem scaled_wiener_density_bounds {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (Cstar : ℝ) (hCstar : 0 < Cstar) :
    0 < incrementScale hn p hp hpn Cstar ∧
      incrementScale hn p hp hpn Cstar * PParabolic.Elliptic.wienerDensityCutoffBound n p ≤ 1 ∧
      Cstar < 2 * productLowerConstant hn p hp hpn *
          incrementScale hn p hp hpn Cstar ^ (-(p.val - 1)) *
          (2 : ℝ) ^ (-((n : ℝ) - p.val) / p.val) ∧
      ∀ (a : ℝ) (_ha : 0 < a) (D : Set (PParabolic.Space n)) (hD : IsOpen D),
        let q := scaledWienerDensity
          (incrementScale hn p hp hpn Cstar) a p hp D hD
        ∀ k : ℕ,
          0 ≤ q k ∧ q k ≤ a ∧
            (q k > 0 ↔ PParabolic.Elliptic.wienerDensity p hp D hD k > 0) := by
  obtain ⟨hBpos, hBbound⟩ := PParabolic.Elliptic.wiener_density_le_cutoff_bound hn p hp hpn
  obtain ⟨hc₀, _hproduct⟩ := product_lower_constant_spec hn p hp hpn
  let B := PParabolic.Elliptic.wienerDensityCutoffBound n p
  let c₀ := productLowerConstant hn p hp hpn
  let α := p.val - 1
  let A := 2 * c₀ * (2 : ℝ) ^ (-((n : ℝ) - p.val) / p.val)
  let x := A / (Cstar + 1)
  let ε := incrementScale hn p hp hpn Cstar
  have hα : 0 < α := by
    dsimp [α]
    linarith
  have hApos : 0 < A := by
    dsimp [A, c₀]
    exact mul_pos (mul_pos (by norm_num) hc₀)
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hxpos : 0 < x := by
    dsimp [x]
    exact div_pos hApos (by linarith)
  have hεpos : 0 < ε := by
    dsimp [ε, incrementScale, B, c₀, α, A]
    apply lt_min
    · positivity
    · exact Real.rpow_pos_of_pos (div_pos hApos (by linarith)) _
  have hεle : ε ≤ 1 / (B + 1) := by
    dsimp [ε, incrementScale, B, c₀, α, A]
    exact min_le_left _ _
  have hBpos' : 0 < B := by
    dsimp [B]
    exact hBpos
  have hBden : 0 < B + 1 := by linarith
  have hεB : ε * B ≤ 1 := by
    calc
      ε * B ≤ (1 / (B + 1)) * B :=
        mul_le_mul_of_nonneg_right hεle hBpos'.le
      _ = B / (B + 1) := by ring
      _ ≤ 1 := (div_le_one hBden).2 (by linarith)
  have hpow : ε ^ α ≤ x := by
    calc
      ε ^ α ≤ (x ^ α⁻¹) ^ α := by
        apply Real.rpow_le_rpow hεpos.le
        · dsimp [ε, incrementScale, B, c₀, α, A]
          exact min_le_right _ _
        · exact hα.le
      _ = x := Real.rpow_inv_rpow hxpos.le (ne_of_gt hα)
  have hpowpos : 0 < ε ^ α := Real.rpow_pos_of_pos hεpos _
  have hxpos' : 0 < x := hxpos
  have hinv : 1 / x ≤ 1 / (ε ^ α) :=
    (one_div_le_one_div hxpos' hpowpos).2 hpow
  have hcancel : A * (1 / x) = Cstar + 1 := by
    dsimp [x]
    have hCne : Cstar + 1 ≠ 0 := by linarith
    field_simp [ne_of_gt hApos, hCne]
  have hCplus : Cstar + 1 ≤ A * (1 / (ε ^ α)) := by
    calc
      Cstar + 1 = A * (1 / x) := hcancel.symm
      _ ≤ A * (1 / (ε ^ α)) := mul_le_mul_of_nonneg_left hinv hApos.le
  have hstrictCore : Cstar < A * ε ^ (-α) := by
    calc
      Cstar < Cstar + 1 := by linarith
      _ ≤ A * (1 / (ε ^ α)) := hCplus
      _ = A * ε ^ (-α) := by
        rw [Real.rpow_neg hεpos.le]
        simp only [one_div]
  have hstrict : Cstar <
      2 * c₀ * ε ^ (-(p.val - 1)) * (2 : ℝ) ^ (-((n : ℝ) - p.val) / p.val) := by
    have hEq :
        2 * c₀ * ε ^ (-(p.val - 1)) * (2 : ℝ) ^ (-((n : ℝ) - p.val) / p.val) =
          A * ε ^ (-α) := by
      dsimp [A, c₀, α]
      ring
    rw [hEq]
    exact hstrictCore
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hεpos
  · exact hεB
  · exact hstrict
  · intro a _ha D hD
    dsimp only
    intro k
    let b := PParabolic.Elliptic.wienerDensity p hp D hD k
    have hb := hBbound D hD k
    have hεb : ε * b ≤ 1 := by
      calc
        ε * b ≤ ε * B := mul_le_mul_of_nonneg_left hb.2 hεpos.le
        _ ≤ 1 := hεB
    refine ⟨?_, ?_, ?_⟩
    · dsimp [scaledWienerDensity, b]
      exact mul_nonneg (mul_nonneg hεpos.le _ha.le) hb.1
    · dsimp [scaledWienerDensity, b]
      calc
        ε * a * b = a * (ε * b) := by ring
        _ ≤ a * 1 := mul_le_mul_of_nonneg_left hεb _ha.le
        _ = a := by ring
    · change ((ε * a * b > 0) ↔ b > 0)
      constructor
      · intro hq
        by_contra hbnot
        have hbnonpos : b ≤ 0 := le_of_not_gt hbnot
        have hqnonpos : ε * a * b ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hεpos.le _ha.le) hbnonpos
        linarith
      · intro hbpos
        exact mul_pos (mul_pos hεpos _ha) hbpos

end PParabolic.Internal.TierE.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence

end
