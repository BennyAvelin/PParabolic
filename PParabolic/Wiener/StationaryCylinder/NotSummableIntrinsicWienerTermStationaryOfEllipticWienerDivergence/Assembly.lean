/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.API.IntrinsicCriterion
public import PParabolic.Elliptic.WienerDensity
public import PParabolic.Boundary.StationaryCylinder.IntrinsicData

import PParabolic.Wiener.StationaryCylinder.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence.FiberSummation
import PParabolic.Wiener.StationaryCylinder.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence.IncrementScale
import PParabolic.Wiener.StationaryCylinder.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence.SignedClock

/-! The final conversion from elliptic density divergence to intrinsic-term divergence. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace PParabolic.Internal.TierE.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence

set_option linter.style.haveILetI false in
/-- (manuscript, `sec:g-rough-sec`): Divergence of the elliptic
Wiener densities forces divergence of the stationary intrinsic Wiener terms
at every positive height. -/
theorem not_summable_intrinsic_of_elliptic_divergence {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (hdiv : ¬ Summable (PParabolic.Elliptic.wienerDensity p hp D hD)) :
    ∀ (a : ℝ) (ha : 0 < a),
      ¬ Summable (PParabolic.intrinsicWienerTerm hn p (Or.inr hp)
        (PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0)
        a ha) := by
  intro a ha
  let ε : ℝ := incrementScale hn p hp hpn Cstar
  let q : ℕ → ℝ := scaledWienerDensity ε a p hp D hD
  let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0
  let omega : ℕ → ℝ := fun j => PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha j
  let b : ℕ → ℝ := fun k => PParabolic.Elliptic.wienerDensity p hp D hD k

  have hqfacts : ∀ k : ℕ, 0 ≤ q k ∧ q k ≤ a ∧ (q k > 0 ↔ b k > 0) := by
    simpa only [q, ε, scaledWienerDensity, b] using
      (scaled_wiener_density_bounds hn p hp hpn Cstar hC).2.2.2 a ha D hD
  have hqnonneg : ∀ k : ℕ, 0 ≤ q k := fun k => (hqfacts k).1
  have hdiscarded : Summable (fun k : ℕ => discardedIncrement p.val q k) :=
    (summable_discarded_increments p.val hp q hqnonneg).2

  intro homega
  have hretained : Summable (fun k : ℕ => retainedIncrement p.val q k) := by
    exact summable_retained_increments hn p hp hpn L Cstar hL hC D hD hDb h0 a ha homega

  have hdecomp (k : ℕ) : q k =
      retainedIncrement p.val q k + discardedIncrement p.val q k := by
    letI teTe2AssemblyDecidable : Decidable (is_retained_clock_index p.val q k) :=
      Classical.propDecidable _
    by_cases hk : is_retained_clock_index p.val q k
    · simp [retainedIncrement, discardedIncrement, hk]
    · simp [retainedIncrement, discardedIncrement, hk]

  have hqsum : Summable q := by
    apply (hretained.add hdiscarded).congr
    intro k
    exact (hdecomp k).symm

  have hscaled : Summable (fun k : ℕ => (ε * a) * b k) := by
    apply hqsum.congr
    intro k
    simp [q, ε, scaledWienerDensity, b]
  have hscale_ne : ε * a ≠ 0 := ne_of_gt (mul_pos
    (scaled_wiener_density_bounds hn p hp hpn Cstar hC).1 ha)
  have hb_sum : Summable b := (summable_mul_left_iff hscale_ne).1 hscaled
  exact hdiv (by simpa only [b] using hb_sum)

end PParabolic.Internal.TierE.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence

end
