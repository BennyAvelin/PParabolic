/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Capacity.CompactCapacity
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.GeneralReference.OfBall
public import PParabolic.GeneralReference.ParabolicCapacity

import PParabolic.GeneralReference.Capacity.ParabolicCapacityOfBall

/-! Mass identities for the intrinsic capacity of a ball. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open scoped ENNReal

namespace PParabolic.Capacity.Sufficiency

/-- For the
identical intrinsic datum, identify the general-reference ball capacity with
the finite capacity and the embedded counted mass, while retaining the finite
cylinder mass formula. -/
theorem intrinsic_capacity_eq_ball_and_counted_mass {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (T : PParabolic.IntrinsicData n p)
    (a q : ℝ) (ha : 0 < a) (hq : 0 < q) (j : ℕ) :
    let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
    let μ := PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure
      hn p (Or.inr hp) d
    let c := PParabolic.Capacity.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq
    μ (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
      c = (μ (Subtype.val ⁻¹' d.compactSet)).toReal ∧
      0 ≤ c ∧
      PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp)
          (PParabolic.GeneralReference.ofBall d) =
        PParabolic.parabolicCapacity hn p (Or.inr hp) d ∧
      PParabolic.parabolicCapacity hn p (Or.inr hp) d = ENNReal.ofReal c := by
  classical
  dsimp only
  let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  let μ := PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure
    hn p (Or.inr hp) d
  let c := PParabolic.Capacity.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq
  have hmass := PParabolic.Capacity.Internal.Sufficiency.capc_a_finite_cylinder_mass
    hn p (Or.inr hp) T a ha j q hq
  dsimp only at hmass
  have hmass_eq : c = (μ (Subtype.val ⁻¹' d.compactSet)).toReal := by
    change PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a
      hn p (Or.inr hp) T a ha j q hq = _
    exact hmass.2
  have hnonneg : 0 ≤ c := by
    rw [hmass_eq]
    exact ENNReal.toReal_nonneg
  have hball := PParabolic.GeneralReference.parabolicCapacity_ofBall
    hn p (Or.inr hp) d
  have hconsistency := PParabolic.Capacity.Internal.Capacity.compactCapacity_intrinsic_consistency
    hn p (Or.inr hp) T a ha j q hq
  have hfinite_ball : PParabolic.parabolicCapacity hn p (Or.inr hp) d = ENNReal.ofReal c := by
    simpa only [d, c, PParabolic.parabolicCapacity,
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity,
      PParabolic.Capacity.Sufficiency.capc_a] using hconsistency.symm
  exact ⟨hmass.1, hmass_eq, hnonneg, hball, hfinite_ball⟩

end PParabolic.Capacity.Sufficiency

end
