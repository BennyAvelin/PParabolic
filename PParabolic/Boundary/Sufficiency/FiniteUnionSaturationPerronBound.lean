/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Supersolutions.Properties
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
open Set Wiener

namespace Wiener.Sufficiency

attribute [local instance] Classical.propDecidable

/-- The cap used in the finite-union saturation proof is still an admissible
nonnegative majorant of the literal obstacle `H 1_K`, and it is pointwise at
most `H`. This applies the finite-union saturation result to any such majorant.
-/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.finiteUnionSaturation_perronCapUseSite {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (K : Set (PParabolic.Space n × ℝ)) (H : ℝ) (hH : 0 ≤ H)
    (v : PParabolic.Space n × ℝ → EReal)
    (hv : PParabolic.IsSuperparabolic p U v)
    (hv0 : ∀ z ∈ U, (0 : EReal) ≤ v z)
    (hvK : ∀ z ∈ U,
      ((if z ∈ K then H else 0 : ℝ) : EReal) ≤ v z) :
    (fun z => min (v z) (H : EReal)) ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p U (fun z => if z ∈ K then H else 0) ∧
      ∀ z ∈ U, min (v z) (H : EReal) ≤ (H : EReal) := by
  have _hstandingDimension : 2 ≤ n := hn
  let obstacle : PParabolic.Space n × ℝ → ℝ := fun z => if z ∈ K then H else 0
  have hH0 : (0 : EReal) ≤ (H : EReal) := EReal.coe_le_coe_iff.mpr hH
  have hconstant : PParabolic.IsSuperparabolic p U (fun _ => (H : EReal)) :=
    PParabolic.IsSuperparabolic.const p U hU H
  have hminimum :=
    (PParabolic.Supersolutions.Internal.Comparison.minimum_sign_and_constants p U hU).1 v
      (fun _ => (H : EReal)) hv hconstant
  refine ⟨?_, ?_⟩
  · change PParabolic.IsSuperparabolic p U (fun z => min (v z) (H : EReal)) ∧
      ∀ z ∈ U,
        (0 : EReal) ≤ min (v z) (H : EReal) ∧
          (obstacle z : EReal) ≤ min (v z) (H : EReal)
    refine ⟨hminimum, ?_⟩
    intro z hz
    have hz0 := hv0 z hz
    refine ⟨le_min hz0 hH0, ?_⟩
    by_cases hzK : z ∈ K
    · have hvzH : (H : EReal) ≤ v z := by
        simpa [hzK] using hvK z hz
      have hcap : min (v z) (H : EReal) = (H : EReal) := min_eq_right hvzH
      simpa [obstacle, hzK] using le_of_eq hcap.symm
    · simpa [obstacle, hzK] using le_min hz0 hH0
  · intro z _hz
    exact min_le_right _ _

end Wiener.Sufficiency
end
