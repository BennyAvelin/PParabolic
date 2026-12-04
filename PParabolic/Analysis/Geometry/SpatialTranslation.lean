/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Scaling.Measure
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PParabolic.Regularity.Degenerate.ForcedSpatialTransport
public import PParabolic.Regularity.Hot.Delayed

/-! Translation invariance for spatial measure and space-time geometry. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace PParabolic.Analysis.Comparison
open Set MeasureTheory
/-- (manuscript, `full:thm:weak-harnack`). Spatial translation pulls every
physical ball back to the zero-centered ball of the same radius. -/
theorem preimage_spatialBall_add_left {n : ℕ} (x0 : PParabolic.Space n)
    (r : ℝ) :
    (fun x : PParabolic.Space n => x0 + x) ⁻¹'
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r =
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r := by
  ext x
  change PParabolic.spatialLength (x0 + x - x0) < r ↔
    PParabolic.spatialLength (x - 0) < r
  rw [show x0 + x - x0 = x by abel, sub_zero]

/-- (manuscript, `full:thm:weak-harnack`). Spatial translation pulls every
physical ball cylinder back to its centered counterpart while leaving the time
interval fixed. -/
theorem preimage_spatialBall_prod_Ioo_add_left {n : ℕ} (x0 : PParabolic.Space n)
    (r a b : ℝ) :
    (fun z : PParabolic.Space n × ℝ => (x0 + z.1, z.2)) ⁻¹'
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r ×ˢ Ioo a b) =
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r ×ˢ Ioo a b :=
  PParabolic.Regularity.Internal.LocalEnergy.Weak.spatial_translate_preimage_cylinder x0 r a b

/-- (manuscript, `full:thm:weak-harnack`). The scale-one affine spatial
pushforward transports restricted volume on a zero-centered ball to restricted
volume on the ball with center `x0`. -/
theorem map_volume_restrict_spatialBall_add_left {n : ℕ}
    (x0 : PParabolic.Space n) (r : ℝ) :
    Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1)
      (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r)) =
      volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r) := by
  have hfun : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 =
      (fun x => x0 + x) := by
    funext x
    simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
  have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 ⁻¹'
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r =
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r := by
    rw [hfun]
    exact PParabolic.Analysis.Comparison.preimage_spatialBall_add_left x0 r
  have hmap' := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict
    x0 (R := 1) zero_lt_one (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)
  rw [hpre] at hmap'
  simpa only [one_pow, inv_one, ENNReal.ofReal_one, one_smul] using hmap'

/-- (manuscript, `full:thm:weak-harnack`). Spatial recentering preserves
restricted volume on every space-time product. -/
theorem map_volume_restrict_prod_add_left {n : ℕ}
    (x0 : PParabolic.Space n) (D : Set (PParabolic.Space n)) (I : Set ℝ) :
    Measure.map (fun z : PParabolic.Space n × ℝ => (x0 + z.1, z.2))
      (volume.restrict
        ((fun z : PParabolic.Space n × ℝ => (x0 + z.1, z.2)) ⁻¹' (D ×ˢ I))) =
      volume.restrict (D ×ˢ I) := by
  exact PParabolic.Regularity.Internal.LocalEnergy.Weak.map_spatial_translate_restrict
    x0 (D ×ˢ I)
end PParabolic.Analysis.Comparison

end
