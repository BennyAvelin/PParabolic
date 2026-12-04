/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.SobolevClass
end Wiener.SobolevClass


/-! The original full Sobolev lifting produces its actual joint rough gradient.
No zero trace or selected pointwise gradient is an additional premise. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace Wiener.SobolevClass
variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}

/-- The literal Euclidean-gradient projection on full Sobolev classes. -/
def _root_.PParabolic.Sobolev.gradientContinuousLinearMap : PParabolic.Sobolev p ho →L[ℝ] PParabolic.FunctionSpaces.GradientLp p D :=
  LinearMap.mkContinuous
    { toFun z := z.val.snd
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 (fun z => by
      change ‖z.val.snd‖ ≤ 1 * ‖z.val‖
      rw [one_mul]
      exact WithLp.norm_snd_le _ z.val)

@[simp] theorem _root_.PParabolic.Sobolev.gradientContinuousLinearMap_apply (z : PParabolic.Sobolev p ho) :
    PParabolic.Sobolev.gradientContinuousLinearMap z = z.val.snd := rfl

end Wiener.SobolevClass

namespace Wiener.Replacement
open Evolution
variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}
  {b T : ℝ}

/-- Full Bochner Sobolev membership produces one genuine joint Lp gradient class
and its original physical gradient sections on a common full-measure time set. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Replacement.exists_full_joint_gradient (hb : Bornology.IsBounded D)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho) (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => a (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).val.snd := by
  have hg : MemLp (fun t => (z t).val.snd) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.Sobolev.gradientContinuousLinearMap (p := p) (ho := ho)).comp_memLp' hz
  obtain ⟨e, _, he⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T (E := PParabolic.HilbertVec n) p
  let a := e.symm (hg.toLp (fun t => (z t).val.snd))
  refine ⟨a, ?_⟩
  filter_upwards [he (hg.toLp (fun t => (z t).val.snd)), hg.coeFn_toLp]
    with t ht hgt
  rw [hgt] at ht
  exact ht.symm

end Wiener.Replacement
