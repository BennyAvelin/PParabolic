/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.Normalized
public import PParabolic.Regularity.Singular.Lower.PathOrder
public import PParabolic.Regularity.Singular.Normalized.Constants
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Singular
end Wiener.Reception.Singular


/-! Full-neighborhood canonical lower bound from shifted actual H-slice bounds. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Reception.Singular
open Evolution LocalEnergy.Singular.Lower

theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.canonical_lower_of_shifted_slices {n : ℕ} (p c t0 : ℝ)
    (hp : p < 2) (hc : 0 ≤ c) (ht0 : t0 ∈ Icc (-9/2 : ℝ) (-3/2 : ℝ))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) 1) (U : PParabolic.Space n × ℝ → ℝ)
    (hU : AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
        (u.interior t : PParabolic.Space n → ℝ))
    (hbound : ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, s.val ∈ Ioo t0 1 →
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2),
        c*((s.val-t0)/(2:ℝ)^p)^(1/(2-p)) ≤ u s x)
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta < 1/4)
    (y : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) (-5) 1)
    (hyx : y.val.1 ∈ PParabolic.euclideanBall 2) (hyt : y.val.2 = -eta) :
    ((c*(((5/4:ℝ)/(2:ℝ)^p)^(1/(2-p))) : ℝ) : EReal) ≤
      PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) (-5) 1) U y := by
  have hsub : PParabolic.euclideanBall (n := n) 2 ⊆ PParabolic.euclideanBall 64 :=
    fun _ hx => hx.trans (by norm_num : (2:ℝ)<64)
  have hf : Continuous (fun s : ℝ => c*((s-t0)/(2:ℝ)^p)^(1/(2-p))) :=
    continuous_const.mul (((continuous_id.sub continuous_const).div_const _).rpow_const
      (fun _ => Or.inr (one_div_pos.mpr (sub_pos.mpr hp)).le))
  have hpoint : y.val ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 2) t0 1 := by
    refine ⟨hyx,?_⟩
    rw [hyt]
    constructor <;> linarith only [ht0.2,heta0,heta1]
  have hcanonical := PParabolic.Regularity.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf_of_path_slices
    (PParabolic.euclideanBall 64) (PParabolic.euclideanBall 2) (PParabolic.Analysis.isOpen_euclideanBall 2) hsub
    (-5) 1 t0 1 (by linarith only [ht0.1]) le_rfl u U hU hshare
    (fun s => c*((s-t0)/(2:ℝ)^p)^(1/(2-p))) hf hbound y hpoint
  apply le_trans _ hcanonical
  apply EReal.coe_le_coe_iff.mpr
  apply PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_lower_height_le p c (y.val.2-t0) hp hc
  rw [hyt]
  linarith only [ht0.2,heta1]

end Wiener.Reception.Singular
