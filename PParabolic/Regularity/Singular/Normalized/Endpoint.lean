/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Lower.PathOrder
public import PParabolic.Regularity.Singular.Normalized.Constants
public import PParabolic.Analysis.Geometry.EuclideanBall
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! A lower bound on each closed-time slice implies the corresponding canonical
lower bound throughout the specified time interval. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular.Lower

/-- Assuming representative agreement (`hVP`) and the slice lower bound
(`hbound`) through time 6, the canonical lower bound holds at every time in
`[5/4, 5]`, without joint continuity of the solution. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_canonical_bound_of_path_slices (n : ℕ) (p c T : ℝ)
    (hp : p < 2) (hc : 0 ≤ c) (hT : 6 < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) 0 T)
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : AEStronglyMeasurable V (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) 0 T))
    (hVP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
        (P.interior t : PParabolic.Space n → ℝ))
    (hbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val → t.val ≤ 6 →
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2),
        c * (t.val / (2 : ℝ) ^ p) ^ (1 / (2-p)) ≤ P t x)
    (z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) 0 T)
    (hx : z.val.1 ∈ PParabolic.euclideanBall 2) (ht : z.val.2 ∈ Icc (5/4 : ℝ) 5) :
    ((c * (((5/4 : ℝ)/(2 : ℝ)^p) ^ (1/(2-p))) : ℝ) : EReal) ≤
      PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 T) V z := by
  have hUD : PParabolic.euclideanBall (n := n) 2 ⊆ PParabolic.euclideanBall 64 :=
    fun _ h => lt_trans h (by norm_num : (2 : ℝ) < 64)
  have hf : Continuous (fun t : ℝ => c * (t / (2 : ℝ)^p)^(1/(2-p))) :=
    continuous_const.mul ((continuous_id.div_const _).rpow_const
      (fun _ => Or.inr (one_div_pos.mpr (sub_pos.mpr hp)).le))
  have hpoint : z.val ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 2) 0 6 :=
    ⟨hx, by constructor <;> linarith only [ht.1,ht.2]⟩
  have hcanon := PParabolic.Regularity.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf_of_path_slices
    (PParabolic.euclideanBall 64) (PParabolic.euclideanBall 2) (PParabolic.Analysis.isOpen_euclideanBall 2) hUD
    0 T 0 6 le_rfl hT.le P V hV hVP
    (fun t => c * (t/(2:ℝ)^p)^(1/(2-p))) hf
    (fun t h => hbound t h.1 h.2.le) z hpoint
  exact (EReal.coe_le_coe_iff.mpr (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_lower_height_le p c z.val.2 hp hc ht.1)).trans hcanon

end Wiener.LocalEnergy.Singular.Lower
