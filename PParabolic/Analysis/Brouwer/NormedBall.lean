/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

public import PParabolic.Analysis.Brouwer.ClosedBall
public import PParabolic.Analysis.Brouwer.BallTransfer
namespace Wiener
end Wiener
namespace Wiener.Analysis
end Wiener.Analysis
namespace Wiener.Analysis.Brouwer
end Wiener.Analysis.Brouwer


public section

open scoped ContDiff

open Set Metric MeasureTheory

namespace Wiener.Analysis.Brouwer

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.exists_continuous_unit_ball_clamp
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ p : E → closedBall (0 : E) 1, Continuous p ∧ ∀ x (hx : x ∈ closedBall (0 : E) 1), p x = ⟨x, hx⟩ := by
  let v : E → E := fun x => (max 1 ‖x‖)⁻¹ • x
  have hpos : ∀ x : E, 0 < max 1 ‖x‖ := fun x => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hin : ∀ x : E, v x ∈ closedBall (0 : E) 1 := by
    intro x
    rw [mem_closedBall, dist_zero_right]
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos x)), ← div_eq_inv_mul]
    exact (div_le_one (hpos x)).mpr (le_max_right _ _)
  let p : E → closedBall (0 : E) 1 := fun x => ⟨v x, hin x⟩
  refine ⟨p, ?_, ?_⟩
  · exact (((continuous_const.max continuous_norm).inv₀ (fun x => ne_of_gt (hpos x))).smul continuous_id).subtype_mk hin
  · intro x hx
    apply Subtype.ext
    have hx1 : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    simp only [p, v, max_eq_left hx1, inv_one, one_smul]

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.exists_fixed_point_closedBall
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (c : E) (ρ : ℝ) (hρ : 0 ≤ ρ) (f : E → E)
    (hf : ContinuousOn f (closedBall c ρ))
    (hm : Set.MapsTo f (closedBall c ρ) (closedBall c ρ)) :
    ∃ x ∈ closedBall c ρ, f x = x := by
  by_cases hzero : ρ = 0
  · subst ρ
    refine ⟨c, by simp only [mem_closedBall, dist_self, le_refl], ?_⟩
    simpa only [closedBall_zero, mem_singleton_iff] using hm (by simp only [mem_closedBall, dist_self, le_refl])
  have hpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hzero)
  obtain ⟨H⟩ := PParabolic.Analysis.Internal.Analysis.Brouwer.nonempty_closedBall_homeomorph E c ρ hpos
  let F : closedBall c ρ → closedBall c ρ := fun x => ⟨f x.val, hm x.property⟩
  have hF : Continuous F := (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _
  obtain ⟨p, hp, hpfix⟩ := PParabolic.Analysis.Internal.Analysis.Brouwer.exists_continuous_unit_ball_clamp (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  let g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun x => (H.symm (F (H (p x)))).val
  have hg : Continuous g := continuous_subtype_val.comp
    (H.symm.continuous.comp (hF.comp (H.continuous.comp hp)))
  have hgm : MapsTo g (closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) (closedBall 0 1) :=
    fun x _ => (H.symm (F (H (p x)))).property
  obtain ⟨x, hx, hgx⟩ := PParabolic.Analysis.Internal.Analysis.Brouwer.exists_fixed_point_unitBall_euclidean (Module.finrank ℝ E) g hg.continuousOn hgm
  have he : H.symm (F (H ⟨x, hx⟩)) = ⟨x, hx⟩ := by
    apply Subtype.ext
    simpa only [g, hpfix x hx] using hgx
  have he' := congrArg H he
  rw [H.apply_symm_apply] at he'
  refine ⟨(H ⟨x, hx⟩).val, (H ⟨x, hx⟩).property, ?_⟩
  exact congrArg Subtype.val he' 

end Wiener.Analysis.Brouwer
