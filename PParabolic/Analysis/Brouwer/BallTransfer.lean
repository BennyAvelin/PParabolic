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

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.norm_radial_linearEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) (x : E) :
    ‖(‖x‖ / ‖L x‖) • L x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp only [hx, map_zero, smul_zero, norm_zero]
  have hLx : 0 < ‖L x‖ := norm_pos_iff.mpr (L.map_ne_zero_iff.mpr hx)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg x) hLx.le),
    div_mul_cancel₀ _ (ne_of_gt hLx)]

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.continuous_radial_linearEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) :
    Continuous (fun x => (‖x‖ / ‖L x‖) • L x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    change Filter.Tendsto (fun x => (‖x‖ / ‖L x‖) • L x) (nhds 0)
      (nhds ((‖(0 : E)‖ / ‖L 0‖) • L 0))
    simp only [map_zero, smul_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [PParabolic.Analysis.Internal.Analysis.Brouwer.norm_radial_linearEquiv L, norm_zero] using (continuous_norm.tendsto (0 : E))
  · exact (continuous_norm.continuousAt.div L.continuous.continuousAt.norm
      (norm_ne_zero_iff.mpr (L.map_ne_zero_iff.mpr hx))).smul L.continuous.continuousAt

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.radial_linearEquiv_inverse
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) (x : E) :
    let y := (‖x‖ / ‖L x‖) • L x
    (‖y‖ / ‖L.symm y‖) • L.symm y = x := by
  dsimp only
  by_cases hx : x = 0
  · simp only [hx, map_zero, smul_zero]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hLx : 0 < ‖L x‖ := norm_pos_iff.mpr (L.map_ne_zero_iff.mpr hx)
  have hk : 0 < ‖x‖ / ‖L x‖ := div_pos hnx hLx
  rw [PParabolic.Analysis.Internal.Analysis.Brouwer.norm_radial_linearEquiv L, map_smul, L.symm_apply_apply, norm_smul,
    Real.norm_eq_abs, abs_of_pos hk, smul_smul]
  have hc : (‖x‖ / ((‖x‖ / ‖L x‖) * ‖x‖)) * (‖x‖ / ‖L x‖) = 1 := by
    field_simp
  rw [hc, one_smul]

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.exists_norm_preserving_homeomorph
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) :
    ∃ H : E ≃ₜ F, ∀ x, ‖H x‖ = ‖x‖ := by
  let H : E ≃ₜ F :=
    { toFun := fun x => (‖x‖ / ‖L x‖) • L x
      invFun := fun y => (‖y‖ / ‖L.symm y‖) • L.symm y
      left_inv := PParabolic.Analysis.Internal.Analysis.Brouwer.radial_linearEquiv_inverse L
      right_inv := by
        intro y
        simpa only [ContinuousLinearEquiv.symm_symm] using PParabolic.Analysis.Internal.Analysis.Brouwer.radial_linearEquiv_inverse L.symm y
      continuous_toFun := PParabolic.Analysis.Internal.Analysis.Brouwer.continuous_radial_linearEquiv L
      continuous_invFun := PParabolic.Analysis.Internal.Analysis.Brouwer.continuous_radial_linearEquiv L.symm }
  exact ⟨H, PParabolic.Analysis.Internal.Analysis.Brouwer.norm_radial_linearEquiv L⟩

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.nonempty_closedBall_homeomorph
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (c : E) (ρ : ℝ) (hρ : 0 < ρ) :
    Nonempty ((closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) ≃ₜ
      (closedBall c ρ)) := by
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp only [finrank_euclideanSpace_fin])
  obtain ⟨H, hH⟩ := PParabolic.Analysis.Internal.Analysis.Brouwer.exists_norm_preserving_homeomorph L
  let G := H.trans ((Homeomorph.smulOfNeZero ρ (ne_of_gt hρ)).trans (Homeomorph.addLeft c))
  refine ⟨G.subtype (fun x => ?_)⟩
  change x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 ↔
    c + ρ • H x ∈ closedBall c ρ
  simp only [mem_closedBall, dist_eq_norm, sub_zero, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos hρ, hH]
  constructor <;> intro hh <;> nlinarith only [hh, hρ]

end Wiener.Analysis.Brouwer
