/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open Filter
open scoped Topology

private theorem rotheMintyWeakSequenceBound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (y : ℕ → Y) (v : Y)
    (hy : ∀ L : StrongDual ℝ Y, Tendsto (fun k => L (y k)) atTop (𝓝 (L v))) :
    ∃ C : ℝ, ∀ k, ‖y k‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun k => NormedSpace.inclusionInDoubleDual ℝ Y (y k))
    (fun L => by
      obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hy L)).exists_norm_le
      exact ⟨C, fun k => hC _ (Set.mem_range_self k)⟩)
  refine ⟨C, fun k => ?_⟩
  have hk := hC k
  change ‖(NormedSpace.inclusionInDoubleDualLi ℝ : Y →ₗᵢ[ℝ] _) (y k)‖ ≤ C at hk
  simpa only [LinearIsometry.norm_map] using hk

/-- Strong convergence in the first argument and weak convergence in the second
imply convergence of their bilinear pairing. -/
private theorem rotheMintyStrongWeakPairing
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : Y →L[ℝ] Z →L[ℝ] ℝ) (x : ℕ → Y) (y : ℕ → Z) (u : Y) (v : Z)
    (hx : Tendsto x atTop (𝓝 u))
    (hy : ∀ L : StrongDual ℝ Z, Tendsto (fun k => L (y k)) atTop (𝓝 (L v))) :
    Tendsto (fun k => B (x k) (y k)) atTop (𝓝 (B u v)) := by
  obtain ⟨C, hC⟩ := rotheMintyWeakSequenceBound y v hy
  have hu : Tendsto (fun k => (‖B‖ * ‖x k - u‖) * C) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero, zero_mul] using
      (((hx.sub_const u).norm).const_mul ‖B‖).mul_const C
  have he : Tendsto (fun k => B (x k) (y k) - B u (y k)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun k => ?_) hu
    have hEq : B (x k) (y k) - B u (y k) = B (x k - u) (y k) := by
      rw [map_sub, _root_.sub_apply]
    rw [hEq]
    exact ((B (x k - u)).le_opNorm (y k)).trans
      ((mul_le_mul_of_nonneg_right (B.le_opNorm (x k - u)) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hC k) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
  simpa only [zero_add, sub_add_cancel] using he.add (hy (B u))

/-- Assuming weak convergence of `uN` and `bN` (`hu`, `hb`), pointwise
convergence of `vN` and `cN` (`hv`, `hc`), nonnegative comparisons (`hm`), and
the diagonal limsup bound (`hdiag`), the full Minty variational inequality
holds. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_averaged_minty_variational
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : X →L[ℝ] Y →L[ℝ] ℝ) (F : X → Y)
    (uN : ℕ → X) (bN : ℕ → Y) (u : X) (b : Y)
    (vN : X → ℕ → X) (cN : X → ℕ → Y)
    (hu : ∀ L : StrongDual ℝ X, Tendsto (fun j => L (uN j)) atTop (𝓝 (L u)))
    (hb : ∀ L : StrongDual ℝ Y, Tendsto (fun j => L (bN j)) atTop (𝓝 (L b)))
    (hv : ∀ v, Tendsto (vN v) atTop (𝓝 v))
    (hc : ∀ v, Tendsto (cN v) atTop (𝓝 (F v)))
    (hm : ∀ v j, 0 ≤ P (uN j-vN v j) (bN j-cN v j))
    (hdiag : ∀ eps : ℝ, 0 < eps → ∀ᶠ j in atTop, P (uN j) (bN j) ≤ P u b+eps) :
    ∀ v : X, 0 ≤ P (u-v) (b-F v) := by
  intro v
  have h1 := Wiener.Resolutivity.Obstacle.rotheMintyStrongWeakPairing P (vN v) bN v b (hv v) hb
  have h2 := Wiener.Resolutivity.Obstacle.rotheMintyStrongWeakPairing P.flip (cN v) uN (F v) u (hc v) hu
  have hpcont : Continuous (fun z : X × Y => P z.1 z.2) :=
    (P.continuous.comp continuous_fst).clm_apply continuous_snd
  have h3 : Tendsto (fun j => P (vN v j) (cN v j)) atTop (𝓝 (P v (F v))) :=
    (hpcont.tendsto (v, F v)).comp ((hv v).prodMk_nhds (hc v))
  have hcross := (h1.add h2).sub h3
  have hle (eps : ℝ) (heps : 0 < eps) : P v b+P u (F v)-P v (F v) ≤ P u b+eps := by
    apply le_of_tendsto hcross
    filter_upwards [hdiag eps heps] with j hj
    have h := hm v j
    simp only [map_sub, sub_apply] at h
    change P (vN v j) (bN j)+P (uN j) (cN v j)-P (vN v j) (cN v j) ≤ P u b+eps
    linarith only [h, hj]
  have h := le_of_forall_pos_le_add hle
  simp only [map_sub, sub_apply]
  linarith only [h]

/-- Assuming the pairing separates points (`hinj`), `F` is continuous (`hF`),
and the variational inequality holds (`hvi`), the directional inequalities
hold and `b = F u`. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_minty_of_variational
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : X →L[ℝ] Y →L[ℝ] ℝ)
    (hinj : ∀ a b : Y, (∀ x : X, P x a = P x b) → a = b)
    (F : X → Y) (hF : Continuous F) (u : X) (b : Y)
    (hvi : ∀ v : X, 0 ≤ P (u-v) (b-F v)) :
    (∀ x : X, ∀ lam : ℝ, 0 < lam → 0 ≤ P x (b-F (u-lam • x))) ∧
    (∀ x : X, 0 ≤ P x (b-F u)) ∧ b = F u := by
  have hdir (x : X) (lam : ℝ) (hlam : 0 < lam) :
      0 ≤ P x (b-F (u-lam • x)) := by
    have h := hvi (u-lam • x)
    have he : u-(u-lam • x) = lam • x := by module
    rw [he, map_smul, smul_apply, smul_eq_mul] at h
    exact (mul_nonneg_iff_of_pos_left hlam).mp h
  have hzero (x : X) : 0 ≤ P x (b-F u) := by
    let t : ℕ → ℝ := fun k => 1 / ((k : ℝ)+1)
    have htpos (k : ℕ) : 0 < t k := by dsimp [t]; positivity
    have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hw : Tendsto (fun k => u-t k • x) atTop (𝓝 u) := by
      simpa only [zero_smul, sub_zero] using
        (tendsto_const_nhds (x := u)).sub (ht.smul_const x)
    have hf := (hF.tendsto u).comp hw
    have hp : Tendsto (fun k => P x (b-F (u-t k • x))) atTop (𝓝 (P x (b-F u))) :=
      ((P x).continuous.tendsto (b-F u)).comp (tendsto_const_nhds.sub hf)
    exact ge_of_tendsto hp (Eventually.of_forall fun k => hdir x (t k) (htpos k))
  refine ⟨hdir, hzero, hinj b (F u) ?_⟩
  intro x
  have hpos := hzero x
  have hneg := hzero (-x)
  simp only [map_neg, neg_apply, map_sub] at hneg hpos
  linarith only [hpos, hneg]
end Wiener.Resolutivity.Obstacle
end
