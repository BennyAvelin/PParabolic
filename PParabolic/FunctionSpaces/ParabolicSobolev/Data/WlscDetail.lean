/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.GraphDetail
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.TranslationGradient
public import PParabolic.Analysis.BochnerFoundations.WeakCompactness
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data


@[expose] public section

open MeasureTheory
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Data

noncomputable section

private theorem convexOn_norm_rpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (q : ℝ) (hq : 1 ≤ q) :
    ConvexOn ℝ Set.univ (fun x : E => ‖x‖ ^ q) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
  have hpow_mono : ‖a • x + b • y‖ ^ q ≤
      (a * ‖x‖ + b * ‖y‖) ^ q :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm (le_trans (by norm_num) hq)
  have hpow_convex := (convexOn_rpow hq).2 (norm_nonneg x) (norm_nonneg y) ha hb hab
  have hpow_convex' :
      (a * ‖x‖ + b * ‖y‖) ^ q ≤ a * ‖x‖ ^ q + b * ‖y‖ ^ q := by
    simpa only [smul_eq_mul] using hpow_convex
  exact le_trans hpow_mono hpow_convex'

private theorem wholeSpaceResolvent_sublevel_norm_bound {n : ℕ}
    (p : PParabolic.Exponent) (hn : 1 ≤ n) (lam : ℝ) (hlam : 0 < lam)
    (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n))) :
    ∀ C : ℝ, ∃ K : ℝ, ∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule
      (n := n) p,
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g z ≤ C →
        ‖z‖ ≤ K := by
  intro C
  let Cplus : ℝ := max C 0
  refine ⟨2 + ‖g‖ + (2 + p.val / lam) * Cplus, ?_⟩
  intro z hz
  let a : ℝ := ‖z.val.fst - g‖
  let b : ℝ := ‖z.val.snd‖
  have hCplus : C ≤ Cplus := le_max_left C 0
  have hfunctional :
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g z ≤ Cplus :=
    le_trans hz hCplus
  have hnonnegA : 0 ≤ (1 / 2 : ℝ) * a ^ (2 : ℕ) := by positivity [a]
  have hnonnegB : 0 ≤ lam / p.val * b ^ p.val := by positivity [b, p.pos]
  have hA : (1 / 2 : ℝ) * a ^ (2 : ℕ) ≤
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g z := by
    unfold PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional
    dsimp [a, b]
    linarith [hnonnegB]
  have hB : lam / p.val * b ^ p.val ≤
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g z := by
    unfold PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional
    dsimp [a, b]
    linarith [hnonnegA]
  have ha_sq : a ^ (2 : ℕ) ≤ 2 * Cplus := by
    dsimp [a] at hA
    nlinarith [hA, hfunctional]
  have hp : 0 < p.val := p.pos
  have hcoeff : 0 ≤ p.val / lam := div_nonneg (le_of_lt hp) hlam.le
  have hB_rescale : (p.val / lam) * (lam / p.val * b ^ p.val) = b ^ p.val := by
    field_simp [ne_of_gt hlam, ne_of_gt hp]
  have hb_pow : b ^ p.val ≤ (p.val / lam) * Cplus := by
    calc
      b ^ p.val = (p.val / lam) * (lam / p.val * b ^ p.val) := hB_rescale.symm
      _ ≤ (p.val / lam) * Cplus := mul_le_mul_of_nonneg_left
        (le_trans hB hfunctional) hcoeff
  have ha_nonneg : 0 ≤ a := norm_nonneg _
  have ha_le : a ≤ 1 + 2 * Cplus := by
    have hsimple : a ≤ 1 + a ^ (2 : ℕ) := by nlinarith [sq_nonneg (a - 1 / 2)]
    linarith [hsimple, ha_sq]
  have hb_nonneg : 0 ≤ b := norm_nonneg _
  have hb_le : b ≤ 1 + (p.val / lam) * Cplus := by
    have hpow_nonneg : 0 ≤ b ^ p.val := by positivity [b, p.pos]
    have hsimple : b ≤ 1 + b ^ p.val := by
      by_cases hb1 : b ≤ 1
      · linarith [hpow_nonneg]
      · have hb_gt : 1 ≤ b := le_of_lt (lt_of_not_ge hb1)
        have hb_pow' := Real.self_le_rpow_of_one_le hb_gt (le_of_lt p.one_lt)
        linarith
    linarith [hsimple, hb_pow]
  have hvalue_bound : ‖z.val.fst‖ ≤ a + ‖g‖ := by
    calc
      ‖z.val.fst‖ = ‖(z.val.fst - g) + g‖ := by congr 1; abel
      _ ≤ ‖z.val.fst - g‖ + ‖g‖ := norm_add_le _ _
  have hgraph_norm :=
    (PParabolic.FunctionSpaces.Internal.Resolutivity.Data.wholeSpaceHomogeneousGraph_detail p hn).2.1 z
  rw [hgraph_norm]
  dsimp [a, b] at ha_le hb_le hvalue_bound ⊢
  linarith [ha_le, hb_le, hvalue_bound]

/-- The source resolvent functional is weakly lower semicontinuous on `H_p`,
and every norm sublevel is bounded in the graph norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.Data.wholeSpaceResolventFunctional_wlsc_and_sublevels_bounded {n : ℕ}
    (p : PParabolic.Exponent) (hn : 1 ≤ n) (lam : ℝ) (hlam : 0 < lam)
    (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n))) :
    LowerSemicontinuous
      (fun z : WeakSpace ℝ
          (PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p) =>
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g
          ((toWeakSpace ℝ
            (PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p)).symm z)) ∧
    (∀ C : ℝ, Bornology.IsBounded
      {z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p |
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g z ≤ C}) := by
  let H := PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p
  let A := Lp ℝ 2 (volume : Measure (PParabolic.Space n))
  let B := Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n))
  let f₁C : H →L[ℝ] A :=
    (WithLp.fstL 1 ℝ A B).comp (Submodule.subtypeL H)
  let f₂C : H →L[ℝ] B :=
    (WithLp.sndL 1 ℝ A B).comp (Submodule.subtypeL H)
  have hf₁C : (fun z : H => z.val.fst) = f₁C := by
    funext z
    simp [f₁C]
  have hf₂C : (fun z : H => z.val.snd) = f₂C := by
    funext z
    simp [f₂C]
  have hfst_cont : Continuous (fun z : H => z.val.fst) := by
    rw [hf₁C]
    exact f₁C.continuous
  have hsnd_cont : Continuous (fun z : H => z.val.snd) := by
    rw [hf₂C]
    exact f₂C.continuous
  have hvalue_cont : Continuous (fun z : H => z.val.fst - g) :=
    hfst_cont.sub continuous_const
  have hgrad_norm_cont : Continuous (fun z : H => ‖z.val.snd‖) :=
    continuous_norm.comp hsnd_cont
  have hpval_nonneg : 0 ≤ p.val := le_trans (by norm_num) p.one_lt.le
  have hfunctional_cont :
      Continuous (fun z : H =>
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g z) := by
    unfold PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional
    fun_prop (disch := aesop)
  let f₁lin : H →ₗ[ℝ] A := f₁C.toLinearMap
  let f₂lin : H →ₗ[ℝ] B := f₂C.toLinearMap
  let f₁ : H →ᵃ[ℝ] A :=
    { toFun := fun z => z.val.fst - g
      linear := f₁lin
      map_vadd' := by
        intro z v
        change f₁lin v + f₁lin z - g = f₁lin v + (f₁lin z - g)
        abel }
  let f₂ : H →ᵃ[ℝ] B :=
    { toFun := fun z => z.val.snd
      linear := f₂lin
      map_vadd' := by
        intro z v
        change f₂lin (v + z) = f₂lin v + f₂lin z
        exact f₂lin.map_add v z }
  have hf₁_conv : ConvexOn ℝ Set.univ
      (fun z : H => ‖z.val.fst - g‖ ^ (2 : ℕ)) := by
    have h := ConvexOn.comp_affineMap f₁
      (Wiener.Resolutivity.Data.convexOn_norm_rpow (E := A) 2 (by norm_num))
    simpa [Function.comp_def, f₁] using h
  have hf₂_conv : ConvexOn ℝ Set.univ
      (fun z : H => ‖z.val.snd‖ ^ p.val) := by
    have h := ConvexOn.comp_affineMap f₂
      (Wiener.Resolutivity.Data.convexOn_norm_rpow (E := B) p.val (le_of_lt p.one_lt))
    simpa [Function.comp_def, f₂] using h
  have hf₁_scaled : ConvexOn ℝ Set.univ
      (fun z : H => (1 / 2 : ℝ) * ‖z.val.fst - g‖ ^ (2 : ℕ)) := by
    simpa only [smul_eq_mul] using
      (ConvexOn.smul (c := (1 / 2 : ℝ)) (by norm_num) hf₁_conv)
  have hcoef : 0 ≤ lam / p.val := div_nonneg hlam.le (le_of_lt p.pos)
  have hf₂_scaled : ConvexOn ℝ Set.univ
      (fun z : H => lam / p.val * ‖z.val.snd‖ ^ p.val) := by
    simpa only [smul_eq_mul] using
      (ConvexOn.smul (c := lam / p.val) hcoef hf₂_conv)
  have hfunctional_conv : ConvexOn ℝ Set.univ
      (fun z : H => PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g z) := by
    change ConvexOn ℝ Set.univ (fun z : H =>
      (1 / 2 : ℝ) * ‖z.val.fst - g‖ ^ (2 : ℕ) +
        lam / p.val * ‖z.val.snd‖ ^ p.val)
    exact hf₁_scaled.add hf₂_scaled
  have hlsc := PParabolic.Analysis.Internal.BochnerFoundations.weak_lowerSemicontinuity (X := H)
  refine ⟨hlsc.2 _ hfunctional_cont hfunctional_conv, ?_⟩
  intro C
  rw [Metric.isBounded_iff_subset_closedBall (c := (0 : H))]
  obtain ⟨K, hK⟩ := Wiener.Resolutivity.Data.wholeSpaceResolvent_sublevel_norm_bound p hn lam hlam g C
  refine ⟨K, ?_⟩
  rintro z hz
  simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hK z hz

end

end Wiener.Resolutivity.Data

end
