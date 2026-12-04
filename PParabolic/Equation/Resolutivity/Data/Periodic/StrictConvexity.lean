/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Resolutivity.Data.Periodic.Minimum
public import PParabolic.FunctionSpaces.Sobolev.Periodic.WeakGradientLocal
public import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

open Set
open scoped ENNReal

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic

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

private theorem norm_sq_convex_combination {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) (a b : ℝ) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ (2 : ℕ) =
      a * ‖x‖ ^ (2 : ℕ) + b * ‖y‖ ^ (2 : ℕ) -
        (a * b) * ‖x - y‖ ^ (2 : ℕ) := by
  rw [← real_inner_self_eq_norm_sq (a • x + b • y),
    ← real_inner_self_eq_norm_sq x, ← real_inner_self_eq_norm_sq y,
    ← real_inner_self_eq_norm_sq (x - y)]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_eq_mul]
  rw [real_inner_comm y x]
  linear_combination (a * inner ℝ x x + b * inner ℝ y y) * hab

set_option maxHeartbeats 1000000 in
theorem energy_strictConvex {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (p : Exponent)
    {lam : ℝ} (hlam : 0 < lam) (g : ValueL2 n ℓ) :
    StrictConvexOn ℝ univ (energy (p := p) lam g) := by
  let fValue2 : Graph n ℓ p →L[ℝ] ValueL2 n ℓ :=
    (WithLp.sndL 1 ℝ (GradientLp n ℓ p) (ValueL2 n ℓ)).comp
      ((WithLp.sndL 1 ℝ (ValueLp n ℓ p)
        (WithLp 1 (GradientLp n ℓ p × ValueL2 n ℓ))).comp
        (Graph n ℓ p).subtypeL)
  let fGradient : Graph n ℓ p →L[ℝ] GradientLp n ℓ p :=
    (WithLp.fstL 1 ℝ (GradientLp n ℓ p) (ValueL2 n ℓ)).comp
      ((WithLp.sndL 1 ℝ (ValueLp n ℓ p)
        (WithLp 1 (GradientLp n ℓ p × ValueL2 n ℓ))).comp
        (Graph n ℓ p).subtypeL)
  have hfValue2 : (fun z : Graph n ℓ p => value2 z) = fValue2 := by
    funext z
    simp [fValue2, value2]
  have hfGradient : (fun z : Graph n ℓ p => gradient z) = fGradient := by
    funext z
    simp [fGradient, gradient]
  let fResidualLin : Graph n ℓ p →ₗ[ℝ] ValueL2 n ℓ := fValue2.toLinearMap
  let fResidual : Graph n ℓ p →ᵃ[ℝ] ValueL2 n ℓ :=
    { toFun := fun z => value2 z - g
      linear := fResidualLin
      map_vadd' := by
        intro z v
        change fResidualLin v + fResidualLin z - g = fResidualLin v + (fResidualLin z - g)
        abel }
  let fGradientAff : Graph n ℓ p →ᵃ[ℝ] GradientLp n ℓ p :=
    { toFun := gradient
      linear := fGradient.toLinearMap
      map_vadd' := by
        intro z v
        change fGradient.toLinearMap (v + z) =
          fGradient.toLinearMap v + fGradient.toLinearMap z
        exact fGradient.toLinearMap.map_add v z }
  have hGradientConv : ConvexOn ℝ univ
      (fun z : Graph n ℓ p => ‖gradient z‖ ^ p.val) := by
    have h := ConvexOn.comp_affineMap fGradientAff
      (convexOn_norm_rpow (E := GradientLp n ℓ p) p.val (le_of_lt p.one_lt))
    simpa [Function.comp_def, fGradientAff] using h
  have hcoef : 0 < lam / p.val := div_pos hlam p.pos
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  let A : ValueL2 n ℓ := value2 x - g
  let B : ValueL2 n ℓ := value2 y - g
  have hAB : A ≠ B := by
    intro heq
    have hvalue : value2 x = value2 y := by
      have h := congrArg (fun z : ValueL2 n ℓ => z + g) heq
      simpa [A, B] using h
    exact hxy (graph_ext_value2 hvalue)
  have hResidualCombo : value2 (a • x + b • y) - g = a • A + b • B := by
    change fResidual (a • x + b • y) = a • fResidual x + b • fResidual y
    rw [Convex.combo_affine_apply hab]
  have hResidualStrict :
      ‖value2 (a • x + b • y) - g‖ ^ (2 : ℕ) <
        a * ‖value2 x - g‖ ^ (2 : ℕ) + b * ‖value2 y - g‖ ^ (2 : ℕ) := by
    rw [hResidualCombo, norm_sq_convex_combination A B a b hab]
    have hdiff : A - B ≠ 0 := sub_ne_zero.mpr hAB
    have hdiffPos : 0 < ‖A - B‖ ^ (2 : ℕ) := by
      exact sq_pos_of_pos (norm_pos_iff.mpr hdiff)
    have habPos : 0 < a * b := mul_pos ha hb
    nlinarith [mul_pos habPos hdiffPos]
  have hGradientLe := hGradientConv.2 (mem_univ x) (mem_univ y) ha.le hb.le hab
  have hGradientWeighted :
      lam / p.val * ‖gradient (a • x + b • y)‖ ^ p.val ≤
        lam / p.val *
          (a * ‖gradient x‖ ^ p.val + b * ‖gradient y‖ ^ p.val) :=
    mul_le_mul_of_nonneg_left hGradientLe (le_of_lt hcoef)
  calc
    energy lam g (a • x + b • y) =
        (1 / 2 : ℝ) * ‖value2 (a • x + b • y) - g‖ ^ (2 : ℕ) +
          lam / p.val * ‖gradient (a • x + b • y)‖ ^ p.val :=
      energy_eq_norms lam g (a • x + b • y)
    _ < (1 / 2 : ℝ) *
          (a * ‖value2 x - g‖ ^ (2 : ℕ) + b * ‖value2 y - g‖ ^ (2 : ℕ)) +
          lam / p.val *
            (a * ‖gradient x‖ ^ p.val + b * ‖gradient y‖ ^ p.val) :=
      add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left hResidualStrict (by norm_num)) hGradientWeighted
    _ = a * ((1 / 2 : ℝ) * ‖value2 x - g‖ ^ (2 : ℕ) +
          lam / p.val * ‖gradient x‖ ^ p.val) +
        b * ((1 / 2 : ℝ) * ‖value2 y - g‖ ^ (2 : ℕ) +
          lam / p.val * ‖gradient y‖ ^ p.val) := by ring
    _ = a * energy lam g x + b * energy lam g y := by
      rw [← energy_eq_norms lam g x, ← energy_eq_norms lam g y]

theorem existsUnique_torus_minimizer {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (p : Exponent)
    {lam : ℝ} (hlam : 0 < lam) (g : ValueL2 n ℓ) :
    ∃! u : Graph n ℓ p, Minimizes lam g u := by
  obtain ⟨u, hu⟩ := exists_torus_minimizer p hlam g
  refine ⟨u, hu, ?_⟩
  intro v hv
  by_contra hne
  have hne' : u ≠ v := by
    intro huv
    exact hne huv.symm
  have hvalues : energy lam g u = energy lam g v := le_antisymm (hu v) (hv u)
  let midpoint : Graph n ℓ p := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  have hstrict := (energy_strictConvex p hlam g).2 (mem_univ u) (mem_univ v)
    hne' (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : 0 < (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1)
  have hmin : energy lam g u ≤ energy lam g midpoint := hu midpoint
  have hlt : energy lam g midpoint < energy lam g midpoint := by
    calc
      energy lam g midpoint <
          (1 / 2 : ℝ) * energy lam g u + (1 / 2 : ℝ) * energy lam g v := by
        simpa [midpoint, smul_eq_mul] using hstrict
      _ = energy lam g u := by rw [hvalues]; ring
      _ ≤ energy lam g midpoint := hmin
  exact (lt_irrefl _ hlt)

end PParabolic.Equation.Internal.Resolutivity.Periodic

end
