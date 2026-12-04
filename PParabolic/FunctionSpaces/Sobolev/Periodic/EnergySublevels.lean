/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.GraphPoincare
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

open MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Periodic

def energy {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (lam : ℝ) (g : ValueL2 n ℓ) (u : Graph n ℓ p) : ℝ :=
  (1 / 2 : ℝ) *
      (∫ z, |value2 u z - g z| ^ (2 : ℕ) ∂torusVolume n ℓ) +
    (lam / p.val) *
      (∫ z, ‖gradient u z‖ ^ p.val ∂torusVolume n ℓ)

private theorem valueL2_norm_sq_integral_energy {n : ℕ} {ℓ : ℝ}
    [Fact (0 < ℓ)] (v : ValueL2 n ℓ) :
    (∫ z, |v z| ^ (2 : ℕ) ∂torusVolume n ℓ) = ‖v‖ ^ (2 : ℕ) := by
  have hnorm : ‖v‖ =
      (∫ z, |v z| ^ (2 : ℝ) ∂torusVolume n ℓ) ^ (1 / 2 : ℝ) := by
    rw [Lp.norm_def, MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
      (Lp.memLp v)]
    rw [ENNReal.toReal_ofReal]
    · norm_num
    · have hI : 0 ≤ ∫ z, ‖v z‖ ^ (2 : ℝ) ∂torusVolume n ℓ :=
        integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => by positivity)
      exact Real.rpow_nonneg hI _
  have hint : (∫ z, |v z| ^ (2 : ℝ) ∂torusVolume n ℓ) =
      ∫ z, |v z| ^ (2 : ℕ) ∂torusVolume n ℓ := by
    apply integral_congr_ae
    filter_upwards with z
    simpa using (Real.rpow_natCast (|v z|) 2)
  rw [hint] at hnorm
  have hI : 0 ≤ ∫ z, |v z| ^ (2 : ℕ) ∂torusVolume n ℓ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => by positivity)
  have hsqrt : Real.sqrt (∫ z, |v z| ^ (2 : ℕ) ∂torusVolume n ℓ) = ‖v‖ := by
    have hs := hnorm.symm
    rw [← Real.sqrt_eq_rpow] at hs
    exact hs
  calc
    (∫ z, |v z| ^ (2 : ℕ) ∂torusVolume n ℓ) =
        Real.sqrt (∫ z, |v z| ^ (2 : ℕ) ∂torusVolume n ℓ) ^ 2 := by
          symm
          exact Real.sq_sqrt hI
    _ = ‖v‖ ^ 2 := by rw [hsqrt]

private theorem gradient_norm_rpow_integral_energy {n : ℕ} {ℓ : ℝ}
    [Fact (0 < ℓ)] {p : Exponent} (u : Graph n ℓ p) :
    ‖gradient u‖ ^ p.val =
      ∫ z, ‖gradient u z‖ ^ p.val ∂torusVolume n ℓ := by
  let I : ℝ := ∫ z, ‖gradient u z‖ ^ p.val ∂torusVolume n ℓ
  have hI : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => by positivity)
  have hformula := MemLp.eLpNorm_eq_integral_rpow_norm
      (ne_of_gt (ENNReal.ofReal_pos.mpr p.pos)) ENNReal.ofReal_ne_top
      (Lp.memLp (gradient u))
  conv at hformula =>
    rhs
    simp only [ENNReal.toReal_ofReal (le_of_lt p.pos)]
  have hformula' : eLpNorm (gradient u) p.q (torusVolume n ℓ) =
      ENNReal.ofReal (I ^ (1 / p.val)) := by
    simpa [Exponent.q, I, one_div] using hformula
  have hnorm : ‖gradient u‖ = I ^ (1 / p.val) := by
    rw [Lp.norm_def, hformula', ENNReal.toReal_ofReal (Real.rpow_nonneg hI _)]
  rw [hnorm]
  rw [← Real.rpow_mul hI]
  have hexp : (1 / p.val) * p.val = 1 := by field_simp [ne_of_gt p.pos]
  rw [hexp, Real.rpow_one]

theorem energy_eq_norms {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (lam : ℝ) (g : ValueL2 n ℓ) (u : Graph n ℓ p) :
    energy lam g u = (1 / 2 : ℝ) * ‖value2 u - g‖ ^ (2 : ℕ) +
      (lam / p.val) * ‖gradient u‖ ^ p.val := by
  have hres :
      (∫ z, |value2 u z - g z| ^ (2 : ℕ) ∂torusVolume n ℓ) =
        ‖value2 u - g‖ ^ (2 : ℕ) := by
    calc
      (∫ z, |value2 u z - g z| ^ (2 : ℕ) ∂torusVolume n ℓ) =
          ∫ z, |(value2 u - g) z| ^ (2 : ℕ) ∂torusVolume n ℓ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub (value2 u) g] with z hz
        simpa [Pi.sub_apply] using congrArg (fun x : ℝ => |x| ^ (2 : ℕ)) hz.symm
      _ = ‖value2 u - g‖ ^ (2 : ℕ) := valueL2_norm_sq_integral_energy (value2 u - g)
  simp only [energy]
  rw [hres, gradient_norm_rpow_integral_energy]

theorem graph_energy_sublevel_bound {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    {lam : ℝ} (hlam : 0 < lam) (g : ValueL2 n ℓ) (M : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u : Graph n ℓ p, energy lam g u ≤ M → ‖u‖ ≤ R := by
  let M0 : ℝ := max M 0
  let G : ℝ := ((p.val / lam) * M0) ^ (1 / p.val)
  let B : ℝ := Real.sqrt (2 * M0) + ‖g‖
  let m : ℝ := ℓ ^ n
  let V : ℝ := ((n : ℝ) * ℓ) * G + (m ^ (1 / p.val - (1 / 2 : ℝ))) * B
  let R : ℝ := V + G + B
  have hM0 : 0 ≤ M0 := by simp [M0]
  have hMle : M ≤ M0 := by simp [M0]
  have hGnonneg : 0 ≤ G := by
    have hbase : 0 ≤ (p.val / lam) * M0 :=
      mul_nonneg (div_nonneg (le_of_lt p.pos) hlam.le) hM0
    dsimp [G]
    exact Real.rpow_nonneg hbase _
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    positivity
  have hmpos : 0 < m := by
    dsimp [m]
    exact pow_pos Fact.out n
  have hμfinite : IsFiniteMeasure (torusVolume n ℓ) := by
    refine ⟨?_⟩
    rw [torusVolume_univ]
    exact ENNReal.ofReal_lt_top
  letI : IsFiniteMeasure (torusVolume n ℓ) := hμfinite
  have hμne : torusVolume n ℓ ≠ 0 := by
    intro hz
    have hpos : 0 < torusVolume n ℓ Set.univ := by
      rw [torusVolume_univ]
      exact ENNReal.ofReal_pos.mpr (pow_pos Fact.out n)
    have hzero : torusVolume n ℓ Set.univ = 0 := by rw [hz]; simp
    exact (ne_of_gt hpos) hzero
  letI : NeZero (torusVolume n ℓ) := ⟨hμne⟩
  refine ⟨R, ?_, ?_⟩
  · have hVnonneg : 0 ≤ V := by
      have hcoef : 0 ≤ (n : ℝ) * ℓ :=
        mul_nonneg (Nat.cast_nonneg _)
          (show 0 ≤ ℓ from le_of_lt (Fact.out : 0 < ℓ))
      have hpow : 0 ≤ m ^ (1 / p.val - (1 / 2 : ℝ)) :=
        Real.rpow_nonneg hmpos.le _
      dsimp [V]
      exact add_nonneg (mul_nonneg hcoef hGnonneg) (mul_nonneg hpow hBnonneg)
    dsimp [R]
    exact add_nonneg (add_nonneg hVnonneg hGnonneg) hBnonneg
  · intro u hu
    have henergy := (energy_eq_norms lam g u).symm ▸ hu
    have henergy0 :
        (1 / 2 : ℝ) * ‖value2 u - g‖ ^ (2 : ℕ) +
          (lam / p.val) * ‖gradient u‖ ^ p.val ≤ M0 := henergy.trans hMle
    have hcoeff : 0 ≤ lam / p.val := div_nonneg hlam.le (le_of_lt p.pos)
    have hresTerm : (1 / 2 : ℝ) * ‖value2 u - g‖ ^ (2 : ℕ) ≤ M0 := by
      nlinarith [mul_nonneg hcoeff (Real.rpow_nonneg (norm_nonneg (gradient u)) p.val)]
    have hresSq : ‖value2 u - g‖ ^ 2 ≤ 2 * M0 := by
      nlinarith
    have hresBound : ‖value2 u - g‖ ≤ Real.sqrt (2 * M0) := by
      calc
        ‖value2 u - g‖ = Real.sqrt (‖value2 u - g‖ ^ 2) := by
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
        _ ≤ Real.sqrt (2 * M0) := Real.sqrt_le_sqrt hresSq
    have hgradTerm : (lam / p.val) * ‖gradient u‖ ^ p.val ≤ M0 := by
      have hresnonneg : 0 ≤ (1 / 2 : ℝ) * ‖value2 u - g‖ ^ 2 := by positivity
      nlinarith [hresnonneg]
    have hgradPow : ‖gradient u‖ ^ p.val ≤ (p.val / lam) * M0 := by
      have hcoefpos : 0 < lam / p.val := div_pos hlam p.pos
      have hmul : ‖gradient u‖ ^ p.val * (lam / p.val) ≤ M0 := by
        nlinarith [hgradTerm]
      calc
        ‖gradient u‖ ^ p.val ≤ M0 / (lam / p.val) := (le_div_iff₀ hcoefpos).2 hmul
        _ = (p.val / lam) * M0 := by field_simp [ne_of_gt hlam, ne_of_gt p.pos]
    have hgradBound : ‖gradient u‖ ≤ G := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg (gradient u)) p.val)
        hgradPow (one_div_nonneg.mpr (le_of_lt p.pos))
      have hpowEq : (‖gradient u‖ ^ p.val) ^ (1 / p.val) = ‖gradient u‖ := by
        rw [← Real.rpow_mul (norm_nonneg (gradient u))]
        have hexp : p.val * (1 / p.val) = 1 := by field_simp [ne_of_gt p.pos]
        rw [hexp, Real.rpow_one]
      calc
        ‖gradient u‖ = (‖gradient u‖ ^ p.val) ^ (1 / p.val) := hpowEq.symm
        _ ≤ ((p.val / lam) * M0) ^ (1 / p.val) := hpow
        _ = G := rfl
    have hvalue2Bound : ‖value2 u‖ ≤ B := by
      have htriangle : ‖value2 u‖ ≤ ‖value2 u - g‖ + ‖g‖ := by
        calc
          ‖value2 u‖ = ‖(value2 u - g) + g‖ := by congr 1; abel
          _ ≤ ‖value2 u - g‖ + ‖g‖ := norm_add_le _ _
      dsimp [B]
      exact htriangle.trans (add_le_add hresBound le_rfl)
    have hvalueBound : ‖value u‖ ≤ V := by
      calc
        ‖value u‖ ≤ ((n : ℝ) * ℓ) * ‖gradient u‖ +
            (m ^ (1 / p.val - (1 / 2 : ℝ))) * ‖value2 u‖ := graph_value_norm_le u
        _ ≤ ((n : ℝ) * ℓ) * G +
            (m ^ (1 / p.val - (1 / 2 : ℝ))) * B := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hgradBound
              (mul_nonneg (Nat.cast_nonneg _)
                (show 0 ≤ ℓ from le_of_lt (Fact.out : 0 < ℓ)))
          · exact mul_le_mul_of_nonneg_left hvalue2Bound (Real.rpow_nonneg hmpos.le _)
        _ = V := rfl
    rw [graph_norm_eq]
    dsimp [R, V]
    calc
      ‖value u‖ + ‖gradient u‖ + ‖value2 u‖ =
          ‖value u‖ + (‖gradient u‖ + ‖value2 u‖) := by ring
      _ ≤ ((n : ℝ) * ℓ * G + m ^ (1 / p.val - (1 / 2 : ℝ)) * B) + (G + B) :=
        add_le_add hvalueBound (add_le_add hgradBound hvalue2Bound)
      _ = ((n : ℝ) * ℓ * G + m ^ (1 / p.val - (1 / 2 : ℝ)) * B) + G + B := by ring
