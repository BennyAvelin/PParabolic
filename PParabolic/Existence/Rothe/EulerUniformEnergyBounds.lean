/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerEnergyCoreInterpolation
public import PParabolic.Existence.Rothe.EulerBarDualIntegrability
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Source-time integrability and dual energy budgets for an abstract Euler evolution. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle
open scoped Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyCoreT31GraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyCoreT31GraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyCoreT31DualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyCoreT31DualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

/-- The graph-valued affine Euler interpolant belongs to the expected source-time space. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceHatHMemLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN (fun k => j (u k))
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    filter_upwards [] with t
    exact (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPath_eq_graphAffine d N hN u t).trans
      (PParabolic.FunctionSpaces.Internal.Evolution.map_affineProfile j d.T_pos hN u _)
  exact (memLp_congr_ae he).mpr
    (PParabolic.Existence.Internal.Evolution.memLp_affineProfile d.T_pos hN (fun k => j (u k)) p.q)

/-- The `Lᵖ` norm is controlled by the integral of the `p`th power. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerTimeLpNormBound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (p : PParabolic.Exponent) (f : α → E)
    (hf : MemLp f p.q μ) (B : ℝ)
    (hB : (∫ x, ‖f x‖ ^ p.val ∂μ) ≤ B) :
    ‖hf.toLp f‖ ≤ B ^ (1 / p.val) := by
  rw [Lp.norm_toLp, toReal_eLpNorm]
  change lpNorm f (.ofReal p.val) μ ≤ B ^ (1 / p.val)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [p.pos.not_ge])
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal p.pos.le]
  simpa only [one_div] using Real.rpow_le_rpow
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    hB (div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) p.pos.le)

/-- The source right-continuous graph path has the norm bound given by its
right-knot energy sum. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarGraphNormBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (B : ℝ)
    (hB : (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤ B) :
    ∃ hf : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T),
      ‖hf.toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)‖ ≤ B ^ (1 / p.val) := by
  let hf := PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarGraphMemLp d N hN u
  refine ⟨hf, PParabolic.Existence.Internal.Existence.Rothe.eulerTimeLpNormBound _ p _ hf B ?_⟩
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarGraphIntegral d N hN u]
  exact hB

/-- The affine source path has the norm bound given by its integrated energy. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceHatGraphNormBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (B : ℝ)
    (hB : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ B) :
    ∃ hf : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T),
      ‖hf.toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))‖ ≤
        B ^ (1 / p.val) := by
  let hf := PParabolic.Existence.Internal.Evolution.memLp_affineProfile d.T_pos hN u p.q
  exact ⟨hf, PParabolic.Existence.Internal.Existence.Rothe.eulerTimeLpNormBound _ p _ hf B hB⟩

/-- A product-space `Lᵖ` bound makes the `p`th powers of the section norms
integrable in the second variable. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSectionNormPowerIntegrable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (p : PParabolic.Exponent) (f : α × β → ℝ)
    (hf : MemLp f p.q (μ.prod ν)) :
    Integrable (fun t => (eLpNorm (fun x => f (x,t)) p.q μ).toReal ^ p.val) ν := by
  have hpow := hf.norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hprod : Integrable (fun y : α × β => ‖f y‖ ^ p.val) (μ.prod ν) := by
    apply memLp_one_iff_integrable.mp
    simpa only [PParabolic.Exponent.q_toReal] using hpow
  have houter : Integrable (fun t => ∫ x, ‖f (x,t)‖ ^ p.val ∂μ) ν := by
    refine hprod.integral_norm_prod_right.congr ?_
    filter_upwards [] with t
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  apply houter.congr
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hf] with t ht
  have hnorm : (eLpNorm (fun x => f (x,t)) p.q μ).toReal =
      (∫ x, ‖f (x,t)‖ ^ p.val ∂μ) ^ (1 / p.val) := by
    rw [toReal_eLpNorm]
    change lpNorm (fun x => f (x,t)) (.ofReal p.val) μ = _
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [p.pos.not_ge])
      ENNReal.ofReal_ne_top ht.aestronglyMeasurable, ENNReal.toReal_ofReal p.pos.le, one_div]
  rw [hnorm, one_div, Real.rpow_inv_rpow
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) p.pos.ne']

/-- Integrate a sectionwise load estimate over a time cell. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerIntegrateSplitLoad {μ : Measure ℝ} [IsFiniteMeasure μ]
    (s : Set ℝ) (L Q H : ℝ → ℝ) (A C τ : ℝ) (hC : 0 ≤ C)
    (hL : Integrable L (μ.restrict s)) (hQ : Integrable Q μ) (hH : Integrable H μ)
    (hY : ∀ᵐ t ∂μ, L t ≤ A + C * (Q t + H t))
    (hconst : (∫ _ in s, A ∂μ) = τ * A) :
    (∫ t in s, L t ∂μ) ≤ τ * A + C * ∫ t in s, (1 + Q t + H t) ∂μ := by
  have hsum : Integrable (fun t => (1 : ℝ) + Q t + H t) μ :=
    ((integrable_const 1).add hQ).add hH
  have hR := (integrable_const A).add (hsum.const_mul C)
  have hm := integral_mono_ae hL (hR.mono_measure Measure.restrict_le_self)
    (ae_restrict_of_ae (hY.mono fun t ht => by
      have hs : Q t + H t ≤ 1 + Q t + H t := by linarith
      exact ht.trans (add_le_add (le_refl A) (mul_le_mul_of_nonneg_left hs hC))))
  simp only [Pi.add_apply] at hm
  rw [integral_add (integrable_const _) ((hsum.const_mul C).mono_measure Measure.restrict_le_self),
    integral_const_mul, hconst] at hm
  exact hm

/-- The source and penalty section norms split by the triangle inequality. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerLoadNormSplit {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : PParabolic.Exponent) (f g : α → ℝ) (hf : MemLp f p.dual.q μ)
    (hg : MemLp g p.dual.q μ) :
    (eLpNorm (f + g) p.dual.q μ).toReal ≤
      (eLpNorm f p.dual.q μ).toReal + (eLpNorm g p.dual.q μ).toReal := by
  have h := eLpNorm_add_le (show 1 ≤ p.dual.q from Fact.out) (f := f) (g := g) (μ := μ)
  have hfinite : eLpNorm f p.dual.q μ + eLpNorm g p.dual.q μ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩
  have hm := ENNReal.toReal_mono hfinite h
  simpa only [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] using hm

/-- Almost every source-time section satisfies the source plus penalty norm
split. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceLoadNormSplit {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (eLpNorm (fun x => |d.q (x,t)| + d.coefficient (x,t))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ≤
      (eLpNorm (fun x => d.q (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal +
      (eLpNorm (fun x => d.coefficient (x,t))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := inferInstance
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q
      (PParabolic.Existence.Rothe.productMeasure d) := (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp d).mono_exponent le_top
  have hh : MemLp d.coefficient p.dual.q (PParabolic.Existence.Rothe.productMeasure d) :=
    (PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d).mono_exponent le_top
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p.dual hq, PParabolic.Analysis.Internal.ae_memLp_sections p.dual hh]
    with t hqt hht
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerLoadNormSplit (PParabolic.FunctionSpaces.spatialMeasure d.D) p
    (fun x => ‖d.q (x,t)‖) (fun x => d.coefficient (x,t)) hqt.norm hht
  change (eLpNorm (fun x => ‖d.q (x,t)‖ + d.coefficient (x,t))
    p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ≤
    (eLpNorm (fun x => ‖d.q (x,t)‖) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal + _ at h
  rw [eLpNorm_norm _ hqt.aestronglyMeasurable] at h
  simpa only [Real.norm_eq_abs] using h

/-- A spatial source load is absorbed into half of the gradient power, with
the separate source and penalty norms as the remainder. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceLoadAbsorptionSplit {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (cp : ℝ) (hcp : 0 < cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : d.V, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val + C *
        ((eLpNorm (fun x => d.q (x,t)) p.dual.q
            (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
         (eLpNorm (fun x => d.coefficient (x,t)) p.dual.q
            (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate) := by
  obtain ⟨C, hC, hload⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerLoadAbsorption d cp hcp
  let A : ℝ := (p.val * (cp / 2)) ^ (-p.conjugate / p.val) / p.conjugate
  have hp : 0 < p.conjugate := div_pos p.pos (sub_pos.mpr p.one_lt)
  have hA : 0 ≤ A := div_nonneg (Real.rpow_nonneg
    (mul_nonneg p.pos.le (div_nonneg hcp.le (by norm_num))) _) hp.le
  refine ⟨A * C ^ p.conjugate * (2 : ℝ) ^ p.conjugate, by positivity, ?_⟩
  intro v
  filter_upwards [hload v, PParabolic.Existence.Internal.Existence.Rothe.eulerSourceLoadNormSplit d] with t hv hs
  let q := (eLpNorm (fun x => d.q (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
  let h := (eLpNorm (fun x => d.coefficient (x,t))
    p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
  let z := (eLpNorm (fun x => |d.q (x,t)| + d.coefficient (x,t))
    p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
  have hz : 0 ≤ z := ENNReal.toReal_nonneg
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hh : 0 ≤ h := ENNReal.toReal_nonneg
  have hs' : z ≤ q + h := hs
  have hpow : (C * z) ^ p.conjugate ≤
      C ^ p.conjugate * ((2 : ℝ) ^ p.conjugate *
        (q ^ p.conjugate + h ^ p.conjugate)) := by
    calc
      _ ≤ (C * (q + h)) ^ p.conjugate :=
        Real.rpow_le_rpow (mul_nonneg hC hz) (mul_le_mul_of_nonneg_left hs' hC) hp.le
      _ = C ^ p.conjugate * (q + h) ^ p.conjugate :=
        Real.mul_rpow hC (add_nonneg hq hh)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (PParabolic.Existence.Internal.Existence.Rothe.eulerRpowSum p.conjugate q h hp hq hh) (Real.rpow_nonneg hC _)
  have hm := mul_le_mul_of_nonneg_left hpow hA
  change _ ≤ cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val + A * (C * z) ^ p.conjugate at hv
  calc
    _ ≤ cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val + A * (C * z) ^ p.conjugate := hv
    _ ≤ cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val +
        A * (C ^ p.conjugate * ((2 : ℝ) ^ p.conjugate *
          (q ^ p.conjugate + h ^ p.conjugate))) :=
      add_le_add le_rfl hm
    _ = cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val +
        (A * C ^ p.conjugate * (2 : ℝ) ^ p.conjugate) *
          (q ^ p.conjugate + h ^ p.conjugate) := by ring

/-- Integrate the source-load absorption estimate on any Euler cell. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceLoadAbsorptionSplitCell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (cp : ℝ) (hcp : 0 < cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
      (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        ∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val) + C *
        (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
          (1 + (eLpNorm (fun x => d.q (x,t)) p.dual.q
                (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
            (eLpNorm (fun x => d.coefficient (x,t)) p.dual.q
                (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  obtain ⟨C, hC, hY⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerSourceLoadAbsorptionSplit d cp hcp
  refine ⟨C, hC, ?_⟩
  intro v N hN k
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q
      (PParabolic.Existence.Rothe.productMeasure d) := (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp d).mono_exponent le_top
  have hh : MemLp d.coefficient p.dual.q (PParabolic.Existence.Rothe.productMeasure d) :=
    (PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d).mono_exponent le_top
  have hqi := PParabolic.Existence.Internal.Existence.Rothe.eulerSectionNormPowerIntegrable p.dual _ hq
  have hhi := PParabolic.Existence.Internal.Existence.Rothe.eulerSectionNormPowerIntegrable p.dual _ hh
  let Q := fun t : ℝ => (eLpNorm (fun x => d.q (x,t)) p.dual.q
    (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate
  let H := fun t : ℝ => (eLpNorm (fun x => d.coefficient (x,t)) p.dual.q
    (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate
  have hL := (PParabolic.Existence.Internal.Existence.Rothe.eulerLoadTimesIntegrable d v).mono_measure
    (Measure.restrict_le_self (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k))
  apply PParabolic.Existence.Internal.Existence.Rothe.eulerIntegrateSplitLoad (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)
    (fun t => ∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D)
    Q H (cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val) C (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) hC hL hqi hhi
  · exact hY v
  · exact PParabolic.Existence.Internal.Existence.Rothe.eulerCellIntegral_const d N hN k _

/-- A data-independent Young constant works for every evolution record on a
fixed ball. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformLoadAbsorption {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius cp : ℝ) (hcp : 0 < cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : PParabolic.RotheData n p),
      d.center = center → d.radius = radius → ∀ v : d.V,
      ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        (∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
        cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val +
          ((p.val * (cp / 2)) ^ (-p.conjugate / p.val) / p.conjugate) *
            (C * (eLpNorm (fun x => |d.q (x,t)| + d.coefficient (x,t))
              p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal) ^ p.conjugate := by
  obtain ⟨C, hC, hP⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformGraphPoincare hn p center radius
  refine ⟨C, hC, ?_⟩
  intro d hc hr v
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerLoadHolder d v] with t ht
  let L := (eLpNorm (fun x => |d.q (x,t)| + d.coefficient (x,t))
    p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hpq : p.val.HolderConjugate p.conjugate :=
    Real.HolderConjugate.conjExponent p.one_lt
  have hbase := mul_le_mul_of_nonneg_left (hP d hc hr v) hL
  have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power p.val p.conjugate (cp / 2)
    ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ (C * L) hpq (by linarith)
    (norm_nonneg _) (mul_nonneg hC hL)
  have he : L * (C * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖) =
      ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ * (C * L) := by ring
  rw [he] at hbase
  exact ht.trans (hbase.trans hy)

/-- The uniform load estimate splits into the separate source and coefficient
section norms. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceLoadAbsorptionSplit {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (center : PParabolic.Space n) (radius cp : ℝ) (hcp : 0 < cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : PParabolic.RotheData n p),
      d.center = center → d.radius = radius → ∀ v : d.V,
      ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        (∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
        cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val + C *
          ((eLpNorm (fun x => d.q (x,t)) p.dual.q
              (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
           (eLpNorm (fun x => d.coefficient (x,t)) p.dual.q
              (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate) := by
  obtain ⟨C, hC, hload⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformLoadAbsorption hn p center radius cp hcp
  let A : ℝ := (p.val * (cp / 2)) ^ (-p.conjugate / p.val) / p.conjugate
  have hp : 0 < p.conjugate := div_pos p.pos (sub_pos.mpr p.one_lt)
  have hA : 0 ≤ A := div_nonneg (Real.rpow_nonneg
    (mul_nonneg p.pos.le (div_nonneg hcp.le (by norm_num))) _) hp.le
  refine ⟨A * C ^ p.conjugate * (2 : ℝ) ^ p.conjugate, by positivity, ?_⟩
  intro d hc hr v
  filter_upwards [hload d hc hr v, PParabolic.Existence.Internal.Existence.Rothe.eulerSourceLoadNormSplit d] with t hv hs
  let q := (eLpNorm (fun x => d.q (x,t)) p.dual.q
    (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
  let h := (eLpNorm (fun x => d.coefficient (x,t)) p.dual.q
    (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
  let z := (eLpNorm (fun x => |d.q (x,t)| + d.coefficient (x,t))
    p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
  have hz : 0 ≤ z := ENNReal.toReal_nonneg
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hh : 0 ≤ h := ENNReal.toReal_nonneg
  have hs' : z ≤ q + h := hs
  have hpow : (C * z) ^ p.conjugate ≤
      C ^ p.conjugate * ((2 : ℝ) ^ p.conjugate *
        (q ^ p.conjugate + h ^ p.conjugate)) := by
    calc
      _ ≤ (C * (q + h)) ^ p.conjugate :=
        Real.rpow_le_rpow (mul_nonneg hC hz) (mul_le_mul_of_nonneg_left hs' hC) hp.le
      _ = C ^ p.conjugate * (q + h) ^ p.conjugate :=
        Real.mul_rpow hC (add_nonneg hq hh)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (PParabolic.Existence.Internal.Existence.Rothe.eulerRpowSum p.conjugate q h hp hq hh) (Real.rpow_nonneg hC _)
  have hm := mul_le_mul_of_nonneg_left hpow hA
  change _ ≤ cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val + A * (C * z) ^ p.conjugate at hv
  change _ ≤ cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val +
    A * C ^ p.conjugate * (2 : ℝ) ^ p.conjugate *
      (q ^ p.conjugate + h ^ p.conjugate)
  nlinarith only [hv, hm]

/-- Integrate the family-uniform split load bound on every evolution cell. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceLoadAbsorptionSplitCell {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (center : PParabolic.Space n) (radius cp : ℝ) (hcp : 0 < cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : PParabolic.RotheData n p),
      d.center = center → d.radius = radius → ∀ (v : d.V)
        (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
      (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        ∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val) + C *
        (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
          (1 + (eLpNorm (fun x => d.q (x,t)) p.dual.q
                (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
            (eLpNorm (fun x => d.coefficient (x,t)) p.dual.q
                (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  obtain ⟨C, hC, hY⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceLoadAbsorptionSplit hn p center radius cp hcp
  refine ⟨C, hC, ?_⟩
  intro d hc hr v N hN k
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q
      (PParabolic.Existence.Rothe.productMeasure d) := (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp d).mono_exponent le_top
  have hh : MemLp d.coefficient p.dual.q (PParabolic.Existence.Rothe.productMeasure d) :=
    (PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d).mono_exponent le_top
  have hqi := PParabolic.Existence.Internal.Existence.Rothe.eulerSectionNormPowerIntegrable p.dual _ hq
  have hhi := PParabolic.Existence.Internal.Existence.Rothe.eulerSectionNormPowerIntegrable p.dual _ hh
  let Q := fun t : ℝ => (eLpNorm (fun x => d.q (x,t)) p.dual.q
    (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate
  let H := fun t : ℝ => (eLpNorm (fun x => d.coefficient (x,t)) p.dual.q
    (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate
  have hL := (PParabolic.Existence.Internal.Existence.Rothe.eulerLoadTimesIntegrable d v).mono_measure
    (Measure.restrict_le_self (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k))
  apply PParabolic.Existence.Internal.Existence.Rothe.eulerIntegrateSplitLoad (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)
    (fun t => ∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D)
    Q H (cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val) C (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) hC hL hqi hhi
  · exact hY d hc hr v
  · exact PParabolic.Existence.Internal.Existence.Rothe.eulerCellIntegral_const d N hN k _

/-! The pathwise contents of a common generic Euler energy budget. -/
structure _root_.PParabolic.Existence.Internal.Existence.Rothe.EulerSourceDualEnergyPath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (cp K B C D E F : ℝ)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) where
  u : Fin (N + 1) → d.V
  initial : u 0 = 0
  step : ∀ k : Fin N,
    PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k
  cellEstimate : ∀ k : Fin N,
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k +
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (cp * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k + PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k
  knotBudget : ∀ j : Fin (N + 1), PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u j ≤ d.T * (B + K)
  jumpBudget : (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) ≤ d.T * (B + K)
  gradientBudget : (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k) ≤ d.T * (B + K)
  graphPowerBudget : (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤
    C * ((d.T * (B + K)) / (cp / 2) +
      d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))
  barMemLp : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
    PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
  affineMemLp : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
  hatPath : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
    PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val =
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  affineEnergy : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
    ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
    C * ((d.T * (B + K)) / (cp / 2) +
      d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))
  pDualBudget : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
    PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
    D * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
      d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)))
  bDualBudget : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
    PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
    E * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
      d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)))
  derivativeBudget : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
    PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm d N hN u t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
    (2 : ℝ) ^ p.conjugate *
      ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
        F * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
          d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))))
  derivativeIdentity : ∀ t : Set.Ioc (0 : ℝ) d.T,
    PParabolic.Existence.Internal.Existence.Rothe.eulerDSource d N hN u t =
      PParabolic.Existence.Internal.Existence.Rothe.eulerDualDifference d
        (PParabolic.Existence.Internal.Existence.Rothe.eulerPSource d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) t)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBSource d epsilon he N hN u t)

/-- Common source, operator, and derivative budgets for all meshes of a fixed
abstract evolution record. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceDualEnergy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ cp Cp K B C D E F : ℝ, cp = d.c ∧ Cp = d.C ∧
      0 < cp ∧ 0 < Cp ∧ 0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧ 0 ≤ F ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        Nonempty (PParabolic.Existence.Internal.Existence.Rothe.EulerSourceDualEnergyPath d cp K B C D E F epsilon he N hN) := by
  obtain ⟨cp, Cp, K, B, C, hcpEq, hCpEq, hcp, hCp, hK, hB, hC, hsource⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceAffineEnergy d
  obtain ⟨D, hD, hP⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarIntegralGrowth d
  obtain ⟨E, hE, hBbar⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarIntegralGrowth d
  obtain ⟨F, hF, hDstep⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerDStepIntegralGrowth d
  refine ⟨cp, Cp, K, B, C, D, E, F, hcpEq, hCpEq,
    hcp, hCp, hK, hB, hC, hD, hE, hF, ?_⟩
  intro epsilon he N hN
  obtain ⟨u, hu0, hstep, hknots, hjump, hgrad, hgraph, hAffine, hHat⟩ :=
    hsource epsilon he N hN
  have hcell : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k +
        PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (cp * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) ≤
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground d N hN k + PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k := by
    intro k
    have hcoerc := PParabolic.Existence.Internal.Existence.Rothe.eulerCellCoercivityIntegral d epsilon he (u k.succ) N hN k
    have hlo : PParabolic.Existence.Internal.Existence.Rothe.eulerCellDefect d (u k.succ) N hN k ≤
        ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
          PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
      simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerCellDefect] using hcoerc
    simpa only [hcpEq, PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground] using
      PParabolic.Existence.Internal.Existence.Rothe.eulerDisplayedCellEstimate d epsilon he N hN u k (hstep k) hlo
  have hbar := PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarGraphIntegral d N hN u
  have hbarbound : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      C * ((d.T * (B + K)) / (cp / 2) +
        d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
    rw [hbar]
    exact hgraph
  have hsum : d.T + (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      d.T + C * ((d.T * (B + K)) / (cp / 2) +
        d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
    linarith only [hbarbound]
  have hs : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k := hstep
  have hD' := hDstep epsilon he N hN u hs
  have h2 : 0 ≤ (2 : ℝ) ^ p.conjugate :=
    Real.rpow_nonneg (by norm_num) _
  have hbound := mul_le_mul_of_nonneg_left hsum hF
  have hqsum :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
        F * (d.T + (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ≤
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
        F * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
          d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) := by
    linarith only [hbound]
  have hderiv := hD'.trans (mul_le_mul_of_nonneg_left hqsum h2)
  refine ⟨{
    u := u
    initial := hu0
    step := hstep
    cellEstimate := hcell
    knotBudget := hknots
    jumpBudget := hjump
    gradientBudget := hgrad
    graphPowerBudget := hgraph
    barMemLp := PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarGraphMemLp d N hN u
    affineMemLp := PParabolic.Existence.Internal.Evolution.memLp_affineProfile d.T_pos hN u p.q
    hatPath := PParabolic.Existence.Internal.Existence.Rothe.eulerHatPath_eq_graphAffine d N hN u
    affineEnergy := hAffine
    pDualBudget := (hP epsilon he N hN u).trans
      (mul_le_mul_of_nonneg_left hsum hD)
    bDualBudget := (hBbar epsilon he N hN u).trans
      (mul_le_mul_of_nonneg_left hsum hE)
    derivativeBudget := hderiv
    derivativeIdentity := ?_ }⟩
  intro t
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerDerivativeIdentity d epsilon he N hN u hs t

end Wiener.Existence.Rothe
end
