/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerEnergyCore
public import PParabolic.Existence.Rothe.EulerEnergyBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Load estimates and the one-cell energy defect for the abstract Euler evolution. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle
open scoped Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.instEulerCellEnergyInequality5ee54383 (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT20GraphAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT20GraphSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT20DataGraphAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT20GraphAdd p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT20DataGraphSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT20GraphSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT20DualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT20GraphAdd p hD)
    inferInstance inferInstance inferInstance (PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT20GraphSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT20DualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT20GraphAdd p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyT20GraphSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

/-- Hölder's estimate with a measurable representative in the dual class. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerLpHolderRaw {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : PParabolic.Exponent) (f : α → ℝ) (hf : MemLp f p.dual.q μ) (g : Lp ℝ p.q μ) :
    (∫ x, |f x| * |g x| ∂μ) ≤ (eLpNorm f p.dual.q μ).toReal * ‖g‖ := by
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerLpHolder μ p (hf.toLp f) g
  have he : (∫ x, |(hf.toLp f) x| * |g x| ∂μ) =
      ∫ x, |f x| * |g x| ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  rw [he, Lp.norm_toLp] at h
  exact h

/-- Almost every time section of the source plus penalty load belongs to the
spatial dual exponent. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerLoadSections_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      MemLp (fun x => |d.q (x,t)| + d.coefficient (x,t))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Existence.Rothe.cylinder_finite d
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) :=
    (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp d).mono_exponent le_top
  have hc : MemLp d.coefficient p.dual.q (PParabolic.Existence.Rothe.productMeasure d) :=
    (PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d).mono_exponent le_top
  have hqsec := PParabolic.Analysis.Internal.ae_memLp_sections p.dual hq
  have hcsec := PParabolic.Analysis.Internal.ae_memLp_sections p.dual hc
  filter_upwards [hqsec, hcsec] with t hqt hct
  change MemLp ((fun x : PParabolic.Space n => ‖d.q (x,t)‖) +
    (fun x => d.coefficient (x,t))) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)
  exact hqt.norm.add hct

/-- Spatial Hölder control of the source and penalty terms by the graph value. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerLoadHolder {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (v : d.V) : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      (eLpNorm (fun x => |d.q (x,t)| + d.coefficient (x,t))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal *
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ := by
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerLoadSections_memLp d] with t ht
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerLpHolderRaw (PParabolic.FunctionSpaces.spatialMeasure d.D) p
    (fun x => |d.q (x,t)| + d.coefficient (x,t)) ht
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)
  have heq : (∫ x, |(|d.q (x,t)| + d.coefficient (x,t))| *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D) =
      ∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (d.coefficient_nonneg _))]
  calc
    _ = ∫ x, |(|d.q (x,t)| + d.coefficient (x,t))| *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := heq.symm
    _ ≤ _ := h

/-- Young absorption of the time-section load into the graph gradient. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerLoadAbsorption {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (cp : ℝ) (hcp : 0 < cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : d.V, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val +
        ((p.val * (cp / 2)) ^ (-p.conjugate / p.val) / p.conjugate) *
          (C * (eLpNorm (fun x => |d.q (x,t)| + d.coefficient (x,t))
            p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal) ^ p.conjugate := by
  obtain ⟨C, hC, hy⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerPoincareYoung d cp hcp
  refine ⟨C, hC, ?_⟩
  intro v
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerLoadHolder d v] with t h
  exact h.trans (hy v _ ENNReal.toReal_nonneg)

/-- The source and coefficient have one essential product-space bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerLoadProductBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d,
      |d.q y| + d.coefficient y ≤ M := by
  let M := lpNorm (fun y : PParabolic.Space n × ℝ => d.q y) ∞ (PParabolic.Existence.Rothe.productMeasure d) +
    lpNorm d.coefficient ∞ (PParabolic.Existence.Rothe.productMeasure d)
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) ∞ (PParabolic.Existence.Rothe.productMeasure d) :=
    PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp d
  have hc : MemLp d.coefficient ∞ (PParabolic.Existence.Rothe.productMeasure d) := PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d
  have hqb : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d,
      ‖d.q y‖ ≤ lpNorm (fun y : PParabolic.Space n × ℝ => d.q y) ∞ (PParabolic.Existence.Rothe.productMeasure d) :=
    ae_le_lpNorm_exponent_top hq
  have hcb : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d,
      ‖d.coefficient y‖ ≤ lpNorm d.coefficient ∞ (PParabolic.Existence.Rothe.productMeasure d) :=
    ae_le_lpNorm_exponent_top hc
  refine ⟨M, add_nonneg lpNorm_nonneg lpNorm_nonneg, ?_⟩
  filter_upwards [hqb, hcb] with y hqy hcy
  have hqabs : |d.q y| ≤ lpNorm (fun y : PParabolic.Space n × ℝ => d.q y)
      ∞ (PParabolic.Existence.Rothe.productMeasure d) := by simpa only [Real.norm_eq_abs] using hqy
  have hcoeff : d.coefficient y ≤ lpNorm d.coefficient ∞ (PParabolic.Existence.Rothe.productMeasure d) :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hcy)
  exact add_le_add hqabs hcoeff

private theorem eulerLoadSection_aestronglyMeasurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      AEStronglyMeasurable (fun x => |d.q (x,t)| + d.coefficient (x,t))
        (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hq := (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp d).aestronglyMeasurable
  have hc := (PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d).aestronglyMeasurable
  have hload : AEStronglyMeasurable (fun y => |d.q y| + d.coefficient y)
      (PParabolic.Existence.Rothe.productMeasure d) := by
    apply (hq.norm.add hc).congr
    filter_upwards with y
    change ‖d.q y‖ + d.coefficient y = |d.q y| + d.coefficient y
    rw [Real.norm_eq_abs]
  exact hload.prodMk_right

/-- A uniform spatial bound for almost every load section. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerLoadSectionNormBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (eLpNorm (fun x => |d.q (x,t)| + d.coefficient (x,t))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ≤ K := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  obtain ⟨M, hM, hbound⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerLoadProductBound d
  let K := (eLpNorm (fun _ : PParabolic.Space n => M) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
  refine ⟨K, ENNReal.toReal_nonneg, ?_⟩
  have hsections := PParabolic.Existence.Internal.Existence.Rothe.eulerAEProductSections d hbound
  filter_upwards [hsections, eulerLoadSection_aestronglyMeasurable d] with t ht hm
  have hmono : eLpNorm (fun x => |d.q (x,t)| + d.coefficient (x,t))
      p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      eLpNorm (fun _ : PParabolic.Space n => M) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    apply eLpNorm_mono_ae_real hm
    filter_upwards [ht] with x hx
    rw [Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (abs_nonneg _) (d.coefficient_nonneg _))]
    exact hx
  exact ENNReal.toReal_mono (memLp_const M).eLpNorm_ne_top hmono

/-- A uniform Young remainder absorbs every load section. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerLoadAbsorptionUniform {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (cp : ℝ) (hcp : 0 < cp) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : d.V, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤ cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val + K := by
  obtain ⟨C, hC, hY⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerLoadAbsorption d cp hcp
  obtain ⟨M, hM, hMbound⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerLoadSectionNormBound d
  let A : ℝ := (p.val * (cp / 2)) ^ (-p.conjugate / p.val) / p.conjugate
  have hA : 0 ≤ A := div_nonneg
    (Real.rpow_nonneg (mul_nonneg p.pos.le (by linarith)) _)
    (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))
  refine ⟨A * (C * M) ^ p.conjugate,
    mul_nonneg hA (Real.rpow_nonneg (mul_nonneg hC hM) _), ?_⟩
  intro v
  filter_upwards [hY v, hMbound] with t hy hm
  have hpow : (C * (eLpNorm (fun x => |d.q (x,t)| + d.coefficient (x,t))
      p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal) ^ p.conjugate ≤ (C * M) ^ p.conjugate :=
    Real.rpow_le_rpow (mul_nonneg hC ENNReal.toReal_nonneg)
      (mul_le_mul_of_nonneg_left hm hC)
      (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))
  exact hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hA))

/-- The spatial load is integrable in source time. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerLoadTimesIntegrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (v : d.V) :
    Integrable (fun t => ∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
      ∂PParabolic.FunctionSpaces.spatialMeasure d.D) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Existence.Rothe.cylinder_finite d
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) :=
    (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp d).mono_exponent le_top
  have hc : MemLp d.coefficient p.dual.q (PParabolic.Existence.Rothe.productMeasure d) :=
    (PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d).mono_exponent le_top
  have hf : MemLp (fun y : PParabolic.Space n × ℝ => |d.q y| + d.coefficient y)
      p.dual.q (PParabolic.Existence.Rothe.productMeasure d) := by
    change MemLp ((fun y : PParabolic.Space n × ℝ => ‖d.q y‖) + d.coefficient)
      p.dual.q (PParabolic.Existence.Rothe.productMeasure d)
    exact hq.norm.add hc
  have hv : MemLp (fun y : PParabolic.Space n × ℝ => |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|) p.q
      (PParabolic.Existence.Rothe.productMeasure d) := by
    simpa only [Real.norm_eq_abs] using
      ((Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)).norm.comp_fst
        (PParabolic.FunctionSpaces.timeMeasure d.T))
  have hprod := hf.integrable_mul hv
  change Integrable _ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) at hprod
  exact hprod.integral_prod_right

/-- Integrating the uniform load absorption over a time cell. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerLoadAbsorptionCell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (cp : ℝ) (hcp : 0 < cp) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
      (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        ∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
      ∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val + K ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  obtain ⟨K, hK, hY⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerLoadAbsorptionUniform d cp hcp
  refine ⟨K, hK, ?_⟩
  intro v N hN k
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hL := (PParabolic.Existence.Internal.Existence.Rothe.eulerLoadTimesIntegrable d v).mono_measure
    (Measure.restrict_le_self (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k))
  have hR : Integrable (fun _t : ℝ => cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val + K)
      ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)) := integrable_const _
  exact integral_mono_ae hL hR (ae_restrict_of_ae (hY v))

/-- A load constant chosen from geometry and a common product bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformLoadCell {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius cp QH : ℝ) (hcp : 0 < cp) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : PParabolic.RotheData n p), d.center = center → d.radius = radius →
      (∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, |d.q y| + d.coefficient y ≤ QH) →
      ∀ (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
        (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
          ∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
            |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
            ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
        ∫ _t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
          cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val + K ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  obtain ⟨C, hC, hP⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformGraphPoincare hn p center radius
  let M := (eLpNorm (fun _ : PParabolic.Space n => QH) p.dual.q
    (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius))).toReal
  let Y := (p.val * (cp / 2)) ^ (-p.conjugate / p.val) / p.conjugate
  have hY : 0 ≤ Y := div_nonneg
    (Real.rpow_nonneg (mul_nonneg p.pos.le (by linarith)) _)
    (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))
  refine ⟨Y * (C * M) ^ p.conjugate,
    mul_nonneg hY (Real.rpow_nonneg (mul_nonneg hC ENNReal.toReal_nonneg) _), ?_⟩
  intro d hc hr hprod v N hN k
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmu : PParabolic.FunctionSpaces.spatialMeasure d.D = PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius) := by
    change PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius) = _
    rw [hc, hr]
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (eLpNorm (fun x => |d.q (x,t)| + d.coefficient (x,t))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ≤ M := by
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerAEProductSections d hprod,
      eulerLoadSection_aestronglyMeasurable d] with t ht hm
    have hmono : eLpNorm (fun x => |d.q (x,t)| + d.coefficient (x,t))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
        eLpNorm (fun _ : PParabolic.Space n => QH) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
      apply eLpNorm_mono_ae_real hm
      filter_upwards [ht] with x hx
      rw [Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (abs_nonneg _) (d.coefficient_nonneg _))]
      exact hx
    have h := ENNReal.toReal_mono (memLp_const QH).eLpNorm_ne_top hmono
    simpa only [M, hmu] using h
  have hpoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val + Y * (C * M) ^ p.conjugate := by
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerLoadHolder d v, hsec] with t hh hm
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
    have hpow : (C * L) ^ p.conjugate ≤ (C * M) ^ p.conjugate :=
      Real.rpow_le_rpow (mul_nonneg hC hL)
        (mul_le_mul_of_nonneg_left hm hC)
        (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))
    exact hh.trans (hbase.trans
      (hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hY))))
  have hL := (PParabolic.Existence.Internal.Existence.Rothe.eulerLoadTimesIntegrable d v).mono_measure
    (Measure.restrict_le_self (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k))
  have hR : Integrable
      (fun _t : ℝ => cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val + Y * (C * M) ^ p.conjugate)
      ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)) := integrable_const _
  exact integral_mono_ae hL hR (ae_restrict_of_ae hpoint)

set_option maxHeartbeats 2000000 in
/-- The source dual pairing is bounded by the spatial absolute load for almost
every time section. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerForcingBound_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (v : d.V) : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ((PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d) : ℝ → StrongDual ℝ d.V) t) v ≤
      ∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Existence.Rothe.cylinder_finite d
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) :=
    (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp d).mono_exponent le_top
  have hqsec := PParabolic.Analysis.Internal.ae_memLp_sections p.dual hq
  have hv : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    Lp.memLp _
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerForcingSourcePairing d v, hqsec, PParabolic.Existence.Internal.Existence.Rothe.eulerLoadSections_memLp d]
    with t hpair hqt hload
  calc
    _ = ∫ x, d.q (x,t) * PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D := hpair
    _ ≤ _ := by
      have hleft := hqt.integrable_mul hv
      have hright := hload.integrable_mul hv.norm
      apply integral_mono_ae hleft hright
      filter_upwards [] with x
      calc
        d.q (x,t) * PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x ≤
            |d.q (x,t)| *
              |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| := by
          simpa only [abs_mul] using le_abs_self
            (d.q (x,t) * PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (d.coefficient_nonneg (x,t))) (abs_nonneg _)

/-- Integrating the almost-everywhere forcing estimate over one time cell. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerForcingBound_cell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
      ((PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d) : ℝ → StrongDual ℝ d.V) t) v
      ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
    ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
      ∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let F := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)
  have hF : Integrable F (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    have hm : MemLp F p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := Lp.memLp _
    exact hm.integrable p.dual.q_one_lt.le
  have hleft := (PParabolic.Existence.Internal.Existence.Rothe.eulerIntegrableEval v F _ hF).mono_measure
    (Measure.restrict_le_self (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k))
  have hright := (PParabolic.Existence.Internal.Existence.Rothe.eulerLoadTimesIntegrable d v).mono_measure
    (Measure.restrict_le_self (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k))
  exact integral_mono_ae hleft hright
    (ae_restrict_of_ae (PParabolic.Existence.Internal.Existence.Rothe.eulerForcingBound_ae d v))

/-- The averaged Euler equation bounds the knot energy plus the penalty action
by the physical source and penalty load. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellEnergyAndLoad {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N)
    (hstep : PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k) :
    ((‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ)‖ ^ 2 -
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.castSucc)‖ ^ 2 +
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ) - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc)‖ ^ 2) / 2) +
      (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
    ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
      ∫ x, (|d.q (x,t)| + d.coefficient (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ) x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  have heq := PParabolic.Existence.Internal.Existence.Rothe.eulerCellEquationPairingSource d epsilon he N hN u k hstep
  have hbound := PParabolic.Existence.Internal.Existence.Rothe.eulerForcingBound_cell d (u k.succ) N hN k
  exact heq.le.trans hbound

/-- The abstract coercivity defect on one Euler cell. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellDefect {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) : ℝ :=
  ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
    ∫ x, (d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x‖ ^ p.val - d.C * d.B) -
      d.coefficient (x,t) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
      ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T

/-- The coercivity defect and the knot energy are controlled by the physical
cell load for every solution of the averaged Euler equation. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellEnergyDefect {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N)
    (hstep : PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k + PParabolic.Existence.Internal.Existence.Rothe.eulerCellDefect d (u k.succ) N hN k ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k := by
  have hhi := PParabolic.Existence.Internal.Existence.Rothe.eulerCellEnergyAndLoad d epsilon he N hN u k hstep
  have hlo := PParabolic.Existence.Internal.Existence.Rothe.eulerCellCoercivityIntegral d epsilon he (u k.succ) N hN k
  have hlo' : PParabolic.Existence.Internal.Existence.Rothe.eulerCellDefect d (u k.succ) N hN k ≤
      ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerCellDefect] using hlo
  have hhi' : PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k +
      ∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k := by
    simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy, PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad] using hhi
  exact (add_le_add le_rfl hlo').trans hhi'

end Wiener.Existence.Rothe
end

