/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.API.FrozenPartitionAverage
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.ProductAveraging
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.TimeCells
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Analysis.BoundedSuperposition
import PParabolic.Analysis.CompactStateSuperposition
import PParabolic.Equation.Evolution.FrozenReactionAverages
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Compact-state approximation and convergence for frozen reaction averages. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section

namespace PParabolic.Equation.Reaction
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
/-- (manuscript, `lem:e5-superposition`): clamp a real state to the compact
interval used for the continuous-state profiles. -/
def compactStateProjection (R : ℝ) (hR : 0 < R) (r : ℝ) : Icc (-R) R :=
  ⟨max (-R) (min r R), by
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith only [hR]) (min_le_right _ _)
  ⟩

private theorem continuous_compactStateProjection (R : ℝ) (hR : 0 < R) :
    Continuous (compactStateProjection R hR) := by
  apply Continuous.subtype_mk
  fun_prop

private theorem tendsto_eLpNorm_compactStateSimple
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {R C : ℝ} (hR : 0 < R)
    (S : SimpleFunc X C(Icc (-R) R, ℝ))
    (hS : ∀ x, ‖S x‖ ≤ C)
    {zs : ℕ → X → ℝ} {z : X → ℝ}
    (hzs : ∀ j, AEStronglyMeasurable (zs j) μ)
    (hzm : AEStronglyMeasurable z μ)
    (hz : TendstoInMeasure μ zs atTop z)
    {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun j => eLpNorm
      (fun x => S x (compactStateProjection R hR (zs j x)) -
        S x (compactStateProjection R hR (z x)))
      (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
  borelize C(Icc (-R) R, ℝ)
  let g : X → ℝ → ℝ := fun x r => S x (compactStateProjection R hR r)
  have hsections : ∀ r : ℝ, AEStronglyMeasurable (fun x => g x r) μ := by
    intro r
    exact ((continuous_eval_const (compactStateProjection R hR r)).measurable.comp
      S.measurable).aestronglyMeasurable
  have hcont : ∀ᵐ x ∂μ, Continuous (g x) := by
    filter_upwards [] with x
    exact (S x).continuous.comp (continuous_compactStateProjection R hR)
  have hb : ∀ᵐ x ∂μ, ∀ r : ℝ, |g x r| ≤ C := by
    filter_upwards [] with x
    intro r
    calc
      |g x r| = ‖g x r‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖S x‖ := ContinuousMap.norm_coe_le_norm _ _
      _ ≤ C := hS x
  exact PParabolic.Analysis.Internal.tendsto_eLpNorm_superposition
    hsections hcont hb hzs hzm hz hq

/-- (manuscript, `lem:e5-superposition`): approximate a bounded
Carathéodory field on a compact state interval by a bounded simple family of
continuous state profiles, retaining the simultaneous lift and scalar-sup
error needed when the outer-time state is frozen. -/
theorem exists_simpleFunction_approximation_on_compact_state
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (M R : ℝ) (hR : 0 < R)
    (hm : ∀ r : ℝ, AEStronglyMeasurable
      (fun x : Y × PParabolic.FunctionSpaces.Evolution.Time b T => f x.1 x.2 r)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : ∀ᵐ x ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      Continuous (f x.1 x.2) ∧ ∀ r : ℝ, |f x.1 x.2 r| ≤ M)
    (P : ℕ → PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    (h : ℕ → ℝ) (hzero : Tendsto h atTop (𝓝 0))
    (hmesh : ∀ j (k : Fin (P j).count),
      (P j).point k.succ - (P j).point k.castSucc ≤ h j)
    {zs : ℕ → Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    {z : Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hzs : ∀ j, AEStronglyMeasurable (zs j)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hzm : AEStronglyMeasurable z
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hz : TendstoInMeasure (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      zs atTop z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Y × PParabolic.FunctionSpaces.Evolution.Time b T →
        C(Icc (-R) R, ℝ),
      AEStronglyMeasurable F (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      (∀ᵐ x ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
        (∀ r : Icc (-R) R, F x r = f x.1 x.2 r) ∧ ‖F x‖ ≤ M) ∧
      (∀ q : ℝ≥0∞, MemLp F q
        (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) ∧
      ∃ S : SimpleFunc (Y × PParabolic.FunctionSpaces.Evolution.Time b T)
          C(Icc (-R) R, ℝ),
        (∀ x, ‖S x‖ ≤ |M|) ∧
        (∀ᵐ x ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
          (⨆ r : Icc (-R) R, |f x.1 x.2 r - S x r|) = ‖F x - S x‖) ∧
        Integrable (fun x => F x - S x)
          (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
        Integrable (fun x => ⨆ r : Icc (-R) R, |f x.1 x.2 r - S x r|)
          (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
        (∫ x, ⨆ r : Icc (-R) R, |f x.1 x.2 r - S x r|
          ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) < ε ∧
        (∀ P : PParabolic.FunctionSpaces.TimeIntervalPartition b T,
          (∫ x, ‖PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct P
            (fun x => ⨆ r : Icc (-R) R, |f x.1 x.2 r - S x r|) x‖
            ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) ≤
          ∫ x, ⨆ r : Icc (-R) R, |f x.1 x.2 r - S x r|
            ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) ∧
        Tendsto (fun j => ∫ x, ‖PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct (P j) S x - S x‖
          ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) atTop (𝓝 0) ∧
        (∀ j (x : Y × PParabolic.FunctionSpaces.Evolution.Time b T)
          (r : Icc (-R) R),
          |(PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct (P j) S x) r - S x r| ≤
            ‖PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct (P j) S x - S x‖) ∧
        (∀ q : ℝ, 1 ≤ q → Tendsto (fun j => eLpNorm
          (fun x => S x (compactStateProjection R hR (zs j x)) -
            S x (compactStateProjection R hR (z x)))
          (ENNReal.ofReal q)
          (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) atTop (𝓝 0)) := by
  obtain ⟨F, hF, hchar, hLp, happrox⟩ :=
    PParabolic.Analysis.Internal.exists_compact_state_simple_approximation
    (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (fun x r => f x.1 x.2 r) M R hR hm hg
  obtain ⟨S, hS, hEq, hscalar, hsmall⟩ := happrox ε hε
  have hFint : Integrable F
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
    (hLp 1).integrable le_rfl
  have hSint : Integrable S
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
    S.integrable_of_isFiniteMeasure
  have hFS : Integrable (fun x => F x - S x)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := hFint.sub hSint
  have hcontract : ∀ P : PParabolic.FunctionSpaces.TimeIntervalPartition b T,
      (∫ x, ‖PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct P
        (fun x => ⨆ r : Icc (-R) R, |f x.1 x.2 r - S x r|) x‖
        ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) ≤
      ∫ x, ⨆ r : Icc (-R) R, |f x.1 x.2 r - S x r|
        ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
    intro P
    calc
      _ ≤ ∫ x, ‖(fun x => ⨆ r : Icc (-R) R,
          |f x.1 x.2 r - S x r|) x‖
          ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
        PParabolic.FunctionSpaces.TimeIntervalPartition.integral_norm_averageProduct_le μ P hscalar
      _ = ∫ x, ⨆ r : Icc (-R) R, |f x.1 x.2 r - S x r|
          ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
        apply integral_congr_ae
        filter_upwards [] with x
        have hnonneg : 0 ≤ ⨆ r : Icc (-R) R, |f x.1 x.2 r - S x r| :=
          Real.iSup_nonneg fun r => abs_nonneg _
        rw [Real.norm_of_nonneg hnonneg]
  have hcoeff : Tendsto
      (fun j => ∫ x, ‖PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct (P j) S x - S x‖
        ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.TimeIntervalPartition.tendsto_integral_norm_averageProduct_sub μ
      (PParabolic.FunctionSpaces.TimeIntervalPartition.left_lt_right (P 0)) P h hzero hmesh hSint
  have hfreeze : ∀ j (x : Y × PParabolic.FunctionSpaces.Evolution.Time b T)
      (r : Icc (-R) R),
      |(PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct (P j) S x) r - S x r| ≤
        ‖PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct (P j) S x - S x‖ := by
    intro j x r
    simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
      (ContinuousMap.norm_coe_le_norm
        (PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct (P j) S x - S x) r)
  have hstate : ∀ q : ℝ, 1 ≤ q → Tendsto (fun j => eLpNorm
      (fun x => S x (compactStateProjection R hR (zs j x)) -
        S x (compactStateProjection R hR (z x)))
      (ENNReal.ofReal q)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) atTop (𝓝 0) := by
    intro q hq
    exact tendsto_eLpNorm_compactStateSimple
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) hR S hS hzs hzm hz hq
  exact ⟨F, hF, hchar, hLp, S, hS, hEq, hFS, hscalar, hsmall,
    hcontract, hcoeff, hfreeze, hstate⟩

private theorem ae_frozen_partition_average_eq_eval
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    {R : ℝ} {F : Y × PParabolic.FunctionSpaces.Evolution.Time b T → C(Icc (-R) R, ℝ)}
    (hF : Integrable F (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hchar : ∀ᵐ x ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      ∀ r : Icc (-R) R, F x r = f x.1 x.2 r)
    (z : Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (w : Y × PParabolic.FunctionSpaces.Evolution.Time b T → Icc (-R) R)
    (hzw : ∀ x, z x = (w x : ℝ)) :
    ∀ᵐ x ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      PParabolic.Equation.Reaction.frozenPartitionAverage P f z x =
        (PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct P F x) (w x) := by
  classical
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  have hsections := Measure.ae_ae_of_ae_prod hchar
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsections,
    Measure.quasiMeasurePreserving_fst.ae hF.prod_right_ae] with x hxchar hxF
  unfold PParabolic.Equation.Reaction.frozenPartitionAverage PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct
  rw [← ContinuousMap.evalCLM_apply ℝ, map_sum]
  simp only [ContinuousMap.evalCLM_apply, Set.indicator_apply]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hcell : x.2.val ∈ Ioc (P.point k.castSucc) (P.point k.succ)
  · have hcell' : x.2 ∈ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k := hcell
    simp only [if_pos hcell, Set.mem_ofPred_eq, if_pos hcell']
    have hFcell : Integrable (fun s => F (x.1, s))
        (ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)) := hxF.integrableOn
    have hint :
        (∫ s, f x.1 s (z x) ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)) =
          ∫ s, F (x.1, s) (w x) ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) := by
      apply integral_congr_ae
      filter_upwards [hxchar.filter_mono
        (ae_mono Measure.restrict_le_self)] with s hs
      rw [hzw x]
      exact (hs (w x)).symm
    calc
      (∫ s, f x.1 s (z x) ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)) /
          (P.point k.succ - P.point k.castSucc) =
        (P.point k.succ - P.point k.castSucc)⁻¹ *
          ∫ s, F (x.1, s) (w x) ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k) := by
            rw [div_eq_mul_inv, hint]
            ring
      _ = ((P.point k.succ - P.point k.castSucc)⁻¹ •
          ∫ s, F (x.1, s) ∂ν.restrict (PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k)) (w x) := by
            rw [ContinuousMap.smul_apply, ContinuousMap.integral_apply hFcell]
            simp only [smul_eq_mul]
  · have hcell' : x.2 ∉ PParabolic.FunctionSpaces.TimeIntervalPartition.cell P k := by
      simpa [PParabolic.FunctionSpaces.TimeIntervalPartition.cell] using hcell
    simp only [if_neg hcell, Set.mem_ofPred_eq, if_neg hcell', ContinuousMap.zero_apply]

private theorem ae_frozen_partition_error_le
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T R : ℝ} (hR : 0 < R)
    (P : PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable
      (fun x : Y × PParabolic.FunctionSpaces.Evolution.Time b T => f x.1 x.2 r)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : ∀ᵐ x ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      Continuous (f x.1 x.2) ∧ ∀ r, |f x.1 x.2 r| ≤ M)
    (z : Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hz : AEStronglyMeasurable z
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    {F : Y × PParabolic.FunctionSpaces.Evolution.Time b T → C(Icc (-R) R, ℝ)}
    (hF : Integrable F (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hchar : ∀ᵐ x ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      ∀ r : Icc (-R) R, F x r = f x.1 x.2 r) :
    ∀ᵐ x ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      ‖PParabolic.Equation.Reaction.frozenPartitionAverage P f z x -
          f x.1 x.2 (z x)‖ ≤
        ‖PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct P F x - F x‖ +
          {x | R < ‖z x‖}.indicator (fun _ => 2 * |M|) x := by
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let w (x : Y × PParabolic.FunctionSpaces.Evolution.Time b T) : Icc (-R) R :=
    compactStateProjection R hR (z x)
  let zbar (x : Y × PParabolic.FunctionSpaces.Evolution.Time b T) : ℝ := w x
  have heval := ae_frozen_partition_average_eq_eval μ P f hF hchar zbar w
    (fun _ => rfl)
  have hbound := PParabolic.Equation.Reaction.ae_norm_frozenPartitionAverage_le μ P f M hm hg hz
  filter_upwards [heval, hchar, hbound, hg] with x hxeval hxchar hxbound hgx
  by_cases htail : R < ‖z x‖
  · rw [Set.indicator_of_mem (show x ∈ {x | R < ‖z x‖} from htail)]
    have hval : ‖f x.1 x.2 (z x)‖ ≤ |M| :=
      (hgx.2 (z x)).trans (le_abs_self M)
    calc
      ‖PParabolic.Equation.Reaction.frozenPartitionAverage P f z x -
          f x.1 x.2 (z x)‖ ≤
        ‖PParabolic.Equation.Reaction.frozenPartitionAverage P f z x‖ +
          ‖f x.1 x.2 (z x)‖ := norm_sub_le _ _
      _ ≤ |M| + |M| := add_le_add hxbound hval
      _ = 2 * |M| := by ring
      _ ≤ ‖PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct P F x - F x‖ + 2 * |M| := by
        linarith only [norm_nonneg (PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct P F x - F x)]
  · rw [Set.indicator_of_notMem (show x ∉ {x | R < ‖z x‖} from htail)]
    have hzle : ‖z x‖ ≤ R := le_of_not_gt htail
    have hzr : z x ∈ Icc (-R) R := by
      rw [Real.norm_eq_abs] at hzle
      exact abs_le.mp hzle
    have hw : (w x : ℝ) = z x := by
      change max (-R) (min (z x) R) = z x
      rw [max_eq_right (le_min hzr.1 (by linarith only [hR]))]
      exact min_eq_left hzr.2
    have havg :
        PParabolic.Equation.Reaction.frozenPartitionAverage P f z x =
          PParabolic.Equation.Reaction.frozenPartitionAverage P f zbar x := by
      simp [PParabolic.Equation.Reaction.frozenPartitionAverage, zbar, hw]
    have hlimit : F x (w x) = f x.1 x.2 (z x) := by
      rw [hxchar (w x), hw]
    calc
      ‖PParabolic.Equation.Reaction.frozenPartitionAverage P f z x -
          f x.1 x.2 (z x)‖ =
        ‖(PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct P F x - F x) (w x)‖ := by
          rw [havg, hxeval, ContinuousMap.sub_apply, hlimit]
      _ ≤ ‖PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct P F x - F x‖ :=
        ContinuousMap.norm_coe_le_norm _ _
      _ ≤ ‖PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct P F x - F x‖ + 0 :=
        le_add_of_nonneg_right (by norm_num)

private theorem tendsto_integral_norm_superposition_sub
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun x => f x r) μ)
    (hg : ∀ᵐ x ∂μ, Continuous (f x) ∧ ∀ r, |f x r| ≤ M)
    {zj : ℕ → X → ℝ} {z : X → ℝ}
    (hzj : ∀ j, AEStronglyMeasurable (zj j) μ)
    (hzm : AEStronglyMeasurable z μ) (hz : TendstoInMeasure μ zj atTop z) :
    Tendsto (fun j => ∫ x, ‖f x (zj j x) - f x (z x)‖ ∂μ) atTop (𝓝 0) := by
  have ht := PParabolic.Analysis.Internal.tendsto_eLpNorm_superposition
    hm (hg.mono fun _ hx => hx.1) (hg.mono fun _ hx => hx.2) hzj hzm hz
    (q := 1) le_rfl
  simp only [ENNReal.ofReal_one] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have heq (j : ℕ) :
      (eLpNorm (fun x => f x (zj j x) - f x (z x)) 1 μ).toReal =
        ∫ x, ‖f x (zj j x) - f x (z x)‖ ∂μ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact (integral_norm_eq_lintegral_enorm
      (((PParabolic.Analysis.Internal.aestronglyMeasurable_superposition hm
        (hg.mono fun _ hx => hx.1) (hzj j)).sub
        (PParabolic.Analysis.Internal.aestronglyMeasurable_superposition hm
          (hg.mono fun _ hx => hx.1) hzm)))).symm
  simpa only [Function.comp_def, heq, ENNReal.toReal_zero] using ht'

/-- (manuscript, `lem:e5-superposition`): convergence in measure gives eventual
uniform state tightness, hence (L^1) convergence of frozen averages after
compact-state truncation; the shared (2|M|) bound upgrades this to every
finite real exponent (q \ge 1), without any (L^r) assumption on the states. -/
theorem tendsto_eLpNorm_frozenPartitionAverage_sub_of_tendstoInMeasure
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (hbt : b < T)
    (P : ℕ → PParabolic.FunctionSpaces.TimeIntervalPartition b T)
    (h : ℕ → ℝ) (hzero : Tendsto h atTop (𝓝 0))
    (hmesh : ∀ j (k : Fin (P j).count),
      (P j).point k.succ - (P j).point k.castSucc ≤ h j)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable
      (fun x : Y × PParabolic.FunctionSpaces.Evolution.Time b T => f x.1 x.2 r)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : ∀ᵐ x ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      Continuous (f x.1 x.2) ∧ ∀ r, |f x.1 x.2 r| ≤ M)
    (zs : ℕ → Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (z : Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hzs : ∀ j, AEStronglyMeasurable (zs j)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hzm : AEStronglyMeasurable z
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hz : TendstoInMeasure
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) zs atTop z)
    {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun j => eLpNorm (fun y =>
      PParabolic.Equation.Reaction.frozenPartitionAverage (P j) f (zs j) y -
        f y.1 y.2 (z y)) (ENNReal.ofReal q)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) atTop (𝓝 0) := by
  let ν := μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  let a (j : ℕ) := PParabolic.Equation.Reaction.frozenPartitionAverage (P j) f (zs j)
  let c (j : ℕ) (x : Y × PParabolic.FunctionSpaces.Evolution.Time b T) :=
    f x.1 x.2 (zs j x)
  let d (x : Y × PParabolic.FunctionSpaces.Evolution.Time b T) :=
    f x.1 x.2 (z x)
  have hiA (j : ℕ) : Integrable (a j) ν :=
    (PParabolic.Equation.Reaction.memLp_frozenPartitionAverage μ (P j) f M hm hg (hzs j) 1).integrable le_rfl
  have hiC (j : ℕ) : Integrable (c j) ν :=
    (PParabolic.Analysis.Internal.memLp_superposition hm
      (hg.mono fun _ hx => hx.1) (hg.mono fun _ hx => hx.2) (hzs j) 1).integrable le_rfl
  have hiD : Integrable d ν :=
    (PParabolic.Analysis.Internal.memLp_superposition hm
      (hg.mono fun _ hx => hx.1) (hg.mono fun _ hx => hx.2) hzm 1).integrable le_rfl
  have hfirst := tendsto_integral_norm_superposition_sub ν
    (fun x r => f x.1 x.2 r) M hm hg hzs hzm hz
  have hL1 : Tendsto (fun j => ∫ x, ‖a j x - d x‖ ∂ν) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hη : 0 < ε / (6 * (|M| + 1)) := by positivity
    obtain ⟨R, hR, htail⟩ :=
      PParabolic.Equation.Internal.eventually_measure_norm_gt_lt_of_tendstoInMeasure
        ν hzm hz hη
    obtain ⟨F, hFm, hchar, hFLp, _⟩ :=
      exists_simpleFunction_approximation_on_compact_state μ f M R hR hm hg P h hzero hmesh
        hzs hzm hz (ε := 1) (by norm_num)
    have hFi : Integrable F ν := (hFLp 1).integrable le_rfl
    have hcoeff := PParabolic.FunctionSpaces.TimeIntervalPartition.tendsto_integral_norm_averageProduct_sub μ hbt P h hzero hmesh hFi
    let A (j : ℕ) := PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct (P j) F
    have hiAF (j : ℕ) : Integrable (fun x => A j x - F x) ν := by
      have hA : Integrable (A j) ν :=
        PParabolic.FunctionSpaces.TimeIntervalPartition.integrable_averageProduct μ (P j) hFi
      exact hA.sub hFi
    have hfirstε := hfirst.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))
    filter_upwards [htail, hcoeff.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)),
      hfirstε] with j hjtail hjA hjC
    let s := {x | R < ‖zs j x‖}
    have hs : NullMeasurableSet s ν :=
      nullMeasurableSet_lt aemeasurable_const (hzs j).norm.aemeasurable
    have hiS : Integrable (s.indicator (fun _ => 2 * |M|)) ν :=
      (integrable_const _).indicator₀ hs
    have herror : (∫ x, ‖a j x - c j x‖ ∂ν) ≤
        (∫ x, ‖A j x - F x‖ ∂ν) + ν.real s * (2 * |M|) := by
      calc
        _ ≤ ∫ x, (‖A j x - F x‖ + s.indicator (fun _ => 2 * |M|) x) ∂ν :=
          integral_mono_ae ((hiA j).sub (hiC j)).norm
            ((hiAF j).norm.add hiS)
            (ae_frozen_partition_error_le μ hR (P j) f M hm hg (zs j) (hzs j) hFi
              (hchar.mono fun _ hx => hx.1))
        _ = _ := by
          rw [integral_add (hiAF j).norm hiS, integral_indicator₀ hs,
            setIntegral_const, smul_eq_mul]
    have hscaled : ν.real s * (2 * |M|) ≤ ε / 3 := by
      calc
        _ ≤ (ε / (6 * (|M| + 1))) * (2 * (|M| + 1)) :=
          mul_le_mul hjtail.le (by linarith only [abs_nonneg M]) (by positivity) hη.le
        _ = ε / 3 := by field_simp; ring
    have htotal : (∫ x, ‖a j x - d x‖ ∂ν) ≤
        (∫ x, ‖a j x - c j x‖ ∂ν) + ∫ x, ‖c j x - d x‖ ∂ν := by
      calc
        _ ≤ ∫ x, (‖a j x - c j x‖ + ‖c j x - d x‖) ∂ν :=
          integral_mono ((hiA j).sub hiD).norm
            (((hiA j).sub (hiC j)).norm.add ((hiC j).sub hiD).norm)
            (fun x => norm_sub_le_norm_sub_add_norm_sub _ _ _)
        _ = _ := integral_add ((hiA j).sub (hiC j)).norm ((hiC j).sub hiD).norm
    have hjA' : (∫ x, ‖A j x - F x‖ ∂ν) < ε / 3 := by
      change (∫ x, ‖PParabolic.FunctionSpaces.TimeIntervalPartition.averageProduct (P j) F x - F x‖ ∂ν) < ε / 3 at hjA
      exact hjA
    have hjC' : (∫ x, ‖c j x - d x‖ ∂ν) < ε / 3 := by
      change (∫ x, ‖f x.1 x.2 (zs j x) - f x.1 x.2 (z x)‖ ∂ν) < ε / 3 at hjC
      exact hjC
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    change (∫ x, ‖a j x - d x‖ ∂ν) < ε
    linarith only [htotal, herror, hscaled, hjA', hjC']
  apply PParabolic.Analysis.Internal.tendsto_eLpNorm_zero_of_uniform_bound hq
    (fun j => (hiA j).sub hiD)
    (K := 2 * |M|) ?_ hL1
  intro j
  filter_upwards [PParabolic.Equation.Reaction.ae_norm_frozenPartitionAverage_le μ (P j) f M hm hg (hzs j), hg]
    with x hx hfx
  have hval : ‖f x.1 x.2 (z x)‖ ≤ |M| :=
    (hfx.2 (z x)).trans (le_abs_self M)
  calc
    ‖a j x - d x‖ ≤ ‖a j x‖ + ‖d x‖ := norm_sub_le _ _
    _ ≤ |M| + |M| := add_le_add hx hval
    _ = 2 * |M| := by ring

/-- (manuscript, `lem:e5-superposition`): the sequential arbitrary-partition
estimate gives the exact positive-real-mesh filter conclusion. -/
theorem tendsto_eLpNorm_frozenPartitionAverage_sub_pos_of_real_mesh
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (hbt : b < T) (P : ℝ → TimeIntervalPartition b T)
    (hmesh : ∀ h : ℝ, 0 < h → ∀ k : Fin (P h).count,
      (P h).point k.succ - (P h).point k.castSucc ≤ h)
    (f : Y → Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun y : Y × Time b T => f y.1 y.2 r)
      (μ.prod (timeMeasure b T)))
    (hg : ∀ᵐ y ∂μ.prod (timeMeasure b T),
      Continuous (f y.1 y.2) ∧ ∀ r, |f y.1 y.2 r| ≤ M)
    (zs : ℝ → Y × Time b T → ℝ) (z : Y × Time b T → ℝ)
    (hzs : ∀ h : ℝ, 0 < h → AEStronglyMeasurable (zs h) (μ.prod (timeMeasure b T)))
    (hzm : AEStronglyMeasurable z (μ.prod (timeMeasure b T)))
    (hz : TendstoInMeasure (μ.prod (timeMeasure b T)) zs (𝓝[>] (0 : ℝ)) z)
    {q : ℝ} (hq : 1 ≤ q) :
    (∀ h : ℝ, 0 < h → MemLp (frozenPartitionAverage (P h) f (zs h))
      (ENNReal.ofReal q) (μ.prod (timeMeasure b T))) ∧
    MemLp (fun y => f y.1 y.2 (z y)) (ENNReal.ofReal q)
      (μ.prod (timeMeasure b T)) ∧
    Tendsto (fun h => eLpNorm (fun y =>
      frozenPartitionAverage (P h) f (zs h) y - f y.1 y.2 (z y))
        (ENNReal.ofReal q) (μ.prod (timeMeasure b T))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let F : ℝ → ℝ≥0∞ := fun h => eLpNorm (fun y =>
    frozenPartitionAverage (P h) f (zs h) y - f y.1 y.2 (z y))
      (ENNReal.ofReal q) (μ.prod (timeMeasure b T))
  refine ⟨?_, ?_, ?_⟩
  · intro h hh
    exact PParabolic.Equation.Reaction.memLp_frozenPartitionAverage μ (P h) f M hm hg
      (hzs h hh) (ENNReal.ofReal q)
  · exact PParabolic.Analysis.Internal.memLp_superposition hm
      (hg.mono fun _ hy => hy.1) (hg.mono fun _ hy => hy.2) hzm (ENNReal.ofReal q)
  · change Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0)
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro u hu
    change Tendsto (fun j => F (u j)) atTop (𝓝 0)
    have hu' := (tendsto_nhdsWithin_iff.mp hu)
    let v : ℕ → ℝ := fun j => if 0 < u j then u j else (j + 1 : ℝ)⁻¹
    have hvpos : ∀ j, 0 < v j := by
      intro j
      dsimp [v]
      split_ifs with hj
      · exact hj
      · positivity
    have hv_eq : v =ᶠ[atTop] u := by
      filter_upwards [hu'.2] with j hj
      have hj' : 0 < u j := hj
      simp [v, hj']
    have hvzero : Tendsto v atTop (𝓝 0) := hu'.1.congr' hv_eq.symm
    have hvwithin : Tendsto v atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hvzero
        (Eventually.of_forall hvpos)
    have hseq := PParabolic.Equation.Reaction.tendsto_eLpNorm_frozenPartitionAverage_sub_of_tendstoInMeasure
      μ hbt (fun j => P (v j)) v hvzero
      (fun j k => hmesh (v j) (hvpos j) k) f M hm hg
      (fun j => zs (v j)) z (fun j => hzs (v j) (hvpos j)) hzm
      (hz.comp hvwithin) hq
    have hvF_eq : (fun j => F (v j)) =ᶠ[atTop] (fun j => F (u j)) := by
      filter_upwards [hu'.2] with j hj
      have hj' : 0 < u j := hj
      simp [F, v, hj']
    have hseq' : Tendsto (fun j => F (v j)) atTop (𝓝 0) := by
      simpa only [F, Function.comp_apply] using hseq
    exact hseq'.congr' hvF_eq

end PParabolic.Equation.Reaction
