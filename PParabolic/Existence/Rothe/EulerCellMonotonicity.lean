/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerCellContinuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Additional reusable continuity and monotonicity estimates for Euler sections. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.instEulerEnergyCoreddf39c1d (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm

local instance _root_.PParabolic.Existence.Internal.instEulerCellMonotonicity2b20216b {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.instEulerCellMonotonicitya068619a {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.instEulerCellMonotonicityf304d96a {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d

local instance _root_.PParabolic.Existence.Internal.instEulerCellMonotonicityc3dc5aae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.dual_sub_transfer {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b c d : StrongDual ℝ V) (z : V) (ha : a = c) (hb : b = d)
    (h : 0 ≤ (a-b) z) : 0 ≤ c z - d z := by
  subst c
  subst d
  exact h

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerB_pairing_difference_nonnegative_ae
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (v w : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t (v-w) - PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he w t (v-w) := by
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_ae d,
    PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_eq_operator_ae d epsilon he v,
    PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_eq_operator_ae d epsilon he w] with t ht hv hw
  have hm := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_monotone d epsilon he t ht v w
  exact @PParabolic.Existence.Internal.Existence.Rothe.dual_sub_transfer d.V
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v)
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht w)
    (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t) (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he w t)
    (v-w) (hv ht) (hw ht) hm

/-- Monotonicity passes to the actual Euler cell average. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_monotone {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v w : d.V) :
    0 ≤ (PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k -
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he w) k) (v-w) := by
  let μ := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)
  let Bv := PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v
  let Bw := PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he w
  have hv : Integrable Bv μ :=
    (PParabolic.Existence.Internal.Existence.Rothe.eulerB_integrable d epsilon he v).mono_measure Measure.restrict_le_self
  have hw : Integrable Bw μ :=
    (PParabolic.Existence.Internal.Existence.Rothe.eulerB_integrable d epsilon he w).mono_measure Measure.restrict_le_self
  have hpoint : ∀ᵐ t ∂μ, 0 ≤ Bv t (v-w) - Bw t (v-w) :=
    ae_restrict_of_ae (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)
      (PParabolic.Existence.Internal.Existence.Rothe.eulerB_pairing_difference_nonnegative_ae d epsilon he v w)
  have htau : 0 ≤ (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ := by
    apply inv_nonneg.mpr
    apply div_nonneg d.T_pos.le
    exact_mod_cast (Nat.zero_le N)
  exact @PParabolic.Existence.Internal.Existence.Rothe.integral_dual_difference_nonneg d.V
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    μ Bv Bw (v-w) hv hw hpoint (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ htau

/-- Fixed-time and cell-average monotonicity for the same source data. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_monotonicity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v w : d.V) :
    (0 ≤ (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v -
      PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht w) (v-w)) ∧
    (0 ≤ (PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k -
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he w) k) (v-w)) :=
  ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_monotone d epsilon he t ht v w,
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_monotone d epsilon he N hN k v w⟩

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.norm_power_class {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (p : PParabolic.Exponent)
    (u : Lp E p.q μ) :
    ∃ (m : MemLp (fun x => ‖u x‖ ^ (p.val - 1)) p.dual.q μ),
      ‖m.toLp (fun x => ‖u x‖ ^ (p.val - 1))‖ = ‖u‖ ^ (p.val - 1) := by
  let r : ℝ := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  have hm := (Lp.memLp u).norm_rpow_div (q := ENNReal.ofReal r) (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at hm
  have hexp : p.q / ENNReal.ofReal r = p.dual.q :=
    (ENNReal.ofReal_div_of_pos hr).symm
  rw [hexp] at hm
  refine ⟨hm, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_norm_rpow _ (Lp.aestronglyMeasurable u) hr]
  have heq : p.dual.q * ENNReal.ofReal r = p.q := by
    rw [← hexp]
    exact ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne'
      ENNReal.ofReal_ne_top
  rw [heq, ← ENNReal.toReal_rpow, ← Lp.norm_def]

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.clm_power_bound {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : V →L[ℝ] W) (v : V) (r : ℝ) (hr : 0 ≤ r) :
    ‖T v‖ ^ r ≤ ‖T‖ ^ r * ‖v‖ ^ r := by
  calc
    _ ≤ (‖T‖ * ‖v‖) ^ r := Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm v) hr
    _ = _ := Real.mul_rpow (norm_nonneg T) (norm_nonneg v)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.clm_power_nonneg {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : V →L[ℝ] W) (r : ℝ) :
    0 ≤ ‖T‖ ^ r := Real.rpow_nonneg (norm_nonneg T) r

/-- A pointwise coefficient bound controls all fixed-time capped penalty outputs. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime_norm_le {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ v : d.V,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht v‖ ≤ H := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let h := fun x : PParabolic.Space n => d.coefficient (x,t)
  let hc : MemLp h p.dual.q μ := ht.2.1.mono_exponent le_top
  refine ⟨‖hc.toLp h‖, norm_nonneg _, ?_⟩
  intro v
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime_ae d epsilon he t ht v,
    hc.coeFn_toLp] with x hp hh
  rw [hp, hh]
  let u := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) x - d.psiExtension (x,t)
  have hbound := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar_bounds (epsilon := epsilon) (s := u) he
  have habs : |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon u| ≤ 1 :=
    abs_le.mpr ⟨hbound.1, by linarith [hbound.2]⟩
  change ‖h x * PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon u‖ ≤ ‖h x‖
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  calc
    _ ≤ |h x| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = _ := mul_one _

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.clm_combine_growth {V X Y Z : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X →L[ℝ] Z) (P : Y →L[ℝ] Z) (f : V → X) (q : V → Y)
    (r : ℝ) (K H : ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hf : ∀ v, ‖f v‖ ≤ K * (1 + ‖v‖ ^ r))
    (hp : ∀ v, ‖q v‖ ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v,
      ‖F (f v) + P (q v)‖ ≤ M * (1 + ‖v‖ ^ r) := by
  refine ⟨‖F‖ * K + ‖P‖ * H, by positivity, ?_⟩
  intro v
  have hv : 0 ≤ ‖v‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
  have hh : H ≤ H * (1 + ‖v‖ ^ r) := by nlinarith [mul_nonneg hH hv]
  calc
    _ ≤ ‖F (f v)‖ + ‖P (q v)‖ := norm_add_le _ _
    _ ≤ ‖F‖ * (K * (1 + ‖v‖ ^ r)) +
        ‖P‖ * (H * (1 + ‖v‖ ^ r)) := by
      exact add_le_add
        ((F.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hf v) (norm_nonneg F)))
        ((P.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((hp v).trans hh) (norm_nonneg P)))
    _ = _ := by ring

/-- The record's bounded coefficient has one uniform bound on almost every
spatial time slice. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCoefficients_uniform_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        ‖d.coefficient (x,t)‖ ≤ H := by
  let H := lpNorm d.coefficient ∞ (PParabolic.Existence.Rothe.productMeasure d)
  have hcoeff : MemLp d.coefficient ∞ (PParabolic.Existence.Rothe.productMeasure d) :=
    PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d
  have hbound : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, ‖d.coefficient y‖ ≤ H :=
    ae_le_lpNorm_exponent_top hcoeff
  exact ⟨H, lpNorm_nonneg, PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialSections_ae d hbound⟩

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.continuous_integral_of_uniform_ball_bound {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (f : V → ℝ → W)
    (A : ℝ → V → W)
    (hsm : ∀ v, AEStronglyMeasurable (f v) μ)
    (hrep : ∀ v, f v =ᵐ[μ] fun t => A t v)
    (hcont : ∀ᵐ t ∂μ, Continuous (A t))
    (hbound : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ,
      ∀ᵐ t ∂μ, ∀ v, ‖v‖ ≤ R → ‖A t v‖ ≤ M) :
    Continuous (fun v => ∫ t, f v t ∂μ) := by
  apply continuous_iff_seqContinuous.mpr
  intro vs v hvs
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto vs hvs).subset_closedBall 0
  let R' := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  have hv : ∀ j, ‖vs j‖ ≤ R' := by
    intro j
    have hj := hR (Set.mem_range_self j)
    rw [Metric.mem_closedBall, dist_zero_right] at hj
    exact hj.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := hbound R' hR'
  have hrepAll : ∀ᵐ t ∂μ, ∀ j, f (vs j) t = A t (vs j) :=
    ae_all_iff.mpr (fun j => hrep (vs j))
  have hdom : ∀ j, ∀ᵐ t ∂μ, ‖f (vs j) t‖ ≤ (fun _ => M) t := by
    intro j
    filter_upwards [hM, hrep (vs j)] with t ht hr
    rw [hr]
    exact ht (vs j) (hv j)
  have hlim : ∀ᵐ t ∂μ,
      Tendsto (fun j => f (vs j) t) atTop (𝓝 (f v t)) := by
    filter_upwards [hrepAll, hrep v, hcont] with t hr hr0 ht
    have hh : (fun j => f (vs j) t) = fun j => A t (vs j) := funext hr
    rw [hh, hr0]
    exact (ht.tendsto v).comp hvs
  exact tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun j => hsm (vs j)) (integrable_const M) hdom hlim

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.lp_norm_bound_by_constant {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    (p : PParabolic.Exponent) (u : Lp E p.q μ) (M : ℝ) (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ M) :
    ‖u‖ ≤ M * μ.real Set.univ ^ (1 / p.val) := by
  let c := (Lp.const p.q μ) M
  have hc := Lp.coeFn_const p.q μ M
  have hn : ‖u‖ ≤ ‖c‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu, hc] with x hx hy
    change c x = M at hy
    rw [hy, Real.norm_eq_abs, abs_of_nonneg hM]
    exact hx
  have hcNorm := Lp.norm_const' p.q μ M p.q_ne_zero p.q_lt_top.ne
  simp only [PParabolic.Exponent.q_toReal, Real.norm_eq_abs, abs_of_nonneg hM] at hcNorm
  exact hn.trans hcNorm.le

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.clm_uniform_growth {V X Y Z : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X →L[ℝ] Z) (P : Y →L[ℝ] Z) (r K H : ℝ)
    (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : V → X) (q : V → Y),
      (∀ v, ‖f v‖ ≤ K * (1 + ‖v‖ ^ r)) →
      (∀ v, ‖q v‖ ≤ H) →
      ∀ v, ‖F (f v) + P (q v)‖ ≤ M * (1 + ‖v‖ ^ r) := by
  refine ⟨‖F‖ * K + ‖P‖ * H, by positivity, ?_⟩
  intro f q hf hp v
  have hv : 0 ≤ ‖v‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
  have hh : H ≤ H * (1 + ‖v‖ ^ r) := by nlinarith [mul_nonneg hH hv]
  calc
    _ ≤ ‖F (f v)‖ + ‖P (q v)‖ := norm_add_le _ _
    _ ≤ ‖F‖ * (K * (1 + ‖v‖ ^ r)) +
        ‖P‖ * (H * (1 + ‖v‖ ^ r)) := by
      exact add_le_add
        ((F.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hf v) (norm_nonneg F)))
        ((P.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((hp v).trans hh) (norm_nonneg P)))
    _ = _ := by ring

/-- Combine supplied flux and penalty bounds into a graph-dual Euler bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_uniform_growth_from_bounds {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (K H : ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
        (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d),
        (∀ v, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v‖ ≤
          K * (1 + ‖v‖ ^ (p.val - 1))) →
        (∀ v, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht v‖ ≤ H) →
        ∀ v, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v‖ ≤
          M * (1 + ‖v‖ ^ (p.val - 1)) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let PValue := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let P : Lp ℝ p.dual.q μ →L[ℝ] StrongDual ℝ d.V :=
    (PParabolic.Existence.Internal.Existence.Rothe.eulerDualPrecomposition PValue).comp
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q)
  let F : Lp (PParabolic.HilbertVec n) p.dual.q μ →L[ℝ] StrongDual ℝ d.V :=
    PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMap d
  obtain ⟨M, hM, hcombine⟩ := @PParabolic.Existence.Internal.Existence.Rothe.clm_uniform_growth d.V
    (Lp (PParabolic.HilbertVec n) p.dual.q μ) (Lp ℝ p.dual.q μ)
    (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
    F P (p.val - 1) K H hK hH
  refine ⟨M, hM, ?_⟩
  intro epsilon he t ht hf hp v
  change ‖F (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v) +
    P (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht v)‖ ≤ _
  exact hcombine (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht)
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht) hf hp v

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.continuous_integral_good_time {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (f : V → ℝ → W)
    (Good : ℝ → Prop) (A : ∀ t, Good t → V → W)
    (hgood : ∀ᵐ t ∂μ, Good t)
    (hsm : ∀ v, AEStronglyMeasurable (f v) μ)
    (hrep : ∀ v, ∀ᵐ t ∂μ, ∀ ht : Good t, A t ht v = f v t)
    (hcont : ∀ t ht, Continuous (A t ht))
    (hbound : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ,
      ∀ᵐ t ∂μ, ∀ ht : Good t, ∀ v, ‖v‖ ≤ R → ‖A t ht v‖ ≤ M) :
    Continuous (fun v => ∫ t, f v t ∂μ) :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerContinuousIntegralGoodTime μ f Good A hgood hsm hrep hcont hbound

end Wiener.Existence.Rothe
end
