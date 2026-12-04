/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator {n : ℕ} {p : PParabolic.Exponent} (_d : PParabolic.ShiftedObstacleData n p)
    (t : ℝ) : PParabolic.Space n × ℝ → ℝ :=
  fun y => if y.2 ∈ Set.Ioc (0 : ℝ) t then 1 else 0

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : ℝ) (f : PParabolic.Space n × ℝ → ℝ) : ℝ :=
  ∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d t y * f y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : ℝ) : ℝ :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d t (fun y => ‖d.aExtension y‖ ^ p.val)

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (t : ℝ) : ℝ :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d t (fun y => ‖G y‖ ^ p.val)

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : ℝ) : ℝ :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d t (fun _ => 1)

private theorem c20_background_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MemLp d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  have hQ : IsOpen d.Q := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d
  have hcont : ContinuousOn d.aExtension (closure d.Q) :=
    d.aExtension_smooth.continuousOn.mono d.aNeighborhood_contains_closedCylinder
  have hsmQ : AEStronglyMeasurable d.aExtension (volume.restrict d.Q) :=
    (hcont.mono subset_closure).aestronglyMeasurable hQ.measurableSet
  have hsm : AEStronglyMeasurable d.aExtension (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure, PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] using hsmQ
  obtain ⟨C, _hC, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (fun y => ‖d.aExtension y‖) hcont.norm
  refine MemLp.of_bound hsm C ?_
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict hQ.measurableSet
  filter_upwards [hself] with y hy
  have hle := hbound y (subset_closure hy)
  simpa only [Real.norm_eq_abs, abs_norm] using hle

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_background_integrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Integrable (fun y => ‖d.aExtension y‖ ^ p.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have ha : MemLp d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    Wiener.Resolutivity.Obstacle.c20_background_memLp d
  simpa only [PParabolic.Exponent.q_toReal] using ha.integrable_norm_rpow
    (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne

private theorem c20SliceMeasurable {n : ℕ} {p : PParabolic.Exponent} (_d : PParabolic.ShiftedObstacleData n p)
    (t : ℝ) : MeasurableSet {y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioc (0 : ℝ) t} :=
  measurableSet_preimage measurable_snd measurableSet_Ioc

private theorem c20Slice_integrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : ℝ) {f : PParabolic.Space n × ℝ → ℝ}
    (hf : Integrable f (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    Integrable (fun y => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d t y * f y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have h := hf.indicator (c20SliceMeasurable d t)
  have heq : (fun y => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d t y * f y) =
      {y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioc (0 : ℝ) t}.indicator f := by
    funext y
    simp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, Set.indicator]
  rw [heq]
  exact h

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_sliceIntegral_mono {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    {s t : ℝ} (hst : s ≤ t) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Integrable f (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hfn : ∀ y, 0 ≤ f y) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d s f ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d t f := by
  apply integral_mono_ae (Wiener.Resolutivity.Obstacle.c20Slice_integrable d s hf) (Wiener.Resolutivity.Obstacle.c20Slice_integrable d t hf)
  filter_upwards [] with y
  by_cases hs : y.2 ∈ Set.Ioc (0 : ℝ) s
  · have ht : y.2 ∈ Set.Ioc (0 : ℝ) t := by
      exact ⟨(Set.mem_Ioc.mp hs).1, (Set.mem_Ioc.mp hs).2.trans hst⟩
    simp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, hs, ht]
  · by_cases ht : y.2 ∈ Set.Ioc (0 : ℝ) t
    · simp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, hs, ht, hfn y]
    · simp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, hs, ht]

private theorem c20_slice_finite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  infer_instance

/-- The time-barrier forcing estimate on each source cylinder truncation. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_forcing_integral_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X → Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (w : d.X)
    (hPoint : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.q y * P w y ≤ y.2 * ‖d.q‖ ^ 2) :
    ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d s.val (fun y => d.q y * P w y) ≤
        s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val := by
  let μ₀ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := Wiener.Resolutivity.Obstacle.c20_slice_finite d
  have _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hqtop : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞ μ₀ := by
    change MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Lp.memLp d.q
  have hqdual : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) p.dual.q μ₀ :=
    hqtop.mono_exponent le_top
  have hqpair : Integrable (fun y => d.q y * P w y) μ₀ :=
    hqdual.integrable_mul (Lp.memLp (P w))
  intro s
  have hleftR := Wiener.Resolutivity.Obstacle.c20Slice_integrable d s.val hqpair
  have hrightR := Wiener.Resolutivity.Obstacle.c20Slice_integrable d s.val
    (integrable_const (s.val * ‖d.q‖ ^ 2))
  have hpoint : ∀ᵐ y ∂μ₀,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * (d.q y * P w y) ≤
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * (s.val * ‖d.q‖ ^ 2) := by
    filter_upwards [hPoint] with y hq
    by_cases hy : y.2 ∈ Set.Ioc (0 : ℝ) s.val
    · have htime := (Set.mem_Ioc.mp hy).2
      have hnorm : 0 ≤ ‖d.q‖ ^ 2 := sq_nonneg _
      have hbound : d.q y * P w y ≤ s.val * ‖d.q‖ ^ 2 := by
        calc
          d.q y * P w y ≤ y.2 * ‖d.q‖ ^ 2 := hq
          _ ≤ s.val * ‖d.q‖ ^ 2 := mul_le_mul_of_nonneg_right htime hnorm
      simpa [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, hy] using hbound
    · simp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, hy]
  have hmono := integral_mono_ae hleftR hrightR hpoint
  have hleft : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d s.val (fun y => d.q y * P w y) =
      ∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * (d.q y * P w y) ∂μ₀ := rfl
  have hright : s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val =
      ∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * (s.val * ‖d.q‖ ^ 2) ∂μ₀ := by
    calc
      _ = ∫ y, (s.val * ‖d.q‖ ^ 2) *
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * 1) ∂μ₀ := by
        rw [integral_const_mul]
        rfl
      _ = ∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * (s.val * ‖d.q‖ ^ 2) ∂μ₀ := by
        apply integral_congr_ae
        filter_upwards [] with y
        ring
  rw [hleft, hright]
  simpa [μ₀] using hmono

/-- The restricted-time coercive inequality for the canonical solution fields. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_integrated_at_time_with_constants {n : ℕ} {p : PParabolic.Exponent}
    (c C : ℝ)
    (hcoer : ∀ {n : ℕ}, 1 ≤ n → ∀ (δ : NNReal),
      (2 < p.val → δ = 0) → ∀ (a z : PParabolic.HilbertVec n),
        c * ‖z‖ ^ p.val - C * (‖a‖ ^ p.val + (δ : ℝ) ^ p.val) ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z ∧
        (2 < p.val → c * ‖z‖ ^ p.val ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z))
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X → Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (w : d.X) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hEnergy : ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      (1 / 2 : ℝ) * ‖U s‖ ^ 2 +
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y)
          else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          (d.q y + mu y) * P w y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hPoint : (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, mu y * P w y ≤ 0) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        d.q y * P w y ≤ y.2 * ‖d.q‖ ^ 2)) :
    ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
        if p.val ≤ 2 then
          (1 / 2 : ℝ) * ‖U s‖ ^ 2 +
              c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) s.val ≤
            C * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d s.val +
              C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val +
              s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val
        else
          (1 / 2 : ℝ) * ‖U s‖ ^ 2 +
              c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) s.val ≤
            s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val := by
  intro s
  let μ₀ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let R : Set (PParabolic.Space n × ℝ) := {y | y.2 ∈ Set.Ioc (0 : ℝ) s.val}
  have hfinite : IsFiniteMeasure μ₀ := Wiener.Resolutivity.Obstacle.c20_slice_finite d
  let _ : IsFiniteMeasure μ₀ := hfinite
  have hdata := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_product_integrability d 1 (by norm_num) (P w) (Gm w)
  have hflux : Integrable (fun y =>
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y)) μ₀ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hdata.1 (Lp.memLp (Gm w))
  have hgrad : Integrable (fun y => ‖Gm w y‖ ^ p.val) μ₀ := hdata.2.2.2.2.1
  have hqpair : Integrable (fun y => d.q y * P w y) μ₀ := hdata.2.2.2.1
  have _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hmuDual : MemLp (fun y => mu y) p.dual.q μ₀ :=
    (Lp.memLp mu).mono_exponent le_top
  have hmupair : Integrable (fun y => mu y * P w y) μ₀ :=
    hmuDual.integrable_mul (Lp.memLp (P w))
  have hsum : (fun y => (d.q y + mu y) * P w y) =ᵐ[μ₀]
      fun y => d.q y * P w y + mu y * P w y := by
    filter_upwards [] with y
    ring
  have hsource : Integrable (fun y => (d.q y + mu y) * P w y) μ₀ :=
    (hqpair.add hmupair).congr hsum.symm
  have haMem : MemLp d.aExtension p.q μ₀ := Wiener.Resolutivity.Obstacle.c20_background_memLp d
  have ha : Integrable (fun y => ‖d.aExtension y‖ ^ p.val) μ₀ := by
    simpa only [PParabolic.Exponent.q_toReal] using (haMem).integrable_norm_rpow
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have hvol : Integrable (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) μ₀ := integrable_const _
  have hfluxR := Wiener.Resolutivity.Obstacle.c20Slice_integrable d s.val hflux
  have hgradR := Wiener.Resolutivity.Obstacle.c20Slice_integrable d s.val hgrad
  have haR := Wiener.Resolutivity.Obstacle.c20Slice_integrable d s.val ha
  have hsourceR := Wiener.Resolutivity.Obstacle.c20Slice_integrable d s.val hsource
  have hvolR := Wiener.Resolutivity.Obstacle.c20Slice_integrable d s.val hvol
  have hd : 2 < p.val → d.delta = 0 := by
    intro hp
    have hr := d.delta_range
    rw [if_neg (not_le_of_gt hp)] at hr
    exact hr
  have hRpoint : ∀ᵐ y ∂μ₀,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * ((d.q y + mu y) * P w y) ≤
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * (s.val * ‖d.q‖ ^ 2) := by
    filter_upwards [hPoint.1, hPoint.2] with y hμ hq
    by_cases hy : y ∈ R
    · change y.2 ∈ Set.Ioc (0 : ℝ) s.val at hy
      have htime := Set.mem_Ioc.mp hy
      have hM : 0 ≤ ‖d.q‖ ^ 2 := sq_nonneg _
      have hsrc : (d.q y + mu y) * P w y ≤ y.2 * ‖d.q‖ ^ 2 := by
        have hm : mu y * P w y ≤ 0 := hμ
        calc
          (d.q y + mu y) * P w y = d.q y * P w y + mu y * P w y := by ring
          _ ≤ d.q y * P w y := by linarith
          _ ≤ y.2 * ‖d.q‖ ^ 2 := hq
      simp only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, if_pos hy, one_mul]
      nlinarith
    · change y.2 ∉ Set.Ioc (0 : ℝ) s.val at hy
      simp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, hy]
  have hsourceConstR := Wiener.Resolutivity.Obstacle.c20Slice_integrable d s.val
    (integrable_const (s.val * ‖d.q‖ ^ 2))
  have hsourceBound := integral_mono_ae hsourceR hsourceConstR hRpoint
  have hsourceBound' :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d s.val (fun y => (d.q y + mu y) * P w y) ≤
        s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val := by
    have hleft :
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d s.val (fun y => (d.q y + mu y) * P w y) =
          ∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * ((d.q y + mu y) * P w y) ∂μ₀ := rfl
    have hright :
        s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val =
          ∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * (s.val * ‖d.q‖ ^ 2) ∂μ₀ := by
      calc
        _ = ∫ y, (s.val * ‖d.q‖ ^ 2) *
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * 1) ∂μ₀ := by
          rw [integral_const_mul]
          rfl
        _ = ∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * (s.val * ‖d.q‖ ^ 2) ∂μ₀ := by
          apply integral_congr_ae
          filter_upwards [] with y
          ring
    rw [hleft, hright]
    simpa [μ₀] using hsourceBound
  have hsourceIdentity :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d s.val (fun y => (d.q y + mu y) * P w y) =
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          (d.q y + mu y) * P w y else 0) ∂μ₀ := by
    simp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, μ₀]
  have hfluxIdentity :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d s.val (fun y =>
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y)) =
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y)
          else 0) ∂μ₀ := by
    simp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, μ₀]
  have hcoercivityIntegral :
      c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) s.val ≤
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d s.val (fun y =>
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y)) +
          C * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d s.val +
          C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val := by
    have hpoint : ∀ᵐ y ∂μ₀,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * (c * ‖Gm w y‖ ^ p.val) ≤
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y *
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y) +
          (C * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * ‖d.aExtension y‖ ^ p.val) +
          C * (d.delta : ℝ) ^ p.val *
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * 1)) := by
      filter_upwards [] with y
      by_cases hy : y ∈ R
      · have hco := hcoer d.dimension_pos d.delta hd
          (d.aExtension y) (Gm w y)
        have hco' : c * ‖Gm w y‖ ^ p.val -
            C * (‖d.aExtension y‖ ^ p.val + (d.delta : ℝ) ^ p.val) ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y) := by
          simpa [PParabolic.Existence.Internal.shiftedFlux] using hco.1
        change y.2 ∈ Set.Ioc (0 : ℝ) s.val at hy
        simp only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, if_pos hy, one_mul]
        nlinarith
      · change y.2 ∉ Set.Ioc (0 : ℝ) s.val at hy
        simp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, hy]
    have hleftInt :
        Integrable (fun y => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y *
          (c * ‖Gm w y‖ ^ p.val)) μ₀ :=
      Wiener.Resolutivity.Obstacle.c20Slice_integrable d s.val (hgrad.const_mul c)
    have hrightInt :
        Integrable (fun y =>
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y *
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y) +
          (C * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * ‖d.aExtension y‖ ^ p.val) +
          C * (d.delta : ℝ) ^ p.val *
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * 1)))
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
      exact hfluxR.add ((haR.const_mul C).add
        (hvolR.const_mul (C * (d.delta : ℝ) ^ p.val)))
    have hmono := integral_mono_ae hleftInt hrightInt hpoint
    have hleftEq :
        (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y *
          (c * ‖Gm w y‖ ^ p.val) ∂μ₀) =
          c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) s.val := by
      calc
        _ = ∫ y, c * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y *
            ‖Gm w y‖ ^ p.val) ∂μ₀ := by
          apply integral_congr_ae
          filter_upwards [] with y
          ring
        _ = c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) s.val := by
          rw [integral_const_mul]
          rfl
    have hfluxEq :
        (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y *
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y) ∂μ₀) =
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d s.val (fun y =>
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y)) := rfl
    have hAeq :
        (∫ y, C * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y *
          ‖d.aExtension y‖ ^ p.val) ∂μ₀) =
          C * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d s.val := by
      rw [integral_const_mul]
      rfl
    have hVeq :
        (∫ y, C * (d.delta : ℝ) ^ p.val *
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * 1) ∂μ₀) =
          C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val := by
      rw [integral_const_mul]
      rfl
    have hrightEq :
        (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y *
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y) +
          (C * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * ‖d.aExtension y‖ ^ p.val) +
          C * (d.delta : ℝ) ^ p.val *
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * 1)) ∂μ₀) =
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d s.val (fun y =>
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y)) +
          (C * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d s.val +
          C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val) := by
      calc
        _ = (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y *
              inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y)
              ∂μ₀) +
            ∫ y, C * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * ‖d.aExtension y‖ ^ p.val) +
              C * (d.delta : ℝ) ^ p.val *
                (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * 1) ∂μ₀ := by
          simpa only [Pi.add_apply] using integral_add hfluxR
            ((haR.const_mul C).add (hvolR.const_mul (C * (d.delta : ℝ) ^ p.val)))
        _ = (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y *
              inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y)
              ∂μ₀) +
            ((∫ y, C * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * ‖d.aExtension y‖ ^ p.val)
              ∂μ₀) +
              ∫ y, C * (d.delta : ℝ) ^ p.val *
                (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * 1) ∂μ₀) := by
          simpa only [Pi.add_apply] using congrArg (fun z => (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y *
              inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y)
              ∂μ₀) + z)
            (integral_add (haR.const_mul C)
              (hvolR.const_mul (C * (d.delta : ℝ) ^ p.val)))
        _ = _ := by rw [hfluxEq, hAeq, hVeq]
    calc
      _ = ∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y *
            (c * ‖Gm w y‖ ^ p.val) ∂μ₀ := hleftEq.symm
      _ ≤ ∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y *
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y) +
          (C * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * ‖d.aExtension y‖ ^ p.val) +
          C * (d.delta : ℝ) ^ p.val *
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * 1)) ∂μ₀ := hmono
      _ = _ := by simpa [← add_assoc] using hrightEq
  by_cases hp : p.val ≤ 2
  · have htime := hEnergy s
    rw [← hfluxIdentity, ← hsourceIdentity] at htime
    have hmain :
        (1 / 2 : ℝ) * ‖U s‖ ^ 2 +
            c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) s.val ≤
          C * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d s.val +
            C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val +
            s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val := by
      linarith [hcoercivityIntegral, hsourceBound']
    simpa [hp] using hmain
  · have hp' : 2 < p.val := lt_of_not_ge hp
    have hstrongPoint : ∀ᵐ y ∂μ₀,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y * (c * ‖Gm w y‖ ^ p.val) ≤
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y *
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y) := by
      filter_upwards [] with y
      by_cases hy : y ∈ R
      · change y.2 ∈ Set.Ioc (0 : ℝ) s.val at hy
        have h := (hcoer d.dimension_pos d.delta hd
          (d.aExtension y) (Gm w y)).2 hp'
        have h' : c * ‖Gm w y‖ ^ p.val ≤
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y) := by
          simpa [PParabolic.Existence.Internal.shiftedFlux] using h
        simp only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, if_pos hy, one_mul]
        exact h'
      · change y.2 ∉ Set.Ioc (0 : ℝ) s.val at hy
        simp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, hy]
    have hcoerInt := integral_mono_ae
      (Wiener.Resolutivity.Obstacle.c20Slice_integrable d s.val (hgrad.const_mul c)) hfluxR hstrongPoint
    have hstrong :
        c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) s.val ≤
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d s.val (fun y =>
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y)) := by
      have hleft :
          (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y *
            (c * ‖Gm w y‖ ^ p.val) ∂μ₀) =
            c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) s.val := by
        calc
          _ = ∫ y, c * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator d s.val y *
              ‖Gm w y‖ ^ p.val) ∂μ₀ := by
            apply integral_congr_ae
            filter_upwards [] with y
            ring
          _ = c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) s.val := by
            rw [integral_const_mul]
            rfl
      rw [hleft] at hcoerInt
      simpa [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, μ₀] using hcoerInt
    have htime := hEnergy s
    rw [← hfluxIdentity, ← hsourceIdentity] at htime
    have hmain :
        (1 / 2 : ℝ) * ‖U s‖ ^ 2 +
          c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) s.val ≤
          s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val := by
      linarith [hstrong, hsourceBound']
    simpa [hp] using hmain

/-- The restricted-time estimate with constants selected from the p-only coercivity theorem. -/
private theorem cData_C20_integrated_at_time {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X → Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (w : d.X) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hEnergy : ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      (1 / 2 : ℝ) * ‖U s‖ ^ 2 +
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y)) (Gm w y)
          else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          (d.q y + mu y) * P w y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hPoint : (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, mu y * P w y ≤ 0) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        d.q y * P w y ≤ y.2 * ‖d.q‖ ^ 2)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
        if p.val ≤ 2 then
          (1 / 2 : ℝ) * ‖U s‖ ^ 2 +
              c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) s.val ≤
            C * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d s.val +
              C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val +
              s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val
        else
          (1 / 2 : ℝ) * ‖U s‖ ^ 2 +
              c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (Gm w) s.val ≤
            s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val := by
  obtain ⟨c, C, hc, hC, hcoer⟩ := PParabolic.Existence.Internal.shiftedFlux_coercivity p
  refine ⟨c, C, hc, hC, ?_⟩
  intro s
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_integrated_at_time_with_constants c C hcoer d P Gm w U mu
    hEnergy hPoint s

end Wiener.Resolutivity.Obstacle
end
