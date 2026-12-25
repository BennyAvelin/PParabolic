/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ReactionDualConstruction
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.Output
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.BoundedDualSelection
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual.BoundedConstruction
import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.Analysis.Monotone.VectorSuperposition
public import PParabolic.Existence.Rothe.TimeFlux
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Source flux bounds for a time-dependent graph element. -/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle



local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10GraphNormedAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10GraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10XNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10GraphNormedAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10XSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10GraphNormedAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ
    (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10GraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProductModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10XNormed d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10XSpace d)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10DualNormedAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10GraphNormedAdd p hD) inferInstance inferInstance inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10GraphNormedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10DualNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10GraphNormedAdd p hD).toSeminormedAddCommGroup inferInstance inferInstance inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10GraphNormedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10CLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := F) (𝕜' := ℝ)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv_existsUnique {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ∃! e : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≃ₗᵢ[ℝ]
        Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.q
          (PParabolic.FunctionSpaces.timeMeasure d.T),
      ∀ f, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        (e f t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
          fun x => f (x,t) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  let _ : IsSeparable (PParabolic.FunctionSpaces.spatialMeasure d.D) := inferInstance
  obtain ⟨e, he, _⟩ :=
    PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
      (α := PParabolic.Space n) (β := ℝ) (E := PParabolic.HilbertVec n)
      (μ := PParabolic.FunctionSpaces.spatialMeasure d.D) (ν := PParabolic.FunctionSpaces.timeMeasure d.T) p
  refine ⟨e, he, ?_⟩
  intro e' he'
  apply LinearIsometryEquiv.ext
  intro f
  apply Lp.ext
  filter_upwards [he f, he' f] with t h₁ h₂
  exact Lp.ext (h₂.trans h₁.symm)

noncomputable def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≃ₗᵢ[ℝ]
      Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.q
        (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv_existsUnique d).exists

noncomputable def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) :
    Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j : PParabolic.MixedGraph p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  let J : d.X →L[ℝ]
      Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    j.compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
  exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv d).symm
    (J u)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct_spec {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u) t :
        PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
          fun x => (u.val t).val.fst.val.snd x) ∧
    ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u‖ ≤ ‖u‖ := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let j : PParabolic.MixedGraph p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  let J : d.X →L[ℝ] Lp (Lp (PParabolic.HilbertVec n) p.q μ) p.q ν :=
    j.compLpL p.q ν
  let r := J u
  let e := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv d
  let g := e.symm r
  have hsec : ∀ᵐ t ∂ν,
      (e g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
        fun x => (u.val t).val.fst.val.snd x := by
    have hr : ∀ᵐ t ∂ν, r t = j (u.val t) := by
      filter_upwards [j.coeFn_compLpL u] with t ht
      exact ht
    filter_upwards [hr] with t hrt
    have hEq : e g = r := e.apply_symm_apply r
    have hEt : e g t = r t := congrArg (fun f => f t) hEq
    have hrt' : r t = j (u.val t) := hrt
    have hval : (e g t : PParabolic.Space n → PParabolic.HilbertVec n) =
        (j (u.val t) : PParabolic.Space n → PParabolic.HilbertVec n) := by
      exact congrArg (fun z : Lp (PParabolic.HilbertVec n) p.q μ =>
        (z : PParabolic.Space n → PParabolic.HilbertVec n)) (hEt.trans hrt')
    have hsrc : (j (u.val t) : PParabolic.Space n → PParabolic.HilbertVec n) =
        fun x => (u.val t).val.fst.val.snd x :=
      congrArg (fun z : Lp (PParabolic.HilbertVec n) p.q μ =>
        (z : PParabolic.Space n → PParabolic.HilbertVec n)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply d (u.val t))
    exact (EventuallyEq.of_eq hval).trans (EventuallyEq.of_eq hsrc)
  have hj (v : PParabolic.MixedGraph p hD) : ‖j v‖ ≤ ‖v‖ := by
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply]
    calc
      ‖v.val.fst.val.snd‖ ≤ ‖v.val.fst.val‖ := WithLp.norm_snd_le _ _
      _ = ‖v.val.fst‖ := rfl
      _ ≤ ‖v.val.fst‖ + ‖v.val.snd‖ := le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ ‖v‖ := by rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm]
  have htime_ae : ∀ᵐ t ∂ν, ‖r t‖ ≤ ‖u.val t‖ := by
    filter_upwards [j.coeFn_compLpL u] with t ht
    calc
      ‖r t‖ = ‖j (u.val t)‖ := congrArg (fun z => ‖z‖) ht
      _ ≤ ‖u.val t‖ := hj (u.val t)
  have htime : ‖r‖ ≤ ‖u‖ := Lp.norm_le_norm_of_ae_le htime_ae
  have hnorm : ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u‖ ≤ ‖u‖ := by
    dsimp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct]
    calc
      _ = ‖r‖ := e.symm.norm_map _
      _ ≤ ‖u‖ := htime
  exact ⟨hsec, hnorm⟩



theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_aExtension_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MemLp d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  let hQ : IsOpen d.Q := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d
  have hcont : ContinuousOn d.aExtension (closure d.Q) :=
    d.aExtension_smooth.continuousOn.mono d.aNeighborhood_contains_closedCylinder
  have hsmQ : AEStronglyMeasurable d.aExtension (volume.restrict d.Q) :=
    (hcont.mono subset_closure).aestronglyMeasurable hQ.measurableSet
  have hsm : AEStronglyMeasurable d.aExtension (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure, PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] using hsmQ
  obtain ⟨C, hC, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (fun y => ‖d.aExtension y‖) hcont.norm
  refine MemLp.of_bound hsm C ?_
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict hQ.measurableSet
  filter_upwards [hself] with y hy
  simpa only [Real.norm_eq_abs, abs_norm] using
    hbound y (subset_closure hy)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rpow_sum_estimate (r a b : ℝ) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have h : a + b ≤ 2 * max a b := by
    have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith
  have hm : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha r)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb r)
  calc
    (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (by positivity) h hr.le
    _ = (2 : ℝ) ^ r * (max a b) ^ r := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) :=
      mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (by norm_num) _)

private theorem norm_power_class {α E : Type*} [MeasurableSpace α]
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
    exact ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  rw [heq, ← ENNReal.toReal_rpow, ← Lp.norm_def]

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.vectorNemytskii_norm_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent)
    (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ z, AEStronglyMeasurable (fun x => G x z) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    (g : α → ℝ) (hg : MemLp g p.dual.q μ) (C : ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C * (g x + ‖z‖ ^ (p.val - 1)))
    (u : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG u‖ ≤
      |C| * (‖hg.toLp g‖ + ‖u‖ ^ (p.val - 1)) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.vectorNemytskii_norm_bound p G hm hc g hg C hG u



theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (grad : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
      (grad y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  have hA := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_aExtension_memLp d
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n → PParabolic.HilbertVec n := fun y z =>
    PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z
  have hm : ∀ z, AEStronglyMeasurable (fun y => G y z) μ := by
    intro z
    change AEStronglyMeasurable
      (fun y => PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + z) -
        PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y)) μ
    exact (PParabolic.Existence.Internal.continuous_regularizedFlux p d.delta).comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.add aestronglyMeasurable_const) |>.sub
        ((PParabolic.Existence.Internal.continuous_regularizedFlux p d.delta).comp_aestronglyMeasurable hA.aestronglyMeasurable)
  have hc : ∀ᵐ y ∂μ, Continuous (G y) := by
    filter_upwards with y
    change Continuous (fun z =>
      PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + z) -
        PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y))
    exact (PParabolic.Existence.Internal.continuous_regularizedFlux p d.delta).comp
        (continuous_const.add continuous_id) |>.sub continuous_const
  let r : ℝ := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  let g : PParabolic.Space n × ℝ → ℝ := fun y => (‖d.aExtension y‖ + (d.delta : ℝ)) ^ r
  have hbase : MemLp (fun y => ‖d.aExtension y‖ + (d.delta : ℝ)) p.q μ :=
    hA.norm.add (memLp_const (d.delta : ℝ))
  have hg : MemLp g p.dual.q μ := by
    have hp := hbase.norm_rpow_div (q := ENNReal.ofReal r) (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr.le] at hp
    have he : p.q / ENNReal.ofReal r = p.dual.q :=
      (ENNReal.ofReal_div_of_pos hr).symm
    rw [he] at hp
    convert hp using 1
    funext y
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  obtain ⟨K, hK, hbound⟩ := PParabolic.Existence.Internal.shiftedFlux_growth p
  have hsing : p.val ≤ 2 → 0 < d.delta := by
    intro hp
    have hd := d.delta_range
    rw [if_pos hp] at hd
    exact hd.1
  have hdeg : 2 < p.val → d.delta = 0 := by
    intro hp
    have hd := d.delta_range
    rw [if_neg (not_le_of_gt hp)] at hd
    exact hd
  let K' : ℝ := K * (2 : ℝ) ^ r
  have hG : ∀ᵐ y ∂μ, ∀ z, ‖G y z‖ ≤ K' * (g y + ‖z‖ ^ r) := by
    filter_upwards with y
    intro z
    have h0 := hbound d.dimension_pos d.delta hsing hdeg (d.aExtension y) z
    have heq : ‖d.aExtension y‖ + ‖z‖ + (d.delta : ℝ) =
        (‖d.aExtension y‖ + (d.delta : ℝ)) + ‖z‖ := by ring
    rw [heq] at h0
    have h1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rpow_sum_estimate r (‖d.aExtension y‖ + (d.delta : ℝ))
      ‖z‖ hr (by positivity) (norm_nonneg z)
    change ‖PParabolic.Existence.Internal.shiftedFlux p d.delta (fun _ : Unit => d.aExtension y) () z‖ ≤ _
    calc
      _ ≤ K * ((‖d.aExtension y‖ + (d.delta : ℝ)) + ‖z‖) ^ r := h0
      _ ≤ K * ((2 : ℝ) ^ r * (g y + ‖z‖ ^ r)) :=
        mul_le_mul_of_nonneg_left h1 hK.le
      _ = K' * (g y + ‖z‖ ^ r) := by dsimp [K']; ring
  exact PParabolic.Analysis.Internal.vector_superposition_memLp p G hm hc g hg K' hG (Lp.memLp grad)

/-- The source shifted flux for the actual time-dependent graph element. -/
noncomputable def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u)).toLp
    (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y))

/-- The product-Lp class is the flux of the corresponding graph gradient. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) :
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y) :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u)).coeFn_toLp



private theorem cDataTimeFlux_bound_of_gradient {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (grad : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (M : ℝ) (hM : 0 ≤ M) (hgradNorm : ‖grad‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        ((flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
          fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (grad y)) ∧
        ‖flux‖ ≤ C := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  have hA := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_aExtension_memLp d
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n → PParabolic.HilbertVec n := fun y z =>
    PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z
  have hm : ∀ z, AEStronglyMeasurable (fun y => G y z) μ := by
    intro z
    change AEStronglyMeasurable
      (fun y => PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + z) -
        PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y)) μ
    exact (PParabolic.Existence.Internal.continuous_regularizedFlux p d.delta).comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.add aestronglyMeasurable_const) |>.sub
        ((PParabolic.Existence.Internal.continuous_regularizedFlux p d.delta).comp_aestronglyMeasurable hA.aestronglyMeasurable)
  have hc : ∀ᵐ y ∂μ, Continuous (G y) := by
    filter_upwards with y
    change Continuous (fun z =>
      PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + z) -
        PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y))
    exact (PParabolic.Existence.Internal.continuous_regularizedFlux p d.delta).comp
        (continuous_const.add continuous_id) |>.sub continuous_const
  let r : ℝ := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  let g : PParabolic.Space n × ℝ → ℝ := fun y => (‖d.aExtension y‖ + (d.delta : ℝ)) ^ r
  have hbase : MemLp (fun y => ‖d.aExtension y‖ + (d.delta : ℝ)) p.q μ :=
    hA.norm.add (memLp_const (d.delta : ℝ))
  have hg : MemLp g p.dual.q μ := by
    have hp := hbase.norm_rpow_div (q := ENNReal.ofReal r) (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr.le] at hp
    have he : p.q / ENNReal.ofReal r = p.dual.q :=
      (ENNReal.ofReal_div_of_pos hr).symm
    rw [he] at hp
    convert hp using 1
    funext y
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  obtain ⟨K, hK, hbound⟩ := PParabolic.Existence.Internal.shiftedFlux_growth p
  have hsing : p.val ≤ 2 → 0 < d.delta := by
    intro hp
    have hd := d.delta_range
    rw [if_pos hp] at hd
    exact hd.1
  have hdeg : 2 < p.val → d.delta = 0 := by
    intro hp
    have hd := d.delta_range
    rw [if_neg (not_le_of_gt hp)] at hd
    exact hd
  let K' : ℝ := K * (2 : ℝ) ^ r
  have hG : ∀ᵐ y ∂μ, ∀ z, ‖G y z‖ ≤ K' * (g y + ‖z‖ ^ r) := by
    filter_upwards with y
    intro z
    have h0 := hbound d.dimension_pos d.delta hsing hdeg (d.aExtension y) z
    have heq : ‖d.aExtension y‖ + ‖z‖ + (d.delta : ℝ) =
        (‖d.aExtension y‖ + (d.delta : ℝ)) + ‖z‖ := by ring
    rw [heq] at h0
    have h1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rpow_sum_estimate r (‖d.aExtension y‖ + (d.delta : ℝ))
      ‖z‖ hr (by positivity) (norm_nonneg z)
    change ‖PParabolic.Existence.Internal.shiftedFlux p d.delta (fun _ : Unit => d.aExtension y) () z‖ ≤ _
    calc
      _ ≤ K * ((‖d.aExtension y‖ + (d.delta : ℝ)) + ‖z‖) ^ r := h0
      _ ≤ K * ((2 : ℝ) ^ r * (g y + ‖z‖ ^ r)) :=
        mul_le_mul_of_nonneg_left h1 hK.le
      _ = K' * (g y + ‖z‖ ^ r) := by dsimp [K']; ring
  let N := PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg K' hG
  let hfluxMem := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d grad
  let flux := hfluxMem.toLp
    (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (grad y))
  have hfluxAE : (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (grad y) :=
    hfluxMem.coeFn_toLp
  have hfluxN : flux = N grad := by
    apply Lp.ext
    filter_upwards [hfluxAE,
      PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg K' hG grad] with y h1 h2
    exact h1.trans h2.symm
  have hNbound := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.vectorNemytskii_norm_bound p G hm hc g hg K' hG grad
  have hgradBound : ‖grad‖ ^ r ≤ M ^ r :=
    Real.rpow_le_rpow (norm_nonneg grad) hgradNorm hr.le
  let C : ℝ := |K'| * (‖hg.toLp g‖ + M ^ r)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (abs_nonneg K')
      (add_nonneg (norm_nonneg (hg.toLp g)) (Real.rpow_nonneg hM r))
  have hnorm : ‖flux‖ ≤ C := by
    rw [hfluxN]
    dsimp [N]
    calc
      _ ≤ |K'| * (‖hg.toLp g‖ + ‖grad‖ ^ r) := hNbound
      _ ≤ C := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg K')
        linarith
  let C : ℝ := |K'| * (‖hg.toLp g‖ + M ^ r)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (abs_nonneg K')
      (add_nonneg (norm_nonneg (hg.toLp g)) (Real.rpow_nonneg hM r))
  have hnorm : ‖flux‖ ≤ C := by
    rw [hfluxN]
    dsimp [N]
    calc
      _ ≤ |K'| * (‖hg.toLp g‖ + ‖grad‖ ^ r) := hNbound
      _ ≤ C := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg K')
        linarith
  exact ⟨C, hC, flux, hfluxAE, hnorm⟩

private theorem cDataTimeFlux_uniform_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (M : ℝ) (hM : 0 ≤ M)
    (hu : ‖u‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        ((flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
          fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y)) ∧
        ‖flux‖ ≤ C := by
  have hgradNorm : ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u‖ ≤ M :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct_spec d u).2.trans hu
  exact cDataTimeFlux_bound_of_gradient d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u)
    M hM hgradNorm


end Wiener.Resolutivity.Obstacle
end
