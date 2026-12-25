/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.PenaltyParent
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.Equation.Operator.FluxLpContinuity
public import PParabolic.Analysis.Monotone.VectorSuperposition
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualMapSpecification
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualMapPairing
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PParabolic.Equation.Operator.MintyIdentification
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! The fixed-operator flux and capped penalty for abstract evolution data. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.instContinuousENorm_wiener {E : Type*} [SeminormedAddGroup E] : ContinuousENorm E := by
  refine ⟨?_⟩
  convert ENNReal.continuous_ofReal.comp continuous_norm using 1
  ext x
  simp [enorm]

local instance _root_.PParabolic.Existence.Internal.instEulerOperatorac29a2e4 {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Existence.Internal.instEulerOperatore0291cd8 {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Existence.Internal.instEulerOperator041ee7df (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm

/-- The nonnegative coefficient used by the abstract capped penalty. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCoefficient {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) := d.coefficient

/-- The scalar capped penalty density associated with `d.coefficient`. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBeta {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) (epsilon : ℝ) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient

/-- The spatial gradient projection from the source graph space. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.gradientMap {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    d.V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let toSob : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ] PParabolic.Sobolev p hD :=
    (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap
  let grad : PParabolic.Sobolev p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    (WithLp.sndL p.q ℝ (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
      (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D))).comp
      (PParabolic.Sobolev p hD).subtypeL
  let first : d.V →L[ℝ] PParabolic.FunctionSpaces.ZeroTraceClass p hD :=
    (WithLp.fstL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) (PParabolic.FunctionSpaces.ValueLp d.D)).comp d.V.subtypeL
  exact grad.comp (toSob.comp first)

/-- The graph gradient projection is the source weak-gradient class. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.gradientMap_apply {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (v : d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v = v.val.fst.val.snd := by
  rfl

section SpatialFluxMap
variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.graphNormedAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.graphNormedSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.dualNormedAdd : NormedAddCommGroup
    (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.dualNormedSpace : NormedSpace ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionEulerCLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMapCore
    (G : PParabolic.MixedGraph p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      StrongDual ℝ (PParabolic.MixedGraph p hD) := by
  let pre : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) →L[ℝ]
      StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    (ContinuousLinearMap.compL ℝ (PParabolic.MixedGraph p hD)
      (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) ℝ).flip G
  exact pre.comp (PParabolic.Analysis.Internal.fluxLpPairing p)
end SpatialFluxMap

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMap {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :=
  PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMapCore (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMap_apply {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) (w : d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMap d F w = PParabolic.Analysis.Internal.fluxLpPairing p F (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w) := by
  change PParabolic.Analysis.Internal.fluxLpPairing p F (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w) = _
  rfl

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.evolution_rpow_sum_estimate (r a b : ℝ) (hr : 0 < r)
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

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.fullF_aestronglyMeasurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (z : PParabolic.HilbertVec n) :
    AEStronglyMeasurable (fun y => PParabolic.RotheData.fullF d y z) (PParabolic.Existence.Rothe.productMeasure d) := by
  let hQ : IsOpen d.Q := PParabolic.Existence.Internal.Existence.Rothe.cylinder_open d
  let e : MeasurableEmbedding (Subtype.val : d.Q → PParabolic.Space n × ℝ) :=
    MeasurableEmbedding.subtype_coe hQ.measurableSet
  let μQ : Measure d.Q := volume.comap (Subtype.val : d.Q → PParabolic.Space n × ℝ)
  have hmap : Measure.map (Subtype.val : d.Q → PParabolic.Space n × ℝ) μQ = PParabolic.Existence.Rothe.productMeasure d := by
    calc
      _ = volume.restrict d.Q := map_comap_subtype_coe hQ.measurableSet volume
      _ = PParabolic.Existence.Rothe.productMeasure d := PParabolic.Existence.Rothe.cylinder_measure_eq d
  have hsub : AEStronglyMeasurable
      (fun y : d.Q => PParabolic.RotheData.fullF d y.val z) μQ := by
    have heq : (fun y : d.Q => PParabolic.RotheData.fullF d y.val z) =
        fun y => d.F y z := by
      funext y
      rw [PParabolic.RotheData.fullF, dif_pos y.property]
      congr 1
    rw [heq]
    exact d.F_measurable z
  rw [← hmap]
  exact e.aestronglyMeasurable_map_iff.mpr hsub

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.fullF_continuous_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, Continuous (PParabolic.RotheData.fullF d y) := by
  let hQ : IsOpen d.Q := PParabolic.Existence.Internal.Existence.Rothe.cylinder_open d
  let e : MeasurableEmbedding (Subtype.val : d.Q → PParabolic.Space n × ℝ) :=
    MeasurableEmbedding.subtype_coe hQ.measurableSet
  let μQ : Measure d.Q := volume.comap (Subtype.val : d.Q → PParabolic.Space n × ℝ)
  have hmap : Measure.map (Subtype.val : d.Q → PParabolic.Space n × ℝ) μQ = PParabolic.Existence.Rothe.productMeasure d := by
    calc
      _ = volume.restrict d.Q := map_comap_subtype_coe hQ.measurableSet volume
      _ = PParabolic.Existence.Rothe.productMeasure d := PParabolic.Existence.Rothe.cylinder_measure_eq d
  have hsub : ∀ᵐ y : d.Q ∂μQ, Continuous (PParabolic.RotheData.fullF d y.val) := by
    filter_upwards [d.F_continuous] with y hy
    have heq : PParabolic.RotheData.fullF d y.val = d.F y := by
      funext z
      rw [PParabolic.RotheData.fullF, dif_pos y.property]
      congr 1
    rw [heq]
    exact hy
  rw [← hmap]
  exact e.ae_map_iff.mpr hsub

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.fullF_growth_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, ∀ z,
      ‖PParabolic.RotheData.fullF d y z‖ ≤ d.C * (d.G + ‖z‖) ^ (p.val - 1) := by
  let hQ : IsOpen d.Q := PParabolic.Existence.Internal.Existence.Rothe.cylinder_open d
  let e : MeasurableEmbedding (Subtype.val : d.Q → PParabolic.Space n × ℝ) :=
    MeasurableEmbedding.subtype_coe hQ.measurableSet
  let μQ : Measure d.Q := volume.comap (Subtype.val : d.Q → PParabolic.Space n × ℝ)
  have hmap : Measure.map (Subtype.val : d.Q → PParabolic.Space n × ℝ) μQ = PParabolic.Existence.Rothe.productMeasure d := by
    calc
      _ = volume.restrict d.Q := map_comap_subtype_coe hQ.measurableSet volume
      _ = PParabolic.Existence.Rothe.productMeasure d := PParabolic.Existence.Rothe.cylinder_measure_eq d
  have hsub : ∀ᵐ y : d.Q ∂μQ, ∀ z,
      ‖PParabolic.RotheData.fullF d y.val z‖ ≤ d.C * (d.G + ‖z‖) ^ (p.val - 1) := by
    filter_upwards [d.F_growth] with y hy
    intro z
    have heq : PParabolic.RotheData.fullF d y.val z = d.F y z := by
      rw [PParabolic.RotheData.fullF, dif_pos y.property]
      congr 1
    rw [heq]
    exact hy z
  rw [← hmap]
  exact e.ae_map_iff.mpr hsub

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.fullF_monotone_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, ∀ z w,
      0 ≤ inner ℝ (PParabolic.RotheData.fullF d y z - PParabolic.RotheData.fullF d y w) (z - w) := by
  let hQ : IsOpen d.Q := PParabolic.Existence.Internal.Existence.Rothe.cylinder_open d
  let e : MeasurableEmbedding (Subtype.val : d.Q → PParabolic.Space n × ℝ) :=
    MeasurableEmbedding.subtype_coe hQ.measurableSet
  let μQ : Measure d.Q := volume.comap (Subtype.val : d.Q → PParabolic.Space n × ℝ)
  have hmap : Measure.map (Subtype.val : d.Q → PParabolic.Space n × ℝ) μQ = PParabolic.Existence.Rothe.productMeasure d := by
    calc
      _ = volume.restrict d.Q := map_comap_subtype_coe hQ.measurableSet volume
      _ = PParabolic.Existence.Rothe.productMeasure d := PParabolic.Existence.Rothe.cylinder_measure_eq d
  have hsub : ∀ᵐ y : d.Q ∂μQ, ∀ z w,
      0 ≤ inner ℝ (PParabolic.RotheData.fullF d y.val z - PParabolic.RotheData.fullF d y.val w) (z - w) := by
    filter_upwards [d.F_monotone] with y hy
    intro z w
    have hz : PParabolic.RotheData.fullF d y.val z = d.F y z := by
      rw [PParabolic.RotheData.fullF, dif_pos y.property]
      congr 1
    have hw : PParabolic.RotheData.fullF d y.val w = d.F y w := by
      rw [PParabolic.RotheData.fullF, dif_pos y.property]
      congr 1
    rw [hz, hw]
    exact hy z w
  rw [← hmap]
  exact e.ae_map_iff.mpr hsub

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.fullF_coercive_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, ∀ z,
      d.c * ‖z‖ ^ p.val - d.C * d.B ≤
        inner ℝ (PParabolic.RotheData.fullF d y z) z := by
  let hQ : IsOpen d.Q := PParabolic.Existence.Internal.Existence.Rothe.cylinder_open d
  let e : MeasurableEmbedding (Subtype.val : d.Q → PParabolic.Space n × ℝ) :=
    MeasurableEmbedding.subtype_coe hQ.measurableSet
  let μQ : Measure d.Q := volume.comap (Subtype.val : d.Q → PParabolic.Space n × ℝ)
  have hmap : Measure.map (Subtype.val : d.Q → PParabolic.Space n × ℝ) μQ = PParabolic.Existence.Rothe.productMeasure d := by
    calc
      _ = volume.restrict d.Q := map_comap_subtype_coe hQ.measurableSet volume
      _ = PParabolic.Existence.Rothe.productMeasure d := PParabolic.Existence.Rothe.cylinder_measure_eq d
  have hsub : ∀ᵐ y : d.Q ∂μQ, ∀ z,
      d.c * ‖z‖ ^ p.val - d.C * d.B ≤
        inner ℝ (PParabolic.RotheData.fullF d y.val z) z := by
    filter_upwards [d.F_coercive] with y hy
    intro z
    have heq : PParabolic.RotheData.fullF d y.val z = d.F y z := by
      rw [PParabolic.RotheData.fullF, dif_pos y.property]
      congr 1
    rw [heq]
    exact hy z
  rw [← hmap]
  exact e.ae_map_iff.mpr hsub

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.fullF_growth_standard {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, ∀ z,
      ‖PParabolic.RotheData.fullF d y z‖ ≤ (d.C * (2 : ℝ) ^ (p.val - 1)) *
        (d.G ^ (p.val - 1) + ‖z‖ ^ (p.val - 1)) := by
  let r : ℝ := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.fullF_growth_ae d] with y hy
  intro z
  have hsum := PParabolic.Existence.Internal.Existence.Rothe.evolution_rpow_sum_estimate r d.G ‖z‖ hr d.G_nonneg (norm_nonneg z)
  calc
    ‖PParabolic.RotheData.fullF d y z‖ ≤ d.C * (d.G + ‖z‖) ^ r := by
      simpa only [r] using hy z
    _ ≤ d.C * ((2 : ℝ) ^ r * (d.G ^ r + ‖z‖ ^ r)) :=
      mul_le_mul_of_nonneg_left hsum d.C_pos.le
    _ = (d.C * (2 : ℝ) ^ r) * (d.G ^ r + ‖z‖ ^ r) := by ring

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.gradientProduct {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d) := by
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmem : MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v y.1) p.q
      (PParabolic.Existence.Rothe.productMeasure d) := by
    change MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v y.1) p.q
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    exact (Lp.memLp (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v)).comp_fst (PParabolic.FunctionSpaces.timeMeasure d.T)
  exact hmem.toLp (fun y : PParabolic.Space n × ℝ => PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v y.1)

/-- The abstract flux Nemytskii operator on a fixed source graph gradient. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.fluxProduct {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (v : d.V) : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) := by
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  letI : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Existence.Rothe.cylinder_finite d
  let r : ℝ := p.val - 1
  let g : PParabolic.Space n × ℝ → ℝ := fun _ => d.G ^ r
  let C' : ℝ := d.C * (2 : ℝ) ^ r
  have hg : MemLp g p.dual.q (PParabolic.Existence.Rothe.productMeasure d) := memLp_const _
  exact PParabolic.Analysis.Internal.vectorNemytskii p (PParabolic.RotheData.fullF d)
    (PParabolic.Existence.Internal.Existence.Rothe.fullF_aestronglyMeasurable d) (PParabolic.Existence.Internal.Existence.Rothe.fullF_continuous_ae d)
    g hg C' (by simpa only [g, C', r] using PParabolic.Existence.Internal.Existence.Rothe.fullF_growth_standard d)
    (PParabolic.Existence.Internal.Existence.Rothe.gradientProduct d v)

/-- The abstract flux has its literal full-field representative. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.fluxProduct_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (v : d.V) :
    (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d v : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      fun y => PParabolic.RotheData.fullF d y (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v y.1) := by
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  letI : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Existence.Rothe.cylinder_finite d
  let r : ℝ := p.val - 1
  let g : PParabolic.Space n × ℝ → ℝ := fun _ => d.G ^ r
  let C' : ℝ := d.C * (2 : ℝ) ^ r
  have hg : MemLp g p.dual.q (PParabolic.Existence.Rothe.productMeasure d) := memLp_const _
  change (PParabolic.Analysis.Internal.vectorNemytskii p (PParabolic.RotheData.fullF d)
    (PParabolic.Existence.Internal.Existence.Rothe.fullF_aestronglyMeasurable d) (PParabolic.Existence.Internal.Existence.Rothe.fullF_continuous_ae d)
    g hg C' (by simpa only [g, C', r] using PParabolic.Existence.Internal.Existence.Rothe.fullF_growth_standard d)
    (PParabolic.Existence.Internal.Existence.Rothe.gradientProduct d v) : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d] _
  have hN := PParabolic.Analysis.Internal.coeFn_vectorNemytskii p (PParabolic.RotheData.fullF d)
    (PParabolic.Existence.Internal.Existence.Rothe.fullF_aestronglyMeasurable d) (PParabolic.Existence.Internal.Existence.Rothe.fullF_continuous_ae d)
    g hg C' (by simpa only [g, C', r] using PParabolic.Existence.Internal.Existence.Rothe.fullF_growth_standard d)
    (PParabolic.Existence.Internal.Existence.Rothe.gradientProduct d v)
  have hgrad : (PParabolic.Existence.Internal.Existence.Rothe.gradientProduct d v : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      fun y => PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v y.1 := by
    unfold PParabolic.Existence.Internal.Existence.Rothe.gradientProduct
    exact MemLp.coeFn_toLp _
  filter_upwards [hN, hgrad] with y hN hy
  rw [hN, hy]

/-- The abstract Euler flux belongs to the product-space dual exponent. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerFluxProduct_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    MemLp (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d v) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) :=
  Lp.memLp _

/-- The bounded penalty coefficient on the product-measure cylinder. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : MemLp d.coefficient ∞ (PParabolic.Existence.Rothe.productMeasure d) := by
  rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
  exact d.coefficient_memLp

/-- The abstract Euler coefficient is essentially bounded on the cylinder. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCoefficient_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerCoefficient d) ∞ (PParabolic.Existence.Rothe.productMeasure d) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d

/-- The obstacle representative is strongly measurable for product measure. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.psi_aestronglyMeasurable_product {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    AEStronglyMeasurable d.psiExtension (PParabolic.Existence.Rothe.productMeasure d) := by
  rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
  exact d.psi_measurable

/-- The fixed spatial graph value repeated over the source time interval. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.staticValueProduct {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) : Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d) := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let f := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v
  have hf : MemLp (fun y : PParabolic.Space n × ℝ => f y.1) p.q (PParabolic.Existence.Rothe.productMeasure d) := by
    change MemLp (fun y : PParabolic.Space n × ℝ => f y.1) p.q
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    exact (Lp.memLp f).comp_fst (PParabolic.FunctionSpaces.timeMeasure d.T)
  exact hf.toLp (fun y : PParabolic.Space n × ℝ => f y.1)

/-- The static product-value representative is the graph value. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.staticValueProduct_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    (PParabolic.Existence.Internal.Existence.Rothe.staticValueProduct d v : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1 := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let f := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v
  have hf : MemLp (fun y : PParabolic.Space n × ℝ => f y.1) p.q (PParabolic.Existence.Rothe.productMeasure d) := by
    change MemLp (fun y : PParabolic.Space n × ℝ => f y.1) p.q
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    exact (Lp.memLp f).comp_fst (PParabolic.FunctionSpaces.timeMeasure d.T)
  change (hf.toLp (fun y : PParabolic.Space n × ℝ => f y.1) : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Rothe.productMeasure d] _
  exact hf.coeFn_toLp

/-- The bounded capped output for the abstract penalty coefficient and obstacle. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.penaltyOutputTop {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    Lp ℝ ∞ (PParabolic.Existence.Rothe.productMeasure d) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he d.coefficient d.psiExtension
    (PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d) (PParabolic.Existence.Internal.Existence.Rothe.psi_aestronglyMeasurable_product d)
    (PParabolic.Existence.Internal.Existence.Rothe.staticValueProduct d v)

/-- The penalty output has the literal capped source representative. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.penaltyOutputTop_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    (PParabolic.Existence.Internal.Existence.Rothe.penaltyOutputTop d epsilon he v : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient y
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1 -
          d.psiExtension y) := by
  filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop_ae p epsilon he d.coefficient d.psiExtension
      (PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d) (PParabolic.Existence.Internal.Existence.Rothe.psi_aestronglyMeasurable_product d)
      (PParabolic.Existence.Internal.Existence.Rothe.staticValueProduct d v), PParabolic.Existence.Internal.Existence.Rothe.staticValueProduct_ae d v] with y hy hv
  rw [PParabolic.Existence.Internal.Existence.Rothe.penaltyOutputTop, hy]
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source]
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source]
  change -(d.coefficient y) *
      min (max (-(PParabolic.Existence.Internal.Existence.Rothe.staticValueProduct d v y - d.psiExtension y)) 0 / epsilon) 1 =
    -(d.coefficient y) *
      min (max (-(PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1 - d.psiExtension y)) 0 / epsilon) 1
  simp only [hv]

/-- The selected bounded penalty output for a fixed graph value. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyOutput {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    Lp ℝ ∞ (PParabolic.Existence.Rothe.productMeasure d) :=
  PParabolic.Existence.Internal.Existence.Rothe.penaltyOutputTop d epsilon he v

/-- The bounded penalty output has the literal capped source representative. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyOutput_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    (PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyOutput d epsilon he v : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      fun y => PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1 -
          d.psiExtension y) := by
  simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyOutput, PParabolic.Existence.Internal.Existence.Rothe.eulerBeta] using PParabolic.Existence.Internal.Existence.Rothe.penaltyOutputTop_ae d epsilon he v

/-- The time-dual representative of the abstract capped penalty. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.penaltyTimeDual {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map d.dimension_pos p hD (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d)
    (PParabolic.Existence.Internal.Existence.Rothe.domain_measure_pos d) d.T d.T_pos epsilon he d.coefficient d.psiExtension
    (PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d) (PParabolic.Existence.Internal.Existence.Rothe.psi_aestronglyMeasurable_product d)
    (PParabolic.Existence.Internal.Existence.Rothe.staticValueProduct d v)

/-- The abstract capped penalty time-dual map satisfies its output pairing. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.penaltyTimeDual_source {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he d.coefficient d.psiExtension
        (PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d) (PParabolic.Existence.Internal.Existence.Rothe.psi_aestronglyMeasurable_product d)
        (PParabolic.Existence.Internal.Existence.Rothe.staticValueProduct d v))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Existence.Rothe.penaltyTimeDual d epsilon he v)) := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let hDb := PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d
  let hDpos := PParabolic.Existence.Internal.Existence.Rothe.domain_measure_pos d
  exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_spec d.dimension_pos p hD hDb hDpos d.T d.T_pos
    epsilon he d.coefficient d.psiExtension (PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d)
    (PParabolic.Existence.Internal.Existence.Rothe.psi_aestronglyMeasurable_product d) (PParabolic.Existence.Internal.Existence.Rothe.staticValueProduct d v)).1

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionOperatorDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD))
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ
    (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup (p := p) (D := d.D) hD)
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace (p := p) (D := d.D) hD)
    inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionOperatorDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD))
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ
    (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace (p := p) (D := d.D) hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.evolutionOperatorDualContinuousENorm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : ContinuousENorm (StrongDual ℝ d.V) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

/-- The time-dual representative of the abstract capped penalty. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) : d.XStar :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
    (PParabolic.Existence.Internal.Existence.Rothe.penaltyTimeDual d epsilon he v)

/-- The capped-penalty construction supplies the exact bounded output. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual_source {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he d.coefficient d.psiExtension
        (PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d) (PParabolic.Existence.Internal.Existence.Rothe.psi_aestronglyMeasurable_product d)
        (PParabolic.Existence.Internal.Existence.Rothe.staticValueProduct d v))
      (PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual d epsilon he v) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.penaltyTimeDual_source d epsilon he v

private theorem eulerOperator_ae_product_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) {P : PParabolic.Space n × ℝ → Prop}
    (hP : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, P y) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, P (x,t) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := inferInstance
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.timeMeasure d.T)
      (ν := PParabolic.FunctionSpaces.spatialMeasure d.D)).quasiMeasurePreserving.ae hP)

/-- Almost every spatial section of the penalty density is integrable and its
section pairing is the value of the penalty time-dual representative. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual_aePairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v w : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      Integrable
        (fun x : PParabolic.Space n =>
          PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
              d.psiExtension (x,t)) *
              PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x)
        (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
      (PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual d epsilon he v : ℝ → StrongDual ℝ d.V) t w =
        ∫ x,
          PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
              d.psiExtension (x,t)) *
              PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let μν := PParabolic.Existence.Rothe.productMeasure d
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μν := inferInstance
  let g : Lp ℝ ∞ μν := PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyOutput d epsilon he v
  let pincl : PParabolic.Space n → ℝ := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w
  let pvw : PParabolic.Space n → ℝ := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD w
  let betaValue : PParabolic.Space n × ℝ → ℝ := fun y =>
    PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v y.1 - d.psiExtension y)
  let pen : PParabolic.Space n × ℝ → ℝ := fun y => betaValue y * pvw y.1
  have hgprod : MemLp (g : PParabolic.Space n × ℝ → ℝ) p.dual.q μν :=
    (Lp.memLp g).mono_exponent le_top
  have hgsections := PParabolic.Analysis.Internal.ae_memLp_sections p.dual hgprod
  have hincl : MemLp pincl p.q μ :=
    (memLp_congr_ae (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD w)).mpr
      (Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD w))
  have hrawSections := Wiener.Existence.Rothe.eulerOperator_ae_product_sections d
    (PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyOutput_ae d epsilon he v)
  have hpoint : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, g (x,t) * pincl x = pen (x,t) := by
    filter_upwards [hrawSections] with t ht
    filter_upwards [ht, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD w] with x hg hv
    change g (x,t) = betaValue (x,t) at hg
    change pincl x = pvw x at hv
    simp [pen, hg, hv]
  have hrawInt : ∀ᵐ t ∂ν, Integrable (fun x => g (x,t) * pincl x) μ := by
    filter_upwards [hgsections] with t ht
    exact ht.integrable_mul hincl
  have hpenInt : ∀ᵐ t ∂ν, Integrable (fun x => pen (x,t)) μ := by
    filter_upwards [hrawInt, hpoint] with t hI hp
    exact hI.congr hp
  have hpair := PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual_source d epsilon he v
  filter_upwards [hpenInt, hpair, hpoint] with t hI hp hpoint_t
  refine ⟨hI, ?_⟩
  calc
    (PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual d epsilon he v : ℝ → StrongDual ℝ d.V) t w =
        ∫ x, g (x,t) * pincl x ∂μ := hp w
    _ = ∫ x, pen (x,t) ∂μ := integral_congr_ae hpoint_t

/-- On one common full-measure set of times, every spatial penalty pairing is
integrable and is represented by the penalty time-dual. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual_aePairing_all {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ w : d.V,
      Integrable
        (fun x : PParabolic.Space n =>
          PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
              d.psiExtension (x,t)) *
              PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x)
        (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
      (PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual d epsilon he v : ℝ → StrongDual ℝ d.V) t w =
        ∫ x,
          PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
              d.psiExtension (x,t)) *
              PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let μν := PParabolic.Existence.Rothe.productMeasure d
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μν := inferInstance
  let g : Lp ℝ ∞ μν := PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyOutput d epsilon he v
  let betaValue : PParabolic.Space n × ℝ → ℝ := fun y =>
    PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v y.1 - d.psiExtension y)
  have hgprod : MemLp (g : PParabolic.Space n × ℝ → ℝ) p.dual.q μν :=
    (Lp.memLp g).mono_exponent le_top
  have hgsections := PParabolic.Analysis.Internal.ae_memLp_sections p.dual hgprod
  have hrawSections := Wiener.Existence.Rothe.eulerOperator_ae_product_sections d
    (PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyOutput_ae d epsilon he v)
  have hpoint : ∀ᵐ t ∂ν, ∀ w : d.V,
      (fun x => g (x,t) * PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w x) =ᵐ[μ]
        fun x => betaValue (x,t) * PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD w x := by
    filter_upwards [hrawSections] with t ht
    intro w
    filter_upwards [ht, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD w] with x hg hv
    change g (x,t) = betaValue (x,t) at hg
    change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w x = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD w x at hv
    rw [hg, hv]
  have hrawInt : ∀ᵐ t ∂ν, ∀ w : d.V,
      Integrable (fun x => g (x,t) * PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w x) μ := by
    filter_upwards [hgsections] with t ht
    intro w
    have hincl : MemLp (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w) p.q μ :=
      (memLp_congr_ae (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD w)).mpr
        (Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD w))
    exact ht.integrable_mul hincl
  have hpenInt : ∀ᵐ t ∂ν, ∀ w : d.V,
      Integrable
        (fun x => betaValue (x,t) * PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD w x) μ := by
    filter_upwards [hrawInt, hpoint] with t hI hp
    intro w
    exact (hI w).congr (hp w)
  have hpair := PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual_source d epsilon he v
  filter_upwards [hpenInt, hpair, hpoint] with t hI hp hpnt
  intro w
  refine ⟨?_, ?_⟩
  · simpa [betaValue] using hI w
  · calc
      (PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual d epsilon he v : ℝ → StrongDual ℝ d.V) t w =
          ∫ x, g (x,t) * PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w x ∂μ := hp w
      _ = ∫ x, betaValue (x,t) * PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD w x ∂μ :=
        integral_congr_ae (hpnt w)
      _ = ∫ x,
          PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v x - d.psiExtension (x,t)) *
              PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD w x ∂μ := by
        rfl

/-- The Gelfand-triple pivot embedding for the abstract data. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPivot {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    d.H →L[ℝ] StrongDual ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

/-- The pivot pairing is the Hilbert pairing with the source inclusion. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPivot_pairing {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (z : d.H) (v : d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d z v = inner ℝ z
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) := by
  exact (PParabolic.FunctionSpaces.Internal.source_function_space_A2 p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d)).2.2.2.2 z v

/-- The source initial Euler value. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerU0 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) : d.V := 0

section SpatialFluxTimeDual
variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D)

local instance _root_.PParabolic.Existence.Internal.instEulerOperator4550ca5c : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.instEulerOperator7a77976a : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.instEulerOperator3943cbf8 : NormedAddCommGroup
    (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ
    (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Existence.Internal.instEulerOperatordfc65e79 : NormedSpace ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ
    (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.instNormedSpaceRealContinuousLinearMapId_wiener (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

/-- The spatial flux action, evaluated by the dual `Lp` pairing. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerFluxMapCore_apply
    (G : PParabolic.MixedGraph p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (w : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMapCore hD G F w =
      ∫ x, inner ℝ (F x) (G w x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  change PParabolic.Analysis.Internal.fluxLpPairing p F (G w) = _
  exact PParabolic.Analysis.Internal.fluxLpPairing_apply p F (G w)

/-- Extend the spatial flux action to a time `Lp` section. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDualCore
    (G : PParabolic.MixedGraph p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (T : ℝ)
    (f : Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.dual.q
      (PParabolic.FunctionSpaces.timeMeasure T)) : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T :=
  (PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMapCore hD G).compLpL p.dual.q (PParabolic.FunctionSpaces.timeMeasure T) f

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDualCore_ae
    (G : PParabolic.MixedGraph p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (T : ℝ)
    (f : Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.dual.q
      (PParabolic.FunctionSpaces.timeMeasure T)) :
    (PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDualCore hD G T f : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure T] fun t => PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMapCore hD G (f t) := by
  exact (PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMapCore hD G).coeFn_compLpL f
end SpatialFluxTimeDual

/-- A product `Lp` field has a unique iterated time-section representative. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorProductSectionEquiv_existsUnique {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃! e : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) ≃ₗᵢ[ℝ]
        Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.dual.q
          (PParabolic.FunctionSpaces.timeMeasure d.T),
      ∀ f, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        (e f t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
          fun x => f (x,t) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := inferInstance
  let _ : IsSeparable μ := inferInstance
  obtain ⟨e, he, _⟩ := PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
    (α := PParabolic.Space n) (β := ℝ) (E := PParabolic.HilbertVec n) (μ := μ) (ν := ν) p.dual
  refine ⟨e, he, ?_⟩
  intro e' he'
  apply LinearIsometryEquiv.ext
  intro f
  apply Lp.ext
  filter_upwards [he f, he' f] with t h₁ h₂
  exact Lp.ext (h₂.trans h₁.symm)

/-- The product-to-time equivalence used by this Euler flux action. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSectionEquiv {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d) ≃ₗᵢ[ℝ]
      Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  Classical.choose (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorProductSectionEquiv_existsUnique d).exists

/-- The time sections selected for the abstract product flux. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.dual.q
      (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSectionEquiv d (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d v)

/-- The selected flux sections agree almost everywhere with the Carathéodory field. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections d v t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure d.D] fun x =>
          PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := inferInstance
  have heq := Classical.choose_spec
    (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorProductSectionEquiv_existsUnique d).exists
  have hsection : ∀ᵐ t ∂ν,
      (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSectionEquiv d (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d v) t :
        PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ] fun x => PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d v (x,t) :=
    heq (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d v)
  have hprodSection : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d v (x,t) =
        PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x) :=
    Wiener.Existence.Rothe.eulerOperator_ae_product_sections d (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct_ae d v)
  filter_upwards [hsection, hprodSection] with t hs hp
  filter_upwards [hs, hp] with x hs hp
  exact hs.trans hp

/-- Pairing a flux section with a graph gradient preserves its a.e. formula. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections_pairing_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v w : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (fun x : PParabolic.Space n =>
        inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections d v t x) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure d.D] fun x =>
            inner ℝ (PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x))
              (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x) := by
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections_ae d v] with t ht
  filter_upwards [ht] with x hx
  exact congrArg (fun z : PParabolic.HilbertVec n => inner ℝ z (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x)) hx

/-- The abstract flux time-dual action on the source graph space. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDual {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) : d.XStar :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDualCore (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections d v)

/-- Almost every flux section is integrable and represents the flux action. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDual_aePairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v w : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      Integrable
        (fun x : PParabolic.Space n =>
          inner ℝ (PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x))
            (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x))
        (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
      (PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDual d v : ℝ → StrongDual ℝ d.V) t w =
        ∫ x,
          inner ℝ (PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x))
            (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x) ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  have hpair := PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections_pairing_ae d v w
  have hsection := PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections_ae d v
  have hrawInt : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      Integrable
        (fun x : PParabolic.Space n =>
          inner ℝ (PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x))
            (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x))
        (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    filter_upwards [hsection] with t ht
    have hInt := PParabolic.Analysis.Internal.integrable_dual_inner p
      (Lp.memLp (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections d v t))
      (Lp.memLp (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w))
    have hpoint : (fun x : PParabolic.Space n =>
        inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections d v t x) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure d.D] fun x =>
            inner ℝ (PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x))
              (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x) := by
      filter_upwards [ht] with x hx
      rw [hx]
    exact hInt.congr hpoint
  have hmap := PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDualCore_ae
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d) d.T
    (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections d v)
  filter_upwards [hrawInt, hpair, hmap] with t hInt hpoint hmap_t
  refine ⟨hInt, ?_⟩
  calc
    (PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDual d v : ℝ → StrongDual ℝ d.V) t w =
        PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMapCore (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d) (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections d v t) w := by
      exact congrArg (fun F : StrongDual ℝ d.V => F w) hmap_t
    _ = ∫ x,
        inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections d v t x) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
      exact PParabolic.Existence.Internal.Existence.Rothe.eulerFluxMapCore_apply (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d) (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections d v t) w
    _ = ∫ x,
        inner ℝ (PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x))
          (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x) ∂PParabolic.FunctionSpaces.spatialMeasure d.D := integral_congr_ae hpoint

/-- On one common full-measure set of times, every spatial flux pairing is
integrable and is represented by the flux time-dual. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDual_aePairing_all {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ w : d.V,
      Integrable
        (fun x : PParabolic.Space n =>
          inner ℝ (PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x))
            (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x))
        (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
      (PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDual d v : ℝ → StrongDual ℝ d.V) t w =
        ∫ x,
          inner ℝ (PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x))
            (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x) ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  have hsection := PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections_ae d v
  have hmap := PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDualCore_ae
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d) d.T
    (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections d v)
  filter_upwards [hsection, hmap] with t hsection_t hmap_t
  intro w
  let f : PParabolic.Space n → ℝ := fun x =>
    inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections d v t x) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x)
  let g : PParabolic.Space n → ℝ := fun x =>
    inner ℝ (PParabolic.RotheData.fullF d (x,t) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v x))
      (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x)
  have hInt : Integrable f (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p
      (Lp.memLp (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections d v t))
      (Lp.memLp (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w))
  have hpoint : f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D] g := by
    filter_upwards [hsection_t] with x hx
    exact congrArg (fun z : PParabolic.HilbertVec n => inner ℝ z (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d w x)) hx
  refine ⟨hInt.congr hpoint, ?_⟩
  calc
    (PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDual d v : ℝ → StrongDual ℝ d.V) t w =
        PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMapCore (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d) (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections d v t) w := by
      exact congrArg (fun F : StrongDual ℝ d.V => F w) hmap_t
    _ = ∫ x, f x ∂PParabolic.FunctionSpaces.spatialMeasure d.D :=
      PParabolic.Existence.Internal.Existence.Rothe.eulerFluxMapCore_apply (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d) (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections d v t) w
    _ = ∫ x, g x ∂PParabolic.FunctionSpaces.spatialMeasure d.D := integral_congr_ae hpoint

/-- The source Euler operator represented by its penalty and flux actions. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBClass {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) : d.XStar :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual d epsilon he v + PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDual d v

/-- The source Euler operator as an almost-everywhere time section. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerB {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    ℝ → StrongDual ℝ d.V :=
  (PParabolic.Existence.Internal.Existence.Rothe.eulerBClass d epsilon he v : ℝ → StrongDual ℝ d.V)

/-- The constructed Euler operator is an `Lᵖ′` time section. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerB_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  change MemLp
    (PParabolic.Existence.Internal.Existence.Rothe.eulerBClass d epsilon he v : ℝ → StrongDual ℝ d.V)
    p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
  exact Lp.memLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBClass d epsilon he v)

/-- The constructed Euler operator is strongly measurable in time. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerB_aestronglyMeasurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    AEStronglyMeasurable (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  exact (PParabolic.Existence.Internal.Existence.Rothe.eulerB_memLp d epsilon he v).aestronglyMeasurable

private theorem eulerB_integrable_aux {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V)
    [IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T)] :
    Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  have hmem : MemLp
      (PParabolic.Existence.Internal.Existence.Rothe.eulerBClass d epsilon he v : ℝ → StrongDual ℝ d.V)
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := Lp.memLp _
  change Integrable
    (PParabolic.Existence.Internal.Existence.Rothe.eulerBClass d epsilon he v : ℝ → StrongDual ℝ d.V)
    (PParabolic.FunctionSpaces.timeMeasure d.T)
  exact hmem.integrable p.dual.q_one_lt.le

/-- The constructed Euler operator is Bochner integrable on the source interval. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerB_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact @Wiener.Existence.Rothe.eulerB_integrable_aux n p d epsilon he v hfinite

end Wiener.Existence.Rothe
end
