/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.Topology.UniformSpace.Dini
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Geometry
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.CanonicalDual

import all PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Geometry
import all PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Affine
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

public import PParabolic.Equation.Coefficient.Weak
public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.Capacity.Coefficient.Reference
import all PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import all PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Equation.Weak.AveragedResidual.ForwardResidual
import PParabolic.Equation.Weak.OpenDomain.Locality

import all PParabolic.Equation.Weak.Trace.LocalPath
import all PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import all PParabolic.Capacity.Coefficient.Reference
import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
import all PParabolic.Equation.Replacement.Order.BoundaryNorm

import PParabolic.Equation.Weak.AveragedResidual.FluxLimit

import PParabolic.Equation.Operator.VectorMinty
import PParabolic.Analysis.Monotone.Surjectivity
import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.EnergyPath
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.StrongApproximation
import all PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingLimits
import all PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle

import PParabolic.Coefficient.Regularity.Lateral

import PParabolic.Coefficient.Regularity.FamilyModulus
import PParabolic.Regularity.Coefficient.Propagation.FinitePropagation
import PParabolic.Regularity.Continuity.ParabolicSobolevAllDimensions

import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionLipschitz
import PParabolic.Equation.Weak.Testing.TestDerivatives
public import PParabolic.Perron.Coefficient.Vocabulary
import PParabolic.Coefficient.Foundations.Representatives
import PParabolic.Coefficient.Comparison.StoppedSlab
import Mathlib.Topology.TietzeExtension
import PParabolic.Coefficient.Resolutivity.Compactness
import PParabolic.Coefficient.Obstacle.BoundedLimit
import all PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Regularity.Resolutivity.Argument.MollifierLimit
import PParabolic.Coefficient.Obstacle.FluxCompactness

/-!
Constructs continuous coefficient Dirichlet solutions on fitted stopped cylinders
using discrete compactness and boundary control. Poisson modifications on the
boxes yield a finite-union limit and component comparison.
-/

@[expose] public section

noncomputable section

open PParabolic Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction
open FunctionSpaces (ValueLp spatialMeasure)
open FunctionSpaces.Evolution
open FunctionSpaces.Internal.Evolution.AbstractEnergy (hToDual hToDual_injective)

namespace PParabolic.Coefficient.Internal

set_option linter.unusedVariables false in
/-- Monotone convergence on each compact shortened cylinder is uniform. -/
theorem _root_.PParabolic.Coefficient.Internal.finite_union_dini {n : ℕ}
    (D : Set (Space n)) (hD : IsCompact (closure D)) (a b : ℝ) (hab : a < b)
    (ρ : ℝ) (hρ : 0 < ρ) (hr : a < b - ρ)
    (v : ℕ → Space n × ℝ → ℝ) (w : Space n × ℝ → ℝ) :
    let C := closure D ×ˢ Icc a (b - ρ)
    (∀ k, ContinuousOn (v k) C) → ContinuousOn w C →
      (∀ z ∈ C, Monotone (fun k => v k z) ∧ Tendsto (fun k => v k z) atTop (𝓝 (w z))) →
      TendstoUniformlyOn v w atTop C := by
  intro C hv hw hlim
  exact Monotone.tendstoUniformlyOn_of_forall_tendsto
    (hD.prod isCompact_Icc) hv (fun z hz => (hlim z hz).1) hw (fun z hz => (hlim z hz).2)

/-- Project onto the span of a finite net of the embedded unit ball to approximate the dual inclusion. -/
private theorem isCompactOperator_h_to_dual
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : V →L[ℝ] H) (hι : IsCompactOperator ι) : IsCompactOperator (hToDual ι) := by
  have hc : IsClosed {f : H →L[ℝ] StrongDual ℝ V | IsCompactOperator f} :=
    isClosed_setOfPred_isCompactOperator
  let E : Set (H →L[ℝ] StrongDual ℝ V) := {f | IsCompactOperator f}
  have hclosed : closure E ⊆ E := closure_minimal Subset.rfl hc
  change hToDual ι ∈ E
  refine hclosed ((Metric.mem_closure_iff (s := E) (a := hToDual ι)).mpr ?_)
  intro ε hε
  obtain ⟨K, hK, hsub⟩ :=
    (show IsCompactOperator ι.toLinearMap from hι).image_closedBall_subset_compact 1
  obtain ⟨s, _, hs, hcover⟩ := hK.finite_cover_balls (half_pos hε)
  let W := Submodule.span ℝ s
  let : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ hs
  let P := W.starProjection
  let L := (hToDual ι).comp P
  have hL : IsCompactOperator L :=
    (isCompactOperator_of_locallyCompactSpace_dom W.orthogonalProjectionOnto).clm_comp
      ((hToDual ι).comp W.subtypeL)
  refine ⟨L, show L ∈ {f : H →L[ℝ] StrongDual ℝ V | IsCompactOperator f} from hL, ?_⟩
  have hproj (v : V) (hv : ‖v‖ = 1) : ‖ι v - P (ι v)‖ ≤ ε / 2 := by
    have hvK : ι v ∈ K := hsub ⟨v, by simp [Metric.mem_closedBall, hv], rfl⟩
    obtain ⟨y, hy, hvy⟩ := mem_iUnion₂.mp (hcover hvK)
    change ‖ι v - W.starProjection (ι v)‖ ≤ ε / 2
    rw [Submodule.starProjection_minimal]
    have hdist : ‖ι v - y‖ < ε / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hvy
    exact (ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
      (⟨y, Submodule.subset_span hy⟩ : W)).trans hdist.le
  rw [dist_eq_norm (hToDual ι) L]
  apply lt_of_le_of_lt ?_ (half_lt_self hε)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le
  intro x hx
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le
  intro v hv
  change ‖inner ℝ x (ι v) - inner ℝ (P x) (ι v)‖ ≤ ε / 2
  rw [show inner ℝ (P x) (ι v) = inner ℝ x (P (ι v)) from
    W.inner_starProjection_left_eq_right _ _, ← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (by simpa only [hx, one_mul] using hproj v hv)

private theorem integral_norm_le_lp_budget {T X : Type*} [MeasurableSpace T]
    [NormedAddCommGroup X] {μ : Measure T} [IsFiniteMeasure μ]
    (q : Exponent) {f : T → X} (hf : AEStronglyMeasurable f μ)
    {M : ℝ≥0∞} (hM : M < ∞) (hb : eLpNorm f q.q μ ≤ M) :
    (∫ t, ‖f t‖ ∂μ) ≤ M.toReal * (μ.real univ) ^ (1 - 1 / q.val) := by
  rw [integral_norm_eq_lintegral_enorm hf, ← eLpNorm_one_eq_lintegral_eNorm hf]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ q.q_one_lt.le hf
  have hexp : 0 ≤ 1 - 1 / q.val := by
    rw [sub_nonneg, div_le_iff₀ q.pos, one_mul]
    exact q.one_lt.le
  have hfin : M * μ univ ^ (1 - 1 / q.val) ≠ ∞ := by
    exact ENNReal.mul_ne_top hM.ne
      (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ _))
  simp only [ENNReal.toReal_one, div_one, Exponent.q_toReal] at h
  have hle : eLpNorm f 1 μ ≤ M * μ univ ^ (1 - 1 / q.val) := h.trans (by gcongr)
  have hh := ENNReal.toReal_mono hfin hle
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow, Measure.real] using hh

private theorem ae_eNorm_le_of_eLpNorm_top_bound {T X : Type*} [MeasurableSpace T]
    [NormedAddCommGroup X] {μ : Measure T} {f : T → X} {M : ℝ≥0∞}
    (hM : M < ∞) (hb : eLpNorm f ∞ μ ≤ M) :
    ∀ᵐ t ∂μ, ‖f t‖ₑ ≤ M := by
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top (hb.trans_lt hM).ne
  rw [eLpNorm_exponent_top hm] at hb
  exact ae_le_eLpNormEssSup.mono fun _ ht => ht.trans hb

open PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition

private theorem affine_dual_subseq
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (p : Exponent) (ι : V →L[ℝ] H) (hι : IsCompactOperator ι)
    {a b : ℝ} (hab : a < b) (τ : ℕ → Grid a b hab) (c : ∀ j, Fin ((τ j).intervals + 2) → V)
    {M : ℝ≥0∞} (hM : M < ∞)
    (hH : ∀ j, eLpNorm (fun t : Time a b => ι (affine (τ j) (c j) (Time.toClosed t)))
      ∞ (timeMeasure a b) ≤ M)
    (hder : ∀ j, eLpNorm (fun t => hToDual ι (ι (slope (τ j) (c j) t)))
      p.dual.q (timeMeasure a b) ≤ M) :
    ∃ (σ : ℕ → ℕ) (u : ClosedTime a b →ᵇ StrongDual ℝ V), StrictMono σ ∧
      ∃ (f : ℕ → ClosedTime a b →ᵇ StrongDual ℝ V),
        (∀ j t, f j t = hToDual ι (ι (affine (τ j) (c j) t))) ∧
        Tendsto (f ∘ σ) atTop (𝓝 u) := by
  let J := hToDual ι
  let L := J.comp ι
  let A (j : ℕ) : C(ClosedTime a b, H) :=
    ⟨fun t => ι (affine (τ j) (c j) t),
      ι.continuous.comp (Wiener.Evolution.IntervalPartition.affine_source_characterization
        (τ j) (c j)).1⟩
  let : CompactSpace (ClosedTime a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f (j : ℕ) : ClosedTime a b →ᵇ StrongDual ℝ V :=
    BoundedContinuousFunction.mkOfCompact (⟨J ∘ A j, J.continuous.comp (A j).continuous⟩)
  have hbound (j : ℕ) (t : ClosedTime a b) : ‖A j t‖ ≤ M.toReal :=
    Wiener.Evolution.IntervalPartition.closed_path_bound hab (A j) ENNReal.toReal_nonneg
      (by simpa only [A, ContinuousMap.coe_mk, ENNReal.ofReal_toReal hM.ne] using hH j) t
  obtain ⟨K, hK, hKsub⟩ := (show IsCompactOperator J.toLinearMap from
    isCompactOperator_h_to_dual ι hι).image_closedBall_subset_compact M.toReal
  have hmod (j : ℕ) (s t : ClosedTime a b) (hst : s.val ≤ t.val) :
      dist (f j t) (f j s) ≤ M.toReal * (t.val - s.val) ^ (1 - 1 / p.dual.val) := by
    let d := slope (τ j) (c j)
    let μ := timeSliceMeasure s t
    let : IsFiniteMeasure μ := isFiniteMeasure_of_le _ Measure.restrict_le_self
    have hdi : Integrable d μ :=
      (Wiener.Evolution.IntervalPartition.integrable_slope (τ j) (c j)).mono_measure
        Measure.restrict_le_self
    have hd := L.integrable_comp hdi
    rw [dist_eq_norm]
    change ‖L (affine (τ j) (c j) t) - L (affine (τ j) (c j) s)‖ ≤ _
    rw [← map_sub, (Wiener.Evolution.IntervalPartition.affine_source_characterization
      (τ j) (c j)).2.2.2.2 s t hst, ← L.integral_comp_comm hdi]
    have hb : eLpNorm (L ∘ d) p.dual.q μ ≤ M :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hder j)
    have hnorm := (norm_integral_le_integral_norm (f := L ∘ d) (μ := μ)).trans
      (integral_norm_le_lp_budget p.dual hd.aestronglyMeasurable hM hb)
    rwa [FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ s t hst] at hnorm
  have hpow : 0 < 1 - 1 / p.dual.val := by
    have h := p.dual.one_lt
    rw [sub_pos, div_lt_iff₀ p.dual.pos, one_mul]
    exact h
  have heqc : UniformEquicontinuous (fun j t => f j t) := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    have hlim : Tendsto (fun r : ℝ => M.toReal * r ^ (1 - 1 / p.dual.val)) (𝓝 0) (𝓝 0) := by
      have h := ((continuous_id.rpow_const (fun _ => Or.inr hpow.le)).const_mul M.toReal).continuousAt (x := (0 : ℝ))
      simpa only [id_eq, Real.zero_rpow hpow.ne', mul_zero, ContinuousAt] using h
    obtain ⟨δ, hδ, hsmall⟩ := Metric.tendsto_nhds_nhds.mp hlim ε hε
    refine ⟨δ, hδ, fun s t hst j => ?_⟩
    have hest : dist (f j s) (f j t) ≤ M.toReal * dist s t ^ (1 - 1 / p.dual.val) := by
      rcases le_total s.val t.val with h | h
      · rw [dist_comm (f j s), Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr h)]
        exact hmod j s t h
      · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
        exact hmod j t s h
    exact hest.trans_lt ((le_abs_self _).trans_lt (by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using
        hsmall (show dist (dist s t) 0 < δ by simpa using hst)))
  have heq : Equicontinuous ((↑) : range f → ClosedTime a b → StrongDual ℝ V) := by
    have hcompat :
        ((↑) : range f → ClosedTime a b → StrongDual ℝ V) =
        (fun j t => f j t) ∘ (fun g : range f => g.property.choose) := by
      funext g t
      exact congrArg (fun q : ClosedTime a b →ᵇ StrongDual ℝ V => q t)
        g.property.choose_spec.symm
    rw [hcompat]
    exact heqc.equicontinuous.comp _
  have hcompact := BoundedContinuousFunction.arzela_ascoli K hK (range f)
    (fun g t hg => by
      obtain ⟨j, rfl⟩ := hg
      exact hKsub ⟨A j t, by simpa only [Metric.mem_closedBall, dist_zero_right] using hbound j t, rfl⟩)
    heq
  obtain ⟨u, _, σ, hσ, hu⟩ := hcompact.tendsto_subseq
    (fun j => subset_closure (mem_range_self j))
  exact ⟨σ, u, hσ, f, fun _ _ => rfl, hu⟩

private theorem tendsto_integral_norm_of_eLpNorm
    {T X I : Type*} [MeasurableSpace T] [NormedAddCommGroup X]
    {μ : Measure T} [IsFiniteMeasure μ] {l : Filter I} (q : Exponent)
    {f : I → T → X} (hf : ∀ i, MemLp (f i) q.q μ)
    (h : Tendsto (fun i => eLpNorm (f i) q.q μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ t, ‖f i t‖ ∂μ) l (𝓝 0) := by
  have hh := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).mul_const
    ((μ.real univ) ^ (1 - 1 / q.val))
  simp only [ENNReal.toReal_zero, zero_mul] at hh
  exact squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun i => integral_norm_le_lp_budget q (hf i).aestronglyMeasurable
      (hf i).eLpNorm_lt_top le_rfl) hh

private theorem tendsto_integral_norm_of_dual
    {T V H I : Type*} [MeasurableSpace T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure T} [IsFiniteMeasure μ]
    {l : Filter I} (p : Exponent) (ι : V →L[ℝ] H) (hdense : DenseRange ι)
    (hcompact : IsCompactOperator ι) {z : I → T → V} (hz : ∀ i, MemLp (z i) p.q μ)
    {B : ℝ} (hB : 0 ≤ B) (hV : ∀ i, (∫ t, ‖z i t‖ ∂μ) ≤ B)
    (hD : Tendsto (fun i => ∫ t, ‖hToDual ι (ι (z i t))‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ t, ‖ι (z i t)‖ ∂μ) l (𝓝 0) := by
  let J := hToDual ι
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (2 * (B + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C, hC, hE⟩ := PParabolic.Analysis.Internal.exists_ehrling_constant_of_isCompactOperator
    ι J hcompact (hToDual_injective ι hdense) η hη
  have hsmall : ∀ᶠ i in l, dist (C * ∫ t, ‖J (ι (z i t))‖ ∂μ) 0 < ε / 2 :=
    Metric.tendsto_nhds.mp (by simpa only [mul_zero] using hD.const_mul C) _ (half_pos hε)
  filter_upwards [hsmall] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hC (integral_nonneg fun _ => norm_nonneg _))] at hi
  have hzi := (hz i).integrable p.q_one_lt.le
  have hιi := ι.integrable_comp hzi
  have hJi := J.integrable_comp hιi
  have hle : (∫ t, ‖ι (z i t)‖ ∂μ) ≤ η * B + C * ∫ t, ‖J (ι (z i t))‖ ∂μ := by
    calc
      _ ≤ ∫ t, η * ‖z i t‖ + C * ‖J (ι (z i t))‖ ∂μ :=
        integral_mono hιi.norm ((hzi.norm.const_mul η).add (hJi.norm.const_mul C))
          (fun t => hE (z i t))
      _ = η * (∫ t, ‖z i t‖ ∂μ) + C * ∫ t, ‖J (ι (z i t))‖ ∂μ := by
        rw [integral_add (hzi.norm.const_mul η) (hJi.norm.const_mul C),
          integral_const_mul, integral_const_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hV i) hη.le) le_rfl
  have hηB : η * B ≤ ε / 2 := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (B + 1))]
    nlinarith
  linarith

private theorem aestronglyMeasurable_grid_step
    {V : Type*} [NormedAddCommGroup V] {a b : ℝ} {hab : a < b}
    (τ : Grid a b hab) (c : Fin (τ.intervals + 2) → V) :
    AEStronglyMeasurable (step τ c) (timeMeasure a b) := by
  unfold step
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    aestronglyMeasurable_const.indicator (measurableSet_Ioc.preimage measurable_subtype_coe)

private theorem grid_step_subseq_in_L2
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (p : Exponent) (ι : V →L[ℝ] H) (hdense : DenseRange ι) (hcompact : IsCompactOperator ι)
    {a b : ℝ} (hab : a < b) (τ : ℕ → Grid a b hab) (c : ∀ j, Fin ((τ j).intervals + 2) → V)
    {M : ℝ≥0∞} (hM : M < ∞)
    (hstep : ∀ j, eLpNorm (step (τ j) (c j)) p.q (timeMeasure a b) ≤ M)
    (hstepTop : ∀ j, eLpNorm (fun t => ι (step (τ j) (c j) t)) ∞ (timeMeasure a b) ≤ M)
    (haffine : ∀ j, eLpNorm (fun t : Time a b => ι (affine (τ j) (c j) (Time.toClosed t)))
      ∞ (timeMeasure a b) ≤ M)
    (hder : ∀ j, eLpNorm (fun t => hToDual ι (ι (slope (τ j) (c j) t)))
      p.dual.q (timeMeasure a b) ≤ M)
    (hgap : Tendsto (fun j => eLpNorm (fun t : Time a b => hToDual ι
      (ι (step (τ j) (c j) t) - ι (affine (τ j) (c j) (Time.toClosed t))))
      p.dual.q (timeMeasure a b)) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (u : Lp H 2 (timeMeasure a b))
      (s : ℕ → Lp H 2 (timeMeasure a b)), StrictMono σ ∧
      (∀ j, (s j : Time a b → H) =ᵐ[timeMeasure a b] fun t => ι (step (τ j) (c j) t)) ∧
      Tendsto (s ∘ σ) atTop (𝓝 u) := by
  let μ := timeMeasure a b
  let J := hToDual ι
  let S (j : ℕ) := step (τ j) (c j)
  let A (j : ℕ) (t : Time a b) := affine (τ j) (c j) (Time.toClosed t)
  let K := M.toReal
  have hSm j : MemLp (S j) p.q μ :=
    (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2 ((hstep j).trans_lt hM)
  have hSh j : MemLp (ι ∘ S j) ∞ μ :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 ((hstepTop j).trans_lt hM)
  have hAh j : MemLp (ι ∘ A j) ∞ μ :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 ((haffine j).trans_lt hM)
  have hSbd j : ∀ᵐ t ∂μ, ‖ι (S j t)‖ ≤ K := by
    filter_upwards [ae_eNorm_le_of_eLpNorm_top_bound hM (hstepTop j)] with t ht
    simpa only [toReal_enorm] using ENNReal.toReal_mono hM.ne ht
  let g (j : ℕ) (t : Time a b) := J (ι (S j t) - ι (A j t))
  have hg (j : ℕ) : MemLp (g j) p.dual.q μ := J.comp_memLp'
    (((hSh j).sub (hAh j)).mono_exponent le_top)
  -- The affine paths converge uniformly in the dual. The gaps transfer
  -- this to Cauchy control of the step paths in the time integral.
  obtain ⟨σ, w, hσ, f, hf, hlim⟩ := affine_dual_subseq p ι hcompact hab τ c hM haffine hder
  let l := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)
  let Z (ij : ℕ × ℕ) := S (σ ij.1) - S (σ ij.2)
  have hZm ij : MemLp (Z ij) p.q μ := (hSm _).sub (hSm _)
  have hSbnd j : (∫ t, ‖S j t‖ ∂μ) ≤ K * (μ.real univ) ^ (1 - 1 / p.val) :=
    integral_norm_le_lp_budget p (hSm j).aestronglyMeasurable hM (hstep j)
  let B := K * (μ.real univ) ^ (1 - 1 / p.val)
  have hB : 0 ≤ B := mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg MeasureTheory.measureReal_nonneg _)
  have hZbnd ij : (∫ t, ‖Z ij t‖ ∂μ) ≤ B + B := by
    have h1 := ((hSm (σ ij.1)).integrable p.q_one_lt.le).norm
    have h2 := ((hSm (σ ij.2)).integrable p.q_one_lt.le).norm
    calc
      _ ≤ ∫ t, ‖S (σ ij.1) t‖ + ‖S (σ ij.2) t‖ ∂μ :=
        integral_mono ((hZm ij).integrable p.q_one_lt.le).norm (h1.add h2)
          (fun t => norm_sub_le _ _)
      _ ≤ B + B := by
        rw [integral_add h1 h2]
        exact add_le_add (hSbnd _) (hSbnd _)
  have hgap1 := (tendsto_integral_norm_of_eLpNorm p.dual hg hgap).comp hσ.tendsto_atTop
  have hdist : Tendsto (fun ij : ℕ × ℕ => dist (f (σ ij.1)) (f (σ ij.2))) l (𝓝 0) := by
    simpa only [Function.comp_apply, dist_self] using
      (hlim.comp (tendsto_fst (g := atTop))).dist (hlim.comp (tendsto_snd (f := atTop)))
  have hdual : Tendsto (fun ij => ∫ t, ‖J (ι (Z ij t))‖ ∂μ) l (𝓝 0) := by
    have hupper := ((hgap1.comp (tendsto_fst (g := atTop))).add (hdist.mul_const (μ.real univ))).add
      (hgap1.comp (tendsto_snd (f := atTop)))
    simp only [Function.comp_apply, zero_mul, zero_add] at hupper
    apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ hupper
    intro ij
    have h1 := ((hg (σ ij.1)).integrable p.dual.q_one_lt.le).norm
    have h2 := ((hg (σ ij.2)).integrable p.dual.q_one_lt.le).norm
    let C := dist (f (σ ij.1)) (f (σ ij.2))
    have hC : Integrable (fun _ : Time a b => C) μ := integrable_const _
    calc
      _ ≤ ∫ t, ‖g (σ ij.1) t‖ + C + ‖g (σ ij.2) t‖ ∂μ := by
        apply integral_mono (J.integrable_comp
          (ι.integrable_comp ((hZm ij).integrable p.q_one_lt.le))).norm ((h1.add hC).add h2)
        intro t
        have hmid := BoundedContinuousFunction.dist_coe_le_dist
          (f := f (σ ij.1)) (g := f (σ ij.2)) (Time.toClosed t)
        rw [dist_eq_norm, hf, hf] at hmid
        let d := J (ι (A (σ ij.1) t)) - J (ι (A (σ ij.2) t))
        have hd : ‖d‖ ≤ C := hmid
        have he : J (ι (Z ij t)) = (g (σ ij.1) t + d) - g (σ ij.2) t := by
          simp only [Z, Pi.sub_apply, g, d, map_sub]
          abel
        change ‖J (ι (Z ij t))‖ ≤ ‖g (σ ij.1) t‖ + C + ‖g (σ ij.2) t‖
        rw [he]
        exact (norm_sub_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hd)) le_rfl)
      _ = _ := by
        have hleft := integral_add h1 hC
        have hright := integral_add (h1.add hC) h2
        simp only [Pi.add_apply, integral_const, smul_eq_mul] at hleft hright
        rw [hright, hleft, mul_comm]
  -- Ehrling controls the first moment, and the common height bound controls the second.
  have hH1 := tendsto_integral_norm_of_dual p ι hdense hcompact hZm
    (add_nonneg hB hB) hZbnd hdual
  have hH2 : Tendsto (fun ij => eLpNorm (ι ∘ Z ij) 2 μ) l (𝓝 0) := by
    have he := PParabolic.Analysis.Internal.tendsto_eLpNorm_zero_of_uniform_bound
      (μ := μ) (l := l) (f := fun ij => ι ∘ Z ij) (K := K + K) (r := 2) (by norm_num)
      (fun ij => ι.integrable_comp ((hZm ij).integrable p.q_one_lt.le))
      (fun ij => by
        filter_upwards [hSbd (σ ij.1), hSbd (σ ij.2)] with t h₁ h₂
        exact (by
          change ‖ι (S (σ ij.1) t - S (σ ij.2) t)‖ ≤ K + K
          rw [map_sub]
          exact (norm_sub_le _ _).trans (add_le_add h₁ h₂))) hH1
    norm_num at he ⊢
    exact he
  let s (j : ℕ) : Lp H 2 μ := ((hSh j).mono_exponent le_top).toLp (ι ∘ S j)
  have hs (j : ℕ) : (s j : Time a b → H) =ᵐ[μ] ι ∘ S j :=
    MemLp.coeFn_toLp _
  have hnorm ij : ‖s (σ ij.1) - s (σ ij.2)‖ = (eLpNorm (ι ∘ Z ij) 2 μ).toReal := by
    rw [Lp.norm_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [hs (σ ij.1), hs (σ ij.2), Lp.coeFn_sub (s (σ ij.1)) (s (σ ij.2))]
      with t h₁ h₂ hh
    simpa only [Pi.sub_apply, h₁, h₂, Function.comp_apply, Z, map_sub] using hh
  have hCauchy : CauchySeq (s ∘ σ) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hH2
    simpa only [dist_eq_norm, Function.comp_apply, Function.comp_def, hnorm, ENNReal.toReal_zero]
      using hh
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hCauchy
  exact ⟨σ, u, s, hσ, hs, hu⟩

private theorem ae_grid_step_sections
    {n : ℕ} {D : Set (Space n)} {a b : ℝ} {hab : a < b}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ι : V →L[ℝ] ValueLp D) (τ : Grid a b hab) (c : Fin (τ.intervals + 2) → V)
    (t : Time a b) :
    (ι (step τ c t) : Space n → ℝ) =ᵐ[spatialMeasure D] fun x =>
      ∑ i : Fin (τ.intervals + 1),
        (gridCell τ i).indicator (fun _ => (ι (c i.succ) : Space n → ℝ) x) t := by
  classical
  rw [step, map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun i => ι ((gridCell τ i).indicator (fun _ => c i.succ) t)),
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := spatialMeasure D)] with x hx hzero
  rw [hx]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : t ∈ gridCell τ i
  · simp only [Set.indicator_of_mem hi]
  · simp only [Set.indicator_of_notMem hi, map_zero, hzero, Pi.zero_apply]

set_option linter.unusedVariables false in
/-- Compactness of the step interpolants on the nonuniform grids of the lifted solve. -/
theorem _root_.PParabolic.Coefficient.Internal.stopped_dirichlet_discrete_compactness
    {n : ℕ} (p : Exponent) (D : Set (Space n)) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] ValueLp D) (hinj : Function.Injective ι) (hdense : DenseRange ι)
    (hcompact : IsCompactOperator ι) (a b : ℝ) (hab : a < b)
    (τ : ℕ → Grid a b hab) (c : ∀ j, Fin ((τ j).intervals + 2) → V)
    (h : ℕ → ℝ) (hh : Antitone h) (hlim : Tendsto h atTop (𝓝 0))
    (hmesh : ∀ j, gridMesh (τ j) ≤ h j) :
    (∃ M : ℝ≥0∞, M < (⊤ : ℝ≥0∞) ∧ ∀ j,
      eLpNorm (step (τ j) (c j)) p.q (timeMeasure a b) ≤ M ∧
      eLpNorm (fun t : Time a b => affine (τ j) (c j) (Time.toClosed t))
        p.q (timeMeasure a b) ≤ M ∧
      eLpNorm (fun t : Time a b => ι (step (τ j) (c j) t)) ⊤ (timeMeasure a b) ≤ M ∧
      eLpNorm (fun t : Time a b => ι (affine (τ j) (c j) (Time.toClosed t)))
        ⊤ (timeMeasure a b) ≤ M ∧
      eLpNorm (fun t => hToDual ι (ι (slope (τ j) (c j) t))) p.dual.q (timeMeasure a b) ≤ M) →
    Tendsto (fun j => eLpNorm (fun t : Time a b => hToDual ι
      (ι (step (τ j) (c j) t) - ι (affine (τ j) (c j) (Time.toClosed t))))
        p.dual.q (timeMeasure a b)) atTop (𝓝 0) →
    let values := fun j t => ι (step (τ j) (c j) t)
    ∃ (σ : ℕ → ℕ) (u : Time a b → ValueLp D) (U : Space n × Time a b → ℝ),
      StrictMono σ ∧ MemLp u p.q (timeMeasure a b) ∧
      AEStronglyMeasurable U (spaceTimeMeasure D a b) ∧
      (∀ᵐ t ∂timeMeasure a b,
        (fun x => U (x, t)) =ᵐ[spatialMeasure D] (u t : Space n → ℝ)) ∧
      Tendsto (fun j => eLpNorm (values (σ j) - u) p.q (timeMeasure a b)) atTop (𝓝 0) ∧
      TendstoInMeasure (spaceTimeMeasure D a b)
        (fun j (z : Space n × Time a b) => ∑ i : Fin ((τ (σ j)).intervals + 1),
          (gridCell (τ (σ j)) i).indicator (fun _ => (ι (c (σ j) i.succ) : Space n → ℝ) z.1) z.2)
        atTop U := by
  classical
  rintro ⟨M, hM, hbudgets⟩ hgap
  dsimp only
  let μ := timeMeasure a b
  let ν := spaceTimeMeasure D a b
  let v (j : ℕ) (t : Time a b) := ι (step (τ j) (c j) t)
  obtain ⟨σ, u, s, hσ, hs, hlim⟩ := grid_step_subseq_in_L2 p ι hdense hcompact hab τ c hM
    (fun j => (hbudgets j).1) (fun j => (hbudgets j).2.2.1)
    (fun j => (hbudgets j).2.2.2.1) (fun j => (hbudgets j).2.2.2.2) hgap
  obtain ⟨e, _, he⟩ := FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry
    D a b (E := ℝ) 2 (by norm_num)
  let U := e.symm u
  have hU : ∀ᵐ t ∂μ, (fun x => U (x, t)) =ᵐ[spatialMeasure D] (u t : Space n → ℝ) :=
    (he u).mono fun _ ht => ht.symm
  have hvbd j : ∀ᵐ t ∂μ, ‖v j t‖ ≤ M.toReal := by
    filter_upwards [ae_eNorm_le_of_eLpNorm_top_bound hM (hbudgets j).2.2.1] with t ht
    simpa only [toReal_enorm] using ENNReal.toReal_mono hM.ne ht
  have hsbd j : ∀ᵐ t ∂μ, ‖s j t‖ ≤ M.toReal := by
    filter_upwards [hs j, hvbd j] with t ht hb
    exact ht ▸ hb
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hubd : ∀ᵐ t ∂μ, ‖u t‖ ≤ M.toReal := by
    filter_upwards [hk, ae_all_iff.mpr hsbd] with t ht hbd
    exact le_of_tendsto ht.norm (Eventually.of_forall fun j => hbd (σ (k j)))
  have huTop := memLp_top_of_bound (Lp.aestronglyMeasurable u) M.toReal hubd
  have hv2 j : MemLp (v j) 2 μ := (Lp.memLp (s j)).ae_eq (hs j)
  have h2eq j : eLpNorm (v (σ j) - (u : Time a b → ValueLp D)) 2 μ = ‖s (σ j) - u‖ₑ := by
    rw [Lp.enorm_def]
    apply eLpNorm_congr_ae
    filter_upwards [hs (σ j), Lp.coeFn_sub (s (σ j)) u] with t h₁ h₂
    simpa only [Pi.sub_apply, h₁] using h₂.symm
  have h2 : Tendsto (fun j => eLpNorm (v (σ j) - (u : Time a b → ValueLp D)) 2 μ) atTop (𝓝 0) := by
    simp_rw [h2eq]
    simpa only [Function.comp_apply, sub_self, enorm_zero] using (hlim.sub_const u).enorm
  let two : Exponent := ⟨2, by norm_num⟩
  have htwo : two.q = 2 := by norm_num [two, Exponent.q]
  have hdiff j : MemLp (v (σ j) - (u : Time a b → ValueLp D)) 2 μ := (hv2 (σ j)).sub (Lp.memLp u)
  have hLp : Tendsto (fun j => eLpNorm (v (σ j) - (u : Time a b → ValueLp D)) p.q μ) atTop (𝓝 0) :=
    PParabolic.Analysis.Internal.tendsto_eLpNorm_zero_of_uniform_bound p.one_lt.le
      (fun j => (hdiff j).integrable (by norm_num))
      (fun j => by
        filter_upwards [hvbd (σ j), hubd] with t ht hu
        exact (norm_sub_le _ _).trans (add_le_add ht hu))
      (tendsto_integral_norm_of_eLpNorm two
        (fun j => by simpa only [htwo] using hdiff j) (by simpa only [htwo] using h2))
  refine ⟨σ, u, U, hσ, huTop.mono_exponent le_top, Lp.aestronglyMeasurable U, hU, hLp, ?_⟩
  let W (j : ℕ) (z : Space n × Time a b) :=
    ∑ i : Fin ((τ (σ j)).intervals + 1), (gridCell (τ (σ j)) i).indicator
      (fun _ => (ι (c (σ j) i.succ) : Space n → ℝ) z.1) z.2
  have hWm (j : ℕ) : AEStronglyMeasurable (W j) ν := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    have hf := (Lp.aestronglyMeasurable (ι (c (σ j) i.succ))).aemeasurable
    have hm : MeasurableSet ((Prod.snd : Space n × Time a b → Time a b) ⁻¹' gridCell (τ (σ j)) i) :=
      (measurableSet_Ioc.preimage measurable_subtype_coe).preimage measurable_snd
    exact ((hf.comp_fst (ν := μ)).aestronglyMeasurable.indicator hm).congr
      (Eventually.of_forall fun z => by
        by_cases hz : z.2 ∈ gridCell (τ (σ j)) i <;> simp [hz])
  have hW (j : ℕ) : (e.symm (s (σ j)) : Space n × Time a b → ℝ) =ᵐ[ν] W j := by
    apply FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      (Lp.aestronglyMeasurable _) (hWm j)
    filter_upwards [he (s (σ j)), hs (σ j)] with t h₁ h₂
    rw [h₂] at h₁
    exact h₁.symm.trans (ae_grid_step_sections ι (τ (σ j)) (c (σ j)) t)
  exact TendstoInMeasure.congr_left hW
    (tendstoInMeasure_of_tendsto_Lp (e.symm.continuous.continuousAt.tendsto.comp hlim))

section Maximum

open _root_.PParabolic.Equation.LocalEnergy.Weak (HasEnergyOn HasCoherentSpatialGradient cylinderMeasure
  testSpatialGradient testTimeDerivative)
open _root_.PParabolic.Equation.Internal.LocalEnergy.Weak
open _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual

/-- Identify the product and restricted-volume carriers on a cylinder. -/
private theorem cylinder_measure_eq_restrict {n : ℕ} (D : Set (Space n)) (a b : ℝ) :
    cylinderMeasure D a b = volume.restrict (spaceTimeCylinder D a b) := by
  simp only [cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  rfl

/-- Use the growth bound for the original coefficient flux on a cylinder. -/
private theorem max_memLp_flux {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} {a b : ℝ} {G : Space n × ℝ → HilbertVec n}
    (hG : MemLp G p.q (cylinderMeasure D a b)) :
    MemLp (fun z => A z (G z)) p.dual.q (cylinderMeasure D a b) :=
  memLp_flux p (ν := ν) (Λ := Λ) A
    (by rw [cylinder_measure_eq_restrict]; exact Measure.restrict_le_self) hG

/-- Pair the actual coefficient flux with an energy-class spatial test. -/
private theorem integrable_flux_pair {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} {a b : ℝ} {G B : Space n × ℝ → HilbertVec n}
    (hG : MemLp G p.q (cylinderMeasure D a b))
    (hB : MemLp B p.q (cylinderMeasure D a b)) :
    Integrable (fun z => inner ℝ (A z (G z)) (B z)) (cylinderMeasure D a b) := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hF := max_memLp_flux (ν := ν) (Λ := Λ) A hG
  exact (hF.norm.integrable_mul hB.norm).mono' (hF.aestronglyMeasurable.inner hB.aestronglyMeasurable)
    (ae_of_all _ fun z => norm_inner_le_norm _ _)

/-- Extend the averaged residual from smooth tests to bounded spatial energy tests. -/
private theorem forward_bounded_test {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} {a b h : ℝ} {u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a b) u G)
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hE : HasEnergyOn p D a b u G) (hh : 0 < h)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKQ : K ⊆ spaceTimeCylinder D a (b-h))
    (f : Space n × ℝ → ℝ) (g : Space n × ℝ → HilbertVec n)
    (hsupp : Function.support f ⊆ K) (hf : AEStronglyMeasurable f volume)
    (M : ℝ) (hM : ∀ y, ‖f y‖ ≤ M) (hf0 : ∀ y, 0 ≤ f y)
    (hg : MemLp g p.q volume) (hweak : Density.HasSpatialDistributionGradient f g) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let v := AveragedResidual.sourceTimeExtension a b u
    let F := fun i : Fin n => AveragedResidual.sourceTimeExtension a b (fun y => A y (G y) i)
    Integrable (fun y => AveragedResidual.forwardDifferenceQuotient h v y * f y) μ ∧
    (∀ i, Integrable (fun y =>
      Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2 * g y i) μ) ∧
    (∫ y, AveragedResidual.forwardDifferenceQuotient h v y * f y + ∑ i,
      Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2 * g y i ∂μ) ≤ 0 := by
  have hA := AveragedResidual.memLp_forwardDifferenceQuotient
    (AveragedResidual.sourceTimeExtension_memLp u hE.value_memLp) h
  have hflux := max_memLp_flux (ν := ν) (Λ := Λ) A hE.gradient_memLp
  have hF (i : Fin n) := AveragedResidual.memLp_spatialMovingTimeAverage
    (volume.restrict D) p.dual
    (AveragedResidual.sourceTimeExtension_memLp _ (hflux.eval_piLp i)) hh
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let U₀ := sourceTimeExtension a b u
  let F₀ (i : Fin n) := sourceTimeExtension a b (fun y => A y (G y) i)
  have hU₀ : MemLp U₀ p.q μ := sourceTimeExtension_memLp _ hE.value_memLp
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a b) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hU₁ : Integrable U₀ μ := memLp_one_iff_integrable.mp
    (sourceTimeExtension_memLp _ (memLp_one_iff_integrable.mpr
      (hE.value_memLp.integrable p.q_one_lt.le)))
  have hF₀ (i : Fin n) : MemLp (F₀ i) p.dual.q μ := sourceTimeExtension_memLp _ (hflux.eval_piLp i)
  have hsign (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a b))
      (hφ : ∀ z, 0 ≤ φ.val z) :
      (∫ z, -U₀ z * testTimeDerivative φ.val z + ∑ i, F₀ i z * testSpatialGradient φ.val z i ∂μ) ≤ 0 := by
    have hres := hu.2 φ hφ
    simp only [Pi.zero_apply, zero_mul, integral_zero] at hres
    rw [← cylinder_measure_eq_restrict] at hres
    change (∫ z, _ ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) ≤ 0 at hres
    rw [← Measure.restrict_univ (μ := volume.restrict D), Measure.prod_restrict,
      ← integral_indicator (MeasurableSet.univ.prod measurableSet_Ioo)] at hres
    refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans_le hres
    by_cases hz : z ∈ (univ : Set (Space n)) ×ˢ Ioo a b
    · simp only [U₀, F₀, sourceTimeExtension, indicator_of_mem hz, weakIntegrand,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [U₀, F₀, sourceTimeExtension, indicator_of_notMem hz, neg_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
  have hres (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a (b-h)))
      (hφ : ∀ z, 0 ≤ φ.val z) := by
    have htest := (forwardDifference_forced_residual p U₀ F₀ 0 hU₀ hU₁ hF₀ MemLp.zero
      (fun φ hφ => by simpa only [Pi.zero_apply, zero_mul, sub_zero] using hsign φ hφ)
      hh φ hφ).2.2.2
    simpa only [Pi.zero_apply, integral_zero, Analysis.Internal.movingTimeAverage, smul_zero,
      zero_mul, sub_zero] using htest
  exact Wiener.LocalEnergy.Weak.Testing.bounded_test_residual_nonpos p D hD a (b-h) _ _ hA hF hres
    K hK hKQ f g hsupp hf M hM hf0 hg hweak

/-- Test each forward-averaged subsolution with its complementary cap. -/
private theorem paired_forward_max_tests {n : ℕ} {p : Exponent}
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b h ε : ℝ} {u v : Space n × ℝ → ℝ} {Gu Gv : Space n × ℝ → HilbertVec n}
    (Hu : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a b) u Gu) (Hv : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a b) v Gv)
    (hu : HasEnergyOn p D a b u Gu) (hv : HasEnergyOn p D a b v Gv)
    (hh : 0 < h) (hε : 0 < ε)
    (η : Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ spaceTimeCylinder D a (b-h)) (hη01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) :
    let d := Renormalized.averagedValue h a b (fun z => v z-u z)
    let H := Renormalized.averagedGradient h a b (fun z => Gv z-Gu z)
    let θ := fun z => ε⁻¹*cappedPositivePart ε (0-d z)
    let Gθ := fun z => ε⁻¹ • (if -ε < d z ∧ d z < 0 then -H z else 0)
    let f₁ := fun z => η z*θ z
    let g₁ := fun z => η z • Gθ z+θ z • testSpatialGradient η z
    let f₂ := fun z => η z*(1-θ z)
    let g₂ := fun z => η z • (-Gθ z)+(1-θ z) • testSpatialGradient η z
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let Q₁ := AveragedResidual.forwardDifferenceQuotient h (AveragedResidual.sourceTimeExtension a b u)
    let Q₂ := AveragedResidual.forwardDifferenceQuotient h (AveragedResidual.sourceTimeExtension a b v)
    let F₁ := fun i z => Analysis.Internal.movingTimeAverage h
      (fun t => AveragedResidual.sourceTimeExtension a b (fun y => A y (Gu y) i) (z.1,t)) z.2
    let F₂ := fun i z => Analysis.Internal.movingTimeAverage h
      (fun t => AveragedResidual.sourceTimeExtension a b (fun y => A y (Gv y) i) (z.1,t)) z.2
    (Integrable (fun z => Q₁ z*f₁ z) μ ∧
      (∀ i, Integrable (fun z => F₁ i z*g₁ z i) μ) ∧
      (∫ z, Q₁ z*f₁ z+∑ i, F₁ i z*g₁ z i ∂μ) ≤ 0) ∧
    (Integrable (fun z => Q₂ z*f₂ z) μ ∧
      (∀ i, Integrable (fun z => F₂ i z*g₂ z i) μ) ∧
      (∫ z, Q₂ z*f₂ z+∑ i, F₂ i z*g₂ z i ∂μ) ≤ 0) := by
  dsimp only
  let d := Renormalized.averagedValue h a b (fun z => v z-u z)
  let H := Renormalized.averagedGradient h a b (fun z => Gv z-Gu z)
  let θ := fun z => ε⁻¹*cappedPositivePart ε (0-d z)
  let Gθ := fun z => ε⁻¹ • (if -ε < d z ∧ d z < 0 then -H z else 0)
  obtain ⟨hθ,hcom,hθ01⟩ := Wiener.LocalEnergy.Weak.complementary_averaged_difference_states hD hb hu hv hh hε
  have hbθ : ∀ᵐ z ∂cylinderMeasure D a (b-h), ‖θ z‖ ≤ 1 := by
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (hθ01 z).1]
    exact (hθ01 z).2
  have hbcom : ∀ᵐ z ∂cylinderMeasure D a (b-h), ‖1-θ z‖ ≤ 1 := by
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hθ01 z).2)]
    exact sub_le_self 1 (hθ01 z).1
  have hid : ∀ r : ℝ, |deriv (id : ℝ → ℝ) r| ≤ (1:ℝ) := by
    intro r
    simp only [deriv_id,abs_one,le_refl]
  have hdata₁ := Renormalized.nonlinearTest_memLp hD hb hθ 1 hbθ η hη hcη hsη id contDiff_id hid
  have hdata₂ := Renormalized.nonlinearTest_memLp hD hb hcom 1 hbcom η hη hcη hsη id contDiff_id hid
  have hw₁ := Renormalized.nonlinearTest_spatialDistribution hD hb hθ 1 hbθ η hη hcη hsη id contDiff_id hid
  have hw₂ := Renormalized.nonlinearTest_spatialDistribution hD hb hcom 1 hbcom η hη hcη hsη id contDiff_id hid
  have hf₁0 (z : Space n × ℝ) : 0 ≤ Renormalized.nonlinearValue η id θ z :=
    mul_nonneg (hη01 z).1 (hθ01 z).1
  have hf₂0 (z : Space n × ℝ) : 0 ≤ Renormalized.nonlinearValue η id (fun z => 1-θ z) z :=
    mul_nonneg (hη01 z).1 (sub_nonneg.mpr (hθ01 z).2)
  have hf₁B (z : Space n × ℝ) : ‖Renormalized.nonlinearValue η id θ z‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hf₁0 z)]
    exact (mul_le_of_le_one_left (hθ01 z).1 (hη01 z).2).trans (hθ01 z).2
  have hf₂B (z : Space n × ℝ) : ‖Renormalized.nonlinearValue η id (fun z => 1-θ z) z‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hf₂0 z)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr (hθ01 z).2) (hη01 z).2).trans
      (sub_le_self 1 (hθ01 z).1)
  have hres₁ := forward_bounded_test (ν := ν) (Λ := Λ) A Hu hD hb hu hh
    (tsupport η) hcη hsη _ _ (Renormalized.nonlinearValue_support η id θ)
    hdata₁.1.aestronglyMeasurable 1 hf₁B hf₁0 hdata₁.2 hw₁
  have hres₂ := forward_bounded_test (ν := ν) (Λ := Λ) A Hv hD hb hv hh
    (tsupport η) hcη hsη _ _ (Renormalized.nonlinearValue_support η id (fun z => 1-θ z))
    hdata₂.1.aestronglyMeasurable 1 hf₂B hf₂0 hdata₂.2 hw₂
  simpa only [Renormalized.nonlinearValue,Renormalized.nonlinearGradient,
    id_eq,deriv_id,mul_one,θ,Gθ,d,H] using And.intro hres₁ hres₂

/-- Pass from forward averages of the original flux to the capped spatial test. -/
private theorem cross_capped_spatial_flux_limit {n : ℕ} {p : Exponent}
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} {u w : Space n × ℝ → ℝ} {Gu Gw : Space n × ℝ → HilbertVec n}
    (hu : HasEnergyOn p D a b u Gu) (hw : HasEnergyOn p D a b w Gw)
    (k M : ℝ) (hM : 0 < M) (η : Space n × ℝ → ℝ)
    (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ spaceTimeCylinder D a b)
    (s : ℕ → ℝ) (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let W := fun y => cappedPositivePart M (k-w y)
    let H := fun y => if k-M < w y ∧ w y < k then -Gw y else 0
    let g := fun y => η y • H y+W y • testSpatialGradient η y
    let Ws := fun j y => cappedPositivePart M (k-Renormalized.averagedValue (s j) a b w y)
    let Hs := fun j y => if k-M < Renormalized.averagedValue (s j) a b w y ∧
      Renormalized.averagedValue (s j) a b w y < k
        then -Renormalized.averagedGradient (s j) a b Gw y else 0
    let gs := fun j y => η y • Hs j y+Ws j y • testSpatialGradient η y
    let Fs := fun j (i : Fin n) (y : Space n × ℝ) => Analysis.Internal.movingTimeAverage (s j)
      (fun t => AveragedResidual.sourceTimeExtension a b (fun z => A z (Gu z) i) (y.1,t)) y.2
    (∀ j, Integrable (fun y => ∑ i, Fs j i y*gs j y i) ((volume.restrict D).prod volume)) ∧
    Integrable (fun y => inner ℝ (A y (Gu y)) (g y)) (cylinderMeasure D a b) ∧
    Tendsto (fun j => ∫ y, ∑ i, Fs j i y*gs j y i ∂(volume.restrict D).prod volume)
      atTop (𝓝 (∫ y, inner ℝ (A y (Gu y)) (g y) ∂cylinderMeasure D a b)) := by
  dsimp only
  let μ := cylinderMeasure D a b
  let W := fun y => cappedPositivePart M (k-w y)
  let H := fun y => if k-M < w y ∧ w y < k then -Gw y else 0
  let g := fun y => η y • H y+W y • testSpatialGradient η y
  let Ws := fun j y => cappedPositivePart M (k-Renormalized.averagedValue (s j) a b w y)
  let Hs := fun j y => if k-M < Renormalized.averagedValue (s j) a b w y ∧
    Renormalized.averagedValue (s j) a b w y < k
      then -Renormalized.averagedGradient (s j) a b Gw y else 0
  let gs := fun j y => η y • Hs j y+Ws j y • testSpatialGradient η y
  let Fs := fun j (i : Fin n) (y : Space n × ℝ) => Analysis.Internal.movingTimeAverage (s j)
    (fun t => AveragedResidual.sourceTimeExtension a b (fun z => A z (Gu z) i) (y.1,t)) y.2
  obtain ⟨hgm,hgsm,hgt⟩ := (HasEnergyOn.Internal.capped_test_gradient_tendsto (hE := hw) hD hb k M hM η hη hcη hs hst)
  have hF : MemLp (fun y => A y (Gu y)) p.dual.q μ := max_memLp_flux (ν := ν) (Λ := Λ) A hu.gradient_memLp
  have hFs (j : ℕ) (i : Fin n) : MemLp (Fs j i) p.dual.q μ := by
    exact (AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D) p.dual
      (AveragedResidual.sourceTimeExtension_memLp _ (hF.eval_piLp i)) (hs j)).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hsi (j : ℕ) (i : Fin n) : Integrable (fun y => Fs j i y*gs j y i) μ :=
    (hFs j i).integrable_mul ((hgsm j).eval_piLp i)
  have hi (i : Fin n) : Integrable (fun y => A y (Gu y) i*g y i) μ :=
    (hF.eval_piLp i).integrable_mul (hgm.eval_piLp i)
  have ht (i : Fin n) : Tendsto (fun j => ∫ y, Fs j i y*gs j y i ∂μ) atTop
      (𝓝 (∫ y, A y (Gu y) i*g y i ∂μ)) := by
    apply tendsto_integral_mul_of_strong_pair p (hF.eval_piLp i) (hgm.eval_piLp i)
      (fun j => hFs j i) (fun j => (hgsm j).eval_piLp i) (tendsto_eLpNorm_source_average_sub p.dual (hF.eval_piLp i) hs hst)
    apply Renormalized.tendsto_eLpNorm_of_norm_le_mul hgt (C := 1)
    intro j
    filter_upwards with y
    change ‖(gs j y-g y) i‖ ≤ 1*‖gs j y-g y‖
    simpa only [one_mul] using PiLp.norm_apply_le (gs j y-g y) i
    exact fun j => (((hgsm j).sub hgm).eval_piLp i).aestronglyMeasurable
  have hinner (y : Space n × ℝ) : (∑ i, A y (Gu y) i*g y i) =
      inner ℝ (A y (Gu y)) (g y) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply,conj_trivial]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have htransport (j : ℕ) := cutoff_spatial_pairing_transport D a b η (Ws j) (Hs j) (Fs j) hsη
  refine ⟨fun j => (htransport j).1.mp
    (integrable_finsetSum Finset.univ (fun i _ => hsi j i)),?_,?_⟩
  · exact (integrable_finsetSum Finset.univ (fun i _ => hi i)).congr (Eventually.of_forall hinner)
  · have hsum := tendsto_finsetSum Finset.univ (fun i _ => ht i)
    have heq (j : ℕ) : (∑ i, ∫ y, Fs j i y*gs j y i ∂μ) =
        ∫ y, ∑ i, Fs j i y*gs j y i ∂(volume.restrict D).prod volume := by
      rw [(htransport j).2,integral_finsetSum _ (fun i _ => hsi j i)]
    have heq₀ : (∑ i, ∫ y, A y (Gu y) i*g y i ∂μ) =
        ∫ y, inner ℝ (A y (Gu y)) (g y) ∂μ := by
      rw [← integral_finsetSum _ (fun i _ => hi i)]
      exact integral_congr_ae (Eventually.of_forall hinner)
    simpa only [heq,heq₀] using hsum

/-- Pass to the original flux against the fixed spatial test gradient. -/
private theorem source_spatial_flux_limit {n : ℕ} {p : Exponent}
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} {a b : ℝ} {u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n} (hu : HasEnergyOn p D a b u G)
    (η : Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ spaceTimeCylinder D a b)
    (s : ℕ → ℝ) (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let F := fun j (i : Fin n) (y : Space n × ℝ) => Analysis.Internal.movingTimeAverage (s j)
      (fun t => AveragedResidual.sourceTimeExtension a b (fun z => A z (G z) i) (y.1,t)) y.2
    (∀ j, Integrable (fun y => ∑ i, F j i y*testSpatialGradient η y i)
      ((volume.restrict D).prod volume)) ∧
    Integrable (fun y => inner ℝ (A y (G y)) (testSpatialGradient η y)) (cylinderMeasure D a b) ∧
    Tendsto (fun j => ∫ y, ∑ i, F j i y*testSpatialGradient η y i ∂(volume.restrict D).prod volume)
      atTop (𝓝 (∫ y, inner ℝ (A y (G y)) (testSpatialGradient η y) ∂cylinderMeasure D a b)) := by
  dsimp only
  let μ := cylinderMeasure D a b
  let F := fun j (i : Fin n) (y : Space n × ℝ) => Analysis.Internal.movingTimeAverage (s j)
      (fun t => AveragedResidual.sourceTimeExtension a b (fun z => A z (G z) i) (y.1,t)) y.2
  have hg : MemLp (testSpatialGradient η) p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    exact ((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcη.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i,0)) |>.mono_measure (by
        change cylinderMeasure D a b ≤ volume
        rw [cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
        exact Measure.restrict_le_self)
  have hF : MemLp (fun y => A y (G y)) p.dual.q μ := max_memLp_flux (ν := ν) (Λ := Λ) A hu.gradient_memLp
  have hFs (j : ℕ) (i : Fin n) : MemLp (F j i) p.dual.q μ :=
    (AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D) p.dual
      (AveragedResidual.sourceTimeExtension_memLp _ (hF.eval_piLp i)) (hs j)).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hi (i : Fin n) : Integrable (fun y => A y (G y) i*testSpatialGradient η y i) μ :=
    (hF.eval_piLp i).integrable_mul (hg.eval_piLp i)
  have hsi (j : ℕ) (i : Fin n) : Integrable (fun y => F j i y*testSpatialGradient η y i) μ :=
    (hFs j i).integrable_mul (hg.eval_piLp i)
  have ht (i : Fin n) : Tendsto (fun j => ∫ y, F j i y*testSpatialGradient η y i ∂μ) atTop
      (𝓝 (∫ y, A y (G y) i*testSpatialGradient η y i ∂μ)) := by
    apply tendsto_integral_mul_of_strong_pair p (hF.eval_piLp i) (hg.eval_piLp i)
      (fun j => hFs j i) (fun _ => hg.eval_piLp i) (tendsto_eLpNorm_source_average_sub p.dual (hF.eval_piLp i) hs hst)
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) using 1
    simp
  have he (y : Space n × ℝ) : (∑ i, A y (G y) i*testSpatialGradient η y i) =
      inner ℝ (A y (G y)) (testSpatialGradient η y) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply,conj_trivial]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have htr (j : ℕ) := cutoff_spatial_pairing_transport D a b η (fun _ => 1) (fun _ => 0) (F j) hsη
  simp only [smul_zero,zero_add,one_smul] at htr
  refine ⟨fun j => (htr j).1.mp (integrable_finsetSum _ (fun i _ => hsi j i)),
    (integrable_finsetSum _ (fun i _ => hi i)).congr (Eventually.of_forall he),?_⟩
  have hseq (j : ℕ) : (∑ i, ∫ y, F j i y*testSpatialGradient η y i ∂μ) =
      ∫ y, ∑ i, F j i y*testSpatialGradient η y i ∂(volume.restrict D).prod volume := by
    rw [(htr j).2]
    exact (integral_finsetSum _ (fun i _ => hsi j i)).symm
  have hlim : (∑ i, ∫ y, A y (G y) i*testSpatialGradient η y i ∂μ) =
      ∫ y, inner ℝ (A y (G y)) (testSpatialGradient η y) ∂μ := by
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    exact integral_congr_ae (Eventually.of_forall he)
  simpa only [hseq,hlim] using tendsto_finsetSum Finset.univ (fun i _ => ht i)

/-- Remove the time averaging with the cap height held fixed. -/
private theorem paired_max_fixed_cap_distribution {n : ℕ} {p : Exponent}
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) {u v : Space n × ℝ → ℝ} {Gu Gv : Space n × ℝ → HilbertVec n}
    (Hu : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a b) u Gu) (Hv : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a b) v Gv)
    (hu : HasEnergyOn p D a b u Gu) (hv : HasEnergyOn p D a b v Gv)
    (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hcb : c < b)
    (η : Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ spaceTimeCylinder D a c) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    let W := fun y => cappedPositivePart ε (0-(v y-u y))
    let H := fun y => if -ε < v y-u y ∧ v y-u y < 0 then -(Gv y-Gu y) else 0
    let g := fun y => η y • H y+W y • testSpatialGradient η y
    Integrable (fun y => cappedPositiveEnergy ε (0-(v y-u y))*testTimeDerivative η y)
      (cylinderMeasure D a b) ∧
    Integrable (fun y => inner ℝ (A y (Gu y)) (g y)) (cylinderMeasure D a b) ∧
    Integrable (fun y => inner ℝ (A y (Gv y)) (g y)) (cylinderMeasure D a b) ∧
    Integrable (fun y => inner ℝ (A y (Gv y)) (testSpatialGradient η y)) (cylinderMeasure D a b) ∧
    -(∫ y, v y*testTimeDerivative η y ∂cylinderMeasure D a b)-
      ε⁻¹*(∫ y, cappedPositiveEnergy ε (0-(v y-u y))*testTimeDerivative η y ∂cylinderMeasure D a b)+
      (∫ y, inner ℝ (A y (Gv y)) (testSpatialGradient η y) ∂cylinderMeasure D a b)+
      ε⁻¹*((∫ y, inner ℝ (A y (Gu y)) (g y) ∂cylinderMeasure D a b)-
        (∫ y, inner ℝ (A y (Gv y)) (g y) ∂cylinderMeasure D a b)) ≤ 0 := by
  dsimp only
  let s : ℕ → ℝ := fun j => (((j+1:ℕ):ℝ))⁻¹
  have hs (j : ℕ) : 0 < s j := inv_pos.mpr (by positivity)
  have hst : Tendsto s atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hsηb : tsupport η ⊆ spaceTimeCylinder D a b := by
    intro y hy
    obtain ⟨hyD,hya,hyc⟩ := hsη hy
    exact ⟨hyD,hya,hyc.trans hcb⟩
  have hw := hasEnergyOn_sub hD hb hv hu
  obtain ⟨hcu,hcu₀,hcut⟩ := cross_capped_spatial_flux_limit (ν := ν) (Λ := Λ) A hD hb hu hw 0 ε hε η hη hcη hsηb s hs hst
  obtain ⟨hcv,hcv₀,hcvt⟩ := cross_capped_spatial_flux_limit (ν := ν) (Λ := Λ) A hD hb hv hw 0 ε hε η hη hcη hsηb s hs hst
  obtain ⟨hsv,hsv₀,hsvt⟩ := source_spatial_flux_limit (ν := ν) (Λ := Λ) A hv η hη hcη hsηb s hs hst
  obtain ⟨hti,htt⟩ := paired_max_time_limit hD hb hab hu hv ε hε η hη hcη hsηb s hs hst
  have hEi := (capped_difference_time_limit hb hab hw 0 ε hε.le η hη hcη hsηb s hs hst).2.1
  have htime := cutoff_scalar_pairing_transport D a b (testTimeDerivative η) v
    ((tsupport_fderiv_apply_subset (f := η) ℝ (0,1)).trans hsηb)
  have htimeeq : (∫ y, AveragedResidual.sourceTimeExtension a b v y*testTimeDerivative η y
      ∂(volume.restrict D).prod volume) = ∫ y, v y*testTimeDerivative η y ∂cylinderMeasure D a b := by
    rw [← htime.2]
    apply integral_congr_ae
    filter_upwards with y
    by_cases ht : y.2 ∈ Ioo a b
    · rw [AveragedResidual.sourceTimeExtension,indicator_of_mem (show y ∈ (univ : Set (Space n)) ×ˢ Ioo a b from ⟨mem_univ _,ht⟩)]
    · have hηz : testTimeDerivative η y = 0 := image_eq_zero_of_notMem_tsupport
        (fun hy => ht (((tsupport_fderiv_apply_subset (f := η) ℝ (0,1)).trans hsηb hy).2))
      rw [hηz,mul_zero,mul_zero]
  rw [htimeeq] at htt
  refine ⟨hEi,by simpa only [sub_zero,zero_sub] using hcu₀,
    by simpa only [sub_zero,zero_sub] using hcv₀,hsv₀,?_⟩
  simp only [show (0:ℝ)-ε = -ε from zero_sub ε] at hcu hcv hcut hcvt
  have htotal := (htt.add hsvt).add ((hcut.sub hcvt).const_mul ε⁻¹)
  apply le_of_tendsto htotal
  filter_upwards [hst.eventually (gt_mem_nhds (sub_pos.mpr hcb))] with j hj
  have hsηj : tsupport η ⊆ spaceTimeCylinder D a (b-s j) := by
    intro y hy
    obtain ⟨hyD,hya,hyc⟩ := hsη hy
    exact ⟨hyD,hya,by linarith only [hyc,hj]⟩
  obtain ⟨h₁,h₂⟩ := paired_forward_max_tests (ν := ν) (Λ := Λ) A hD hb Hu Hv hu hv (hs j) hε η hη hcη hsηj hη01
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let d := Renormalized.averagedValue (s j) a b (fun z => v z-u z)
  let H := fun y => if -ε < d y ∧ d y < 0 then
    -Renormalized.averagedGradient (s j) a b (fun z => Gv z-Gu z) y else 0
  let W := fun y => cappedPositivePart ε (0-d y)
  let θ := fun y => ε⁻¹*W y
  let B := testSpatialGradient η
  let Fu := fun (i : Fin n) (y : Space n × ℝ) => Analysis.Internal.movingTimeAverage (s j)
    (fun t => AveragedResidual.sourceTimeExtension a b (fun z => A z (Gu z) i) (y.1,t)) y.2
  let Fv := fun (i : Fin n) (y : Space n × ℝ) => Analysis.Internal.movingTimeAverage (s j)
    (fun t => AveragedResidual.sourceTimeExtension a b (fun z => A z (Gv z) i) (y.1,t)) y.2
  let Qu := AveragedResidual.forwardDifferenceQuotient (s j) (AveragedResidual.sourceTimeExtension a b u)
  let Qv := AveragedResidual.forwardDifferenceQuotient (s j) (AveragedResidual.sourceTimeExtension a b v)
  let S₁ := fun y => ∑ i, Fu i y*(η y • (ε⁻¹ • H y)+θ y • B y) i
  let S₂ := fun y => ∑ i, Fv i y*(η y • (-(ε⁻¹ • H y))+(1-θ y) • B y) i
  let T := fun y => Qu y*(η y*θ y)+Qv y*(η y*(1-θ y))
  let C₁ := fun y => ∑ i, Fu i y*(η y • H y+W y • B y) i
  let C₂ := fun y => ∑ i, Fv i y*(η y • H y+W y • B y) i
  let V := fun y => ∑ i, Fv i y*B y i
  have he (y : Space n × ℝ) :
      (Qu y*(η y*θ y)+S₁ y)+(Qv y*(η y*(1-θ y))+S₂ y) =
      T y+V y+ε⁻¹*(C₁ y-C₂ y) := by
    dsimp only [S₁,S₂,T,V,C₁,C₂]
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    have heS : (∑ i, Fu i y*(η y • (ε⁻¹ • H y)+θ y • B y) i)+
        (∑ i, Fv i y*(η y • (-(ε⁻¹ • H y))+(1-θ y) • B y) i) =
        (∑ i, Fv i y*B y i)+(∑ i, ε⁻¹*(Fu i y*(η y • H y+W y • B y) i-
          Fv i y*(η y • H y+W y • B y) i)) := by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul,θ]
      ring
    linarith only [heS]
  have hi₁ : Integrable (fun y => Qu y*(η y*θ y)+S₁ y) μ :=
    h₁.1.add (integrable_finsetSum _ (fun i _ => h₁.2.1 i))
  have hi₂ : Integrable (fun y => Qv y*(η y*(1-θ y))+S₂ y) μ :=
    h₂.1.add (integrable_finsetSum _ (fun i _ => h₂.2.1 i))
  have hi := add_le_add h₁.2.2 h₂.2.2
  change (∫ y, Qu y*(η y*θ y)+S₁ y ∂μ)+(∫ y, Qv y*(η y*(1-θ y))+S₂ y ∂μ) ≤ 0+0 at hi
  have hTi : Integrable T μ := hti j
  have hVi : Integrable V μ := hsv j
  have hCi₁ : Integrable C₁ μ := hcu j
  have hCi₂ : Integrable C₂ μ := hcv j
  rw [← integral_add hi₁ hi₂,integral_congr_ae (Eventually.of_forall he),
    integral_add (f := fun y => T y+V y) (g := fun y => ε⁻¹*(C₁ y-C₂ y))
      (hTi.add hVi) ((hCi₁.sub hCi₂).const_mul ε⁻¹),
    integral_add hTi hVi,integral_const_mul,
    integral_sub (f := C₁) (g := C₂) hCi₁ hCi₂] at hi
  simpa only [T,V,C₁,C₂,μ,Qu,Qv,Fu,Fv,H,W,θ,B,d,zero_add,zero_sub] using hi

/-- The cross term of the two capped tests has the sign given by monotonicity. -/
private theorem paired_max_cap_flux_favourable {n : ℕ} (A : HilbertVec n → HilbertVec n)
    {ε : ℝ} (hε : 0 < ε) (r η : ℝ) (hη : 0 ≤ η) (Gu Gv B : HilbertVec n) (hmono : 0 ≤ inner ℝ (A Gu - A Gv) (Gu - Gv)) :
    let W := cappedPositivePart ε (0-r)
    let H := if -ε < r ∧ r < 0 then -(Gv-Gu) else 0
    inner ℝ ((ε⁻¹*W) • A Gu+(1-ε⁻¹*W) • A Gv) B ≤
      inner ℝ (A Gv) B+
        ε⁻¹*(inner ℝ (A Gu) (η • H+W • B)-inner ℝ (A Gv) (η • H+W • B)) := by
  dsimp only
  by_cases hr : -ε < r ∧ r < 0
  · rw [if_pos hr,neg_sub]
    have hm := mul_nonneg (mul_nonneg hη (inv_pos.mpr hε).le) hmono
    simp only [inner_add_left,inner_smul_left,inner_add_right,inner_smul_right,
      inner_sub_right,inner_sub_left,conj_trivial] at *
    nlinarith only [hm]
  · rw [if_neg hr,smul_zero,zero_add]
    simp only [inner_add_left,inner_smul_left,inner_smul_right,conj_trivial]
    exact le_of_eq (by ring)

/-- Discard the nonnegative cross term at the fixed cap height. -/
private theorem paired_max_fixed_epsilon_distribution {n : ℕ} {p : Exponent}
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) {u v : Space n × ℝ → ℝ} {Gu Gv : Space n × ℝ → HilbertVec n}
    (Hu : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a b) u Gu) (Hv : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a b) v Gv)
    (hu : HasEnergyOn p D a b u Gu) (hv : HasEnergyOn p D a b v Gv)
    (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hcb : c < b)
    (η : Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ spaceTimeCylinder D a c) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    let J := fun y => v y+ε⁻¹*cappedPositiveEnergy ε (u y-v y)
    let θ := fun y => ε⁻¹*cappedPositivePart ε (u y-v y)
    let F := fun y => inner ℝ (θ y • A y (Gu y)+(1-θ y) • A y (Gv y)) (testSpatialGradient η y)
    Integrable (fun y => J y*testTimeDerivative η y) (cylinderMeasure D a b) ∧
    Integrable F (cylinderMeasure D a b) ∧
    (∫ y, -(J y*testTimeDerivative η y)+F y ∂cylinderMeasure D a b) ≤ 0 := by
  dsimp only
  let μ := cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let θ := fun y => ε⁻¹*cappedPositivePart ε (u y-v y)
  let F := fun y => inner ℝ (θ y • A y (Gu y)+(1-θ y) • A y (Gv y)) (testSpatialGradient η y)
  let g := fun y => η y • (if -ε < v y-u y ∧ v y-u y < 0 then -(Gv y-Gu y) else 0)+
    cappedPositivePart ε (u y-v y) • testSpatialGradient η y
  let Cu := fun y => inner ℝ (A y (Gu y)) (g y)
  let Cv := fun y => inner ℝ (A y (Gv y)) (g y)
  let V := fun y => inner ℝ (A y (Gv y)) (testSpatialGradient η y)
  have hneg (y : Space n × ℝ) : 0-(v y-u y) = u y-v y := by ring
  obtain ⟨hEi,hCu,hCv,hV,hres⟩ := paired_max_fixed_cap_distribution (ν := ν) (Λ := Λ) A hD hb hab Hu Hv hu hv ε hε c hcb η hη hcη hsη hη01
  simp only [hneg] at hEi hCu hCv hres
  have hdt : MemLp (testTimeDerivative η) p.dual.q μ :=
    ((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcη.fderiv_apply ℝ (0,1))
  have hB : MemLp (testSpatialGradient η) p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    exact ((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcη.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i,0))
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hvdt : Integrable (fun y => v y*testTimeDerivative η y) μ := hv.value_memLp.integrable_mul hdt
  have hU : Integrable (fun y => inner ℝ (A y (Gu y)) (testSpatialGradient η y)) μ :=
    integrable_flux_pair (ν := ν) (Λ := Λ) A hu.gradient_memLp hB
  have hθ : MemLp θ ∞ μ := by
    apply memLp_top_of_bound
      (((cappedPositivePart_lipschitz ε).continuous.comp_aestronglyMeasurable
        (hu.value_memLp.aestronglyMeasurable.sub hv.value_memLp.aestronglyMeasurable)).const_mul ε⁻¹) 1
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (normalized_cap_bounds hε _).1]
    exact (normalized_cap_bounds hε _).2
  have hcom : MemLp (fun y => 1-θ y) ∞ μ := by
    apply memLp_top_of_bound (aestronglyMeasurable_const.sub hθ.aestronglyMeasurable) 1
    filter_upwards with y
    change ‖1-ε⁻¹*cappedPositivePart ε (u y-v y)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (normalized_cap_bounds hε _).2)]
    exact sub_le_self 1 (normalized_cap_bounds hε _).1
  have hFi : Integrable F μ := by
    apply ((hU.mul_of_top_right hθ).add (hV.mul_of_top_right hcom)).congr
    filter_upwards with y
    change θ y*inner ℝ (A y (Gu y)) (testSpatialGradient η y)+
      (1-θ y)*inner ℝ (A y (Gv y)) (testSpatialGradient η y) = F y
    dsimp only [F]
    simp only [inner_add_left,inner_smul_left,conj_trivial]
  have hJ : Integrable (fun y => (v y+ε⁻¹*cappedPositiveEnergy ε (u y-v y))*testTimeDerivative η y) μ := by
    apply (hvdt.add (hEi.const_mul ε⁻¹)).congr
    filter_upwards with y
    change v y*testTimeDerivative η y+ε⁻¹*(cappedPositiveEnergy ε (u y-v y)*testTimeDerivative η y) = _
    ring
  have hflux : (∫ y, F y ∂μ) ≤ (∫ y, V y ∂μ)+ε⁻¹*((∫ y, Cu y ∂μ)-(∫ y, Cv y ∂μ)) := by
    rw [← integral_sub hCu hCv,← integral_const_mul,
      ← integral_add (f := V) (g := fun y => ε⁻¹*(Cu y-Cv y)) hV ((hCu.sub hCv).const_mul ε⁻¹)]
    apply integral_mono_ae hFi (hV.add ((hCu.sub hCv).const_mul ε⁻¹))
    have hmono : ∀ᵐ y ∂μ, ∀ ξ ζ, 0 ≤ inner ℝ (A y ξ - A y ζ) (ξ - ζ) := by
      have hμ : μ ≤ volume := by
        rw [show μ = volume.restrict (spaceTimeCylinder D a b) by
          simp only [μ, cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]; rfl]
        exact Measure.restrict_le_self
      filter_upwards [ae_mono hμ (IsPStructure.strictMono (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))]
        with y hy ξ ζ
      rcases eq_or_ne ξ ζ with h | h
      · simp [h]
      · exact (hy ξ ζ h).le
    filter_upwards [hmono] with y hy
    change F y ≤ V y+ε⁻¹*(Cu y-Cv y)
    dsimp only [F,θ,V,Cu,Cv,g]
    simpa only [hneg] using paired_max_cap_flux_favourable (A y) hε (v y-u y) (η y) (hη01 y).1 (Gu y) (Gv y) (testSpatialGradient η y) (hy _ _)
  have hJeq : (∫ y, (v y+ε⁻¹*cappedPositiveEnergy ε (u y-v y))*testTimeDerivative η y ∂μ) =
      (∫ y, v y*testTimeDerivative η y ∂μ)+ε⁻¹*(∫ y, cappedPositiveEnergy ε (u y-v y)*testTimeDerivative η y ∂μ) := by
    calc
      _ = ∫ y, v y*testTimeDerivative η y+ε⁻¹*(cappedPositiveEnergy ε (u y-v y)*testTimeDerivative η y) ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ = _ := by rw [integral_add hvdt (hEi.const_mul ε⁻¹),integral_const_mul]
  refine ⟨hJ,hFi,?_⟩
  change (∫ y, -((v y+ε⁻¹*cappedPositiveEnergy ε (u y-v y))*testTimeDerivative η y)+F y ∂μ) ≤ 0
  rw [integral_add (f := fun y => -((v y+ε⁻¹*cappedPositiveEnergy ε (u y-v y))*testTimeDerivative η y))
    (g := F) hJ.neg hFi,integral_neg,hJeq]
  change -(∫ y, v y*testTimeDerivative η y ∂μ)-ε⁻¹*(∫ y, cappedPositiveEnergy ε (u y-v y)*testTimeDerivative η y ∂μ)+
    (∫ y, V y ∂μ)+ε⁻¹*((∫ y, Cu y ∂μ)-(∫ y, Cv y ∂μ)) ≤ 0 at hres
  linarith only [hres,hflux]

/-- Send the cap height to zero using the two original branch fluxes. -/
private theorem paired_max_distribution {n : ℕ} {p : Exponent}
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) {u v : Space n × ℝ → ℝ} {Gu Gv : Space n × ℝ → HilbertVec n}
    (Hu : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a b) u Gu) (Hv : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a b) v Gv)
    (hu : HasEnergyOn p D a b u Gu) (hv : HasEnergyOn p D a b v Gv)
    (c : ℝ) (hcb : c < b) (η : Space n × ℝ → ℝ)
    (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ spaceTimeCylinder D a c) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    Integrable (Coefficient.weakIntegrand A (fun y => max (u y) (v y))
      (fun y => if v y < u y then Gu y else Gv y) η) (cylinderMeasure D a b) ∧
    (∫ y, Coefficient.weakIntegrand A (fun y => max (u y) (v y))
      (fun y => if v y < u y then Gu y else Gv y) η y ∂cylinderMeasure D a b) ≤ 0 := by
  let μ := cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let ε : ℕ → ℝ := fun j => (((j+1:ℕ):ℝ))⁻¹
  have hε (j : ℕ) : 0 < ε j := inv_pos.mpr (by positivity)
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let θ := fun j y => (ε j)⁻¹*cappedPositivePart (ε j) (u y-v y)
  let J := fun j y => v y+(ε j)⁻¹*cappedPositiveEnergy (ε j) (u y-v y)
  let F := fun j y => inner ℝ (θ j y • A y (Gu y)+(1-θ j y) • A y (Gv y)) (testSpatialGradient η y)
  let L := fun j y => -(J j y*testTimeDerivative η y)+F j y
  have hdata (j : ℕ) := paired_max_fixed_epsilon_distribution (ν := ν) (Λ := Λ) A hD hb hab Hu Hv hu hv (ε j) (hε j) c hcb η hη hcη hsη hη01
  have hi (j : ℕ) : Integrable (L j) μ := (hdata j).1.neg.add (hdata j).2.1
  have hdη : MemLp (testTimeDerivative η) p.dual.q μ :=
    ((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcη.fderiv_apply ℝ (0,1))
  have hB : MemLp (testSpatialGradient η) p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    exact ((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcη.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i,0))
  let Pu := fun y => inner ℝ (A y (Gu y)) (testSpatialGradient η y)
  let Pv := fun y => inner ℝ (A y (Gv y)) (testSpatialGradient η y)
  have hPu : Integrable Pu μ := integrable_flux_pair (ν := ν) (Λ := Λ) A hu.gradient_memLp hB
  have hPv : Integrable Pv μ := integrable_flux_pair (ν := ν) (Λ := Λ) A hv.gradient_memLp hB
  let bound := fun y => (‖v y‖+‖u y-v y‖)*‖testTimeDerivative η y‖+‖Pu y‖+‖Pv y‖
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hbi : Integrable bound μ :=
    (((hv.value_memLp.norm.add (hu.value_memLp.sub hv.value_memLp).norm).integrable_mul hdη.norm).add hPu.norm).add hPv.norm
  have hbL (j : ℕ) : ∀ᵐ y ∂μ, ‖L j y‖ ≤ bound y := by
    filter_upwards with y
    calc
      _ ≤ ‖-(J j y*testTimeDerivative η y)‖+‖F j y‖ := norm_add_le _ _
      _ ≤ (‖v y‖+‖u y-v y‖)*‖testTimeDerivative η y‖+(‖Pu y‖+‖Pv y‖) := by
        rw [norm_neg,norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (Wiener.LocalEnergy.Weak.convex_max_primitive_norm_bound (hε j) _ _) (norm_nonneg _))
          (Wiener.LocalEnergy.Weak.convex_max_flux_norm_bound (hε j) _ _ _ _)
      _ = _ := by dsimp only [bound]; ring
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun j => L j y) atTop
      (𝓝 (Coefficient.weakIntegrand A (fun y => max (u y) (v y))
        (fun y => if v y < u y then Gu y else Gv y) η y)) := by
    filter_upwards with y
    have he : v y+max (u y-v y) 0 = max (u y) (v y) := by
      by_cases h : v y ≤ u y
      · rw [max_eq_left (sub_nonneg.mpr h),max_eq_left h]; ring
      · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),max_eq_right (le_of_not_ge h),add_zero]
    have hJ : Tendsto (fun j => J j y) atTop (𝓝 (max (u y) (v y))) := by
      simpa only [he] using (Wiener.LocalEnergy.Weak.normalized_max_primitive_tendsto (u y-v y) ε hε ht).const_add (v y)
    have hθ := Wiener.LocalEnergy.Weak.normalized_cap_tendsto (u y-v y) ε hε ht
    have hF := (hθ.mul_const (Pu y)).add (((show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub hθ).mul_const (Pv y))
    have hFeq (j : ℕ) : F j y = θ j y*Pu y+(1-θ j y)*Pv y := by
      dsimp only [F,Pu,Pv]
      simp only [inner_add_left,inner_smul_left,conj_trivial]
    change Tendsto (fun j => θ j y*Pu y+(1-θ j y)*Pv y) atTop
      (𝓝 ((if 0 < u y-v y then 1 else 0)*Pu y+(1-(if 0 < u y-v y then 1 else 0))*Pv y)) at hF
    simp only [← hFeq] at hF
    have hFt : Tendsto (fun j => F j y) atTop
        (𝓝 (inner ℝ (A y (if v y < u y then Gu y else Gv y)) (testSpatialGradient η y))) := by
      by_cases hy : v y < u y
      · simpa [sub_pos,hy,Pu] using hF
      · simpa [sub_pos,hy,Pv] using hF
    have htotal := (hJ.mul_const (testTimeDerivative η y)).neg.add hFt
    simpa only [L,weakIntegrand,neg_mul] using htotal
  have htL := tendsto_integral_of_dominated_convergence bound (fun j => (hi j).1) hbi hbL hlim
  refine ⟨?_,le_of_tendsto htL (Eventually.of_forall fun j => (hdata j).2.2)⟩
  have hm := Wiener.LocalEnergy.Weak.hasEnergyOn_max hD hb hu hv
  exact (hm.value_memLp.neg.integrable_mul hdη).add (integrable_flux_pair (ν := ν) (Λ := Λ) A hm.gradient_memLp hB)

/-- The same-field test pairing is homogeneous under real scaling of the test. -/
private theorem maximum_weak_integrand_const_smul {n : ℕ} (A : StructureOperator n)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (c : ℝ) :
    weakIntegrand A u G (c • φ) = c • weakIntegrand A u G φ := by
  funext z
  have hd := fderiv_const_smul (hφ.differentiable (by simp)).differentiableAt c (x := z)
  have ht : testTimeDerivative (c • φ) z = c * testTimeDerivative φ z := by
    unfold testTimeDerivative
    rw [hd]
    rfl
  have hg : testSpatialGradient (c • φ) z = c • testSpatialGradient φ z := by
    apply PiLp.ext
    intro i
    change fderiv ℝ (c • φ) z (FunctionSpaces.Internal.basisVec i, 0) = _
    rw [hd]
    rfl
  simp only [weakIntegrand, ht, hg, inner_smul_right, Pi.smul_apply, smul_eq_mul]
  ring

/-- Normalize a smooth test and apply the maximum inequality on the cylinder. -/
private theorem paired_max_smooth_test {n : ℕ} {p : Exponent}
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) {u v : Space n × ℝ → ℝ} {Gu Gv : Space n × ℝ → HilbertVec n}
    (Hu : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a b) u Gu) (Hv : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a b) v Gv)
    (hu : HasEnergyOn p D a b u Gu) (hv : HasEnergyOn p D a b v Gv)
    (φ : PParabolic.Analysis.smoothTestSubmodule (spaceTimeCylinder D a b)) (hφ : ∀ y, 0 ≤ φ.val y) :
    (∫ y, Coefficient.weakIntegrand A (fun y => max (u y) (v y))
      (fun y => if v y < u y then Gu y else Gv y) φ.val y ∂cylinderMeasure D a b) ≤ 0 := by
  have hφ1 : ContDiff ℝ 1 φ.val := φ.property.1.of_le (by simp)
  obtain ⟨V,_,_,hVD,α,c,hα,_,hcb,hs⟩ :=
    exists_enclosing_subcylinder hD hab φ.property.2.1 φ.property.2.2
  obtain ⟨B,hB⟩ := φ.property.1.continuous.norm.bddAbove_range_of_hasCompactSupport
    φ.property.2.1.norm
  have hB0 : 0 ≤ B := (norm_nonneg (φ.val 0)).trans (hB (mem_range_self 0))
  have hN : 0 < B+1 := by linarith only [hB0]
  let η : Space n × ℝ → ℝ := (B+1)⁻¹ • φ.val
  have hη : ContDiff ℝ 1 η := by
    simpa only [η,Pi.smul_def] using hφ1.const_smul ((B+1)⁻¹)
  have hcη : HasCompactSupport η := φ.property.2.1.smul_left
  have hsηφ : tsupport η ⊆ tsupport φ.val :=
    tsupport_smul_subset_right (fun _ => (B+1)⁻¹) φ.val
  have hsη : tsupport η ⊆ spaceTimeCylinder D a c := by
    intro y hy
    have hh := hs (hsηφ hy)
    exact ⟨hVD (subset_closure hh.1),hα.trans hh.2.1,hh.2.2⟩
  have hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1 := by
    intro y
    change 0 ≤ (B+1)⁻¹*φ.val y ∧ (B+1)⁻¹*φ.val y ≤ 1
    refine ⟨mul_nonneg (inv_pos.mpr hN).le (hφ y),?_⟩
    have hy : φ.val y ≤ B+1 := (show φ.val y ≤ ‖φ.val y‖ by rw [Real.norm_eq_abs]; exact le_abs_self _).trans
      ((hB (mem_range_self y)).trans (by linarith))
    simpa only [inv_mul_cancel₀ hN.ne'] using mul_le_mul_of_nonneg_left hy (inv_pos.mpr hN).le
  have hpos := (paired_max_distribution (ν := ν) (Λ := Λ) A hD hb hab Hu Hv hu hv c hcb η hη hcη hsη hη01).2
  change (∫ y, Coefficient.weakIntegrand A (fun y => max (u y) (v y))
    (fun y => if v y < u y then Gu y else Gv y) ((B+1)⁻¹ • φ.val) y ∂cylinderMeasure D a b) ≤ 0 at hpos
  rw [maximum_weak_integrand_const_smul A _ _ hφ1] at hpos
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul] at hpos
  exact nonpos_of_mul_nonpos_right hpos (inv_pos.mpr hN)

end Maximum


section MaximumAssembly

open _root_.PParabolic.Equation.LocalEnergy.Weak (HasEnergyOn)
open _root_.PParabolic.Equation.Internal.LocalEnergy.Weak (exists_point_interior_cylinder
  exists_joint_finite_smooth_partition)
open _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)

/-- The same-field pairing is additive over a finite smooth partition. -/
private theorem weak_integrand_sum_test {n : ℕ} {ι : Type*} [Fintype ι]
    {A : StructureOperator n} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (ψ : ι → Space n × ℝ → ℝ) (hψ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i)) :
    weakIntegrand A u G (∑ i, ψ i) = ∑ i, weakIntegrand A u G (ψ i) := by
  classical
  have h (s : Finset ι) :
      weakIntegrand A u G (∑ i ∈ s, ψ i) = ∑ i ∈ s, weakIntegrand A u G (ψ i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      funext z
      exact PParabolic.Coefficient.weakIntegrand_eq_zero_of_notMem_tsupport (by simp)
    | insert i s hi ih =>
      have hs : ContDiff ℝ (⊤ : ℕ∞) (∑ j ∈ s, ψ j) := by
        have heq : (∑ j ∈ s, ψ j) = fun z => ∑ j ∈ s, ψ j z := by
          funext z
          exact Finset.sum_apply z s ψ
        rw [heq]
        exact ContDiff.sum (s := s) fun j _ => hψ j
      rw [Finset.sum_insert hi, Finset.sum_insert hi, weakIntegrand_add_test (hψ i) hs, ih]
  exact h Finset.univ

/-- Assemble the sign for a fixed pair from open neighborhoods of each point. -/
private theorem weak_sign_of_open_cover {n : ℕ} {p : Exponent}
    {A : StructureOperator n} {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n} (hd : WeakData p A U u G 0)
    {ι : Type*} (V : ι → Set (Space n × ℝ)) (hopen : ∀ i, IsOpen (V i))
    (hsub : ∀ i, V i ⊆ U) (hcover : U ⊆ ⋃ i, V i)
    (hlocal : ∀ i (φ : Analysis.smoothTestSubmodule (V i)), (∀ z, 0 ≤ φ.val z) →
      (∫ z in V i, weakIntegrand A u G φ.val z) ≤ 0) :
    PParabolic.Coefficient.IsWeakSubsolutionWith p A U u G := by
  classical
  refine ⟨hd, ?_⟩
  intro φ hφ
  obtain ⟨s, hs⟩ := φ.property.2.1.elim_finite_subcover V hopen (φ.property.2.2.trans hcover)
  obtain ⟨R, _, hR⟩ := φ.property.2.1.isBounded.exists_pos_norm_lt
  let I := {i : ι // i ∈ s}
  let W (i : I) := V i.val ∩ Metric.ball 0 R
  have hcW : tsupport φ.val ⊆ ⋃ i : I, W i := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi, by
      rw [Metric.mem_ball, dist_zero_right]
      exact hR z hz⟩
  obtain ⟨χ, hχ, hcχ, hsχ, hχ0, hχ1⟩ :=
    exists_joint_finite_smooth_partition φ.property.2.1 W
      (fun i => (hopen i.val).inter Metric.isOpen_ball)
      (fun _ => Metric.isBounded_ball.subset inter_subset_right) hcW
  let ψ : I → Space n × ℝ → ℝ := fun i z => χ i z * φ.val z
  have hψ (i : I) : ContDiff ℝ (⊤ : ℕ∞) (ψ i) := (hχ i).mul φ.property.1
  have hsum : (∑ i, ψ i) = φ.val := by
    funext z
    simp only [Finset.sum_apply, ψ, ← Finset.sum_mul]
    by_cases hz : z ∈ tsupport φ.val
    · rw [hχ1 z hz, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  let Φ (i : I) : Analysis.smoothTestSubmodule (V i.val) :=
    ⟨ψ i, hψ i, (hcχ i).mul_right, tsupport_mul_subset_left.trans ((hsχ i).trans inter_subset_left)⟩
  have htest (i : I) : (∫ z in U, weakIntegrand A u G (ψ i) z) ≤ 0 :=
    integral_weakIntegrand_of_subset (hsub i.val) (Φ i) ▸
      hlocal i.val (Φ i) (fun z => mul_nonneg (hχ0 i z) (hφ z))
  have hint (i : I) : Integrable (weakIntegrand A u G (ψ i)) (volume.restrict U) :=
    hd.integrableTests (smoothTestOfSubset (hsub i.val) (Φ i))
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  change (∫ z in U, weakIntegrand A u G φ.val z) ≤ 0
  rw [← hsum, weak_integrand_sum_test ψ hψ]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  exact Finset.sum_nonpos (fun i _ => htest i)

/-- Assemble the weak subsolution inequality for a fixed pair from an open cover. -/
theorem _root_.PParabolic.Coefficient.Internal.weakSign_of_open_cover {n : ℕ} {p : Exponent}
    {A : StructureOperator n} {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n} (hd : WeakData p A U u G 0)
    {ι : Type*} (V : ι → Set (Space n × ℝ)) (hopen : ∀ i, IsOpen (V i))
    (hsub : ∀ i, V i ⊆ U) (hcover : U ⊆ ⋃ i, V i)
    (hlocal : ∀ i (φ : Analysis.smoothTestSubmodule (V i)), (∀ z, 0 ≤ φ.val z) →
      (∫ z in V i, weakIntegrand A u G φ.val z) ≤ 0) :
    PParabolic.Coefficient.IsWeakSubsolutionWith p A U u G :=
  weak_sign_of_open_cover hd V hopen hsub hcover hlocal

/-- Localize the two-function inequality with the literal branch gradient. -/
private theorem weak_subsolution_with_max {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} {u v : Space n × ℝ → ℝ} {Gu Gv : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.Coefficient.IsWeakSubsolutionWith p A U u Gu)
    (hv : PParabolic.Coefficient.IsWeakSubsolutionWith p A U v Gv) :
    PParabolic.Coefficient.IsWeakSubsolutionWith p A U (fun z => max (u z) (v z))
      (fun z => if v z < u z then Gu z else Gv z) := by
  classical
  let G := fun z => if v z < u z then Gu z else Gv z
  let w := fun z => max (u z) (v z)
  have Eu := hu.1.rawEnergy
  have Ev := hv.1.rawEnergy
  have hm : NullMeasurableSet {z | v z < u z} (volume.restrict U) :=
    nullMeasurableSet_lt Ev.1.aemeasurable Eu.1.aemeasurable
  have hGm : AEStronglyMeasurable G (volume.restrict U) := by
    apply (Ev.2.1.add ((Eu.2.1.sub Ev.2.1).indicator₀ hm)).congr
    filter_upwards with z
    change Gv z + ({z | v z < u z}.indicator (Gu - Gv)) z = _
    by_cases hz : v z < u z
    · rw [Set.indicator_of_mem (s := {z | v z < u z}) hz]
      change Gv z + (Gu z - Gv z) = if v z < u z then Gu z else Gv z
      rw [if_pos hz]
      abel
    · rw [Set.indicator_of_notMem (s := {z | v z < u z}) hz, add_zero]
      exact (if_neg hz).symm
  have hw : HasEnergyOnOpen p U w G := by
    refine ⟨continuous_max.comp_aestronglyMeasurable (Eu.1.prodMk Ev.1), hGm, ?_⟩
    intro D hD hc a b hab hQ
    exact Wiener.LocalEnergy.Weak.hasEnergyOn_max hD (hc.isBounded.subset subset_closure)
      (Eu.2.2 D hD hc a b hab hQ) (Ev.2.2 D hD hc a b hab hQ)
  have hd : WeakData p A U w G 0 := WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hu.1.isOpen hw MemLp.zero
  choose D a b hD hc hab hQ hmem using exists_point_interior_cylinder hu.1.isOpen
  let V (z : U) := spaceTimeCylinder (D z) (a z) (b z)
  have hopen (z : U) : IsOpen (V z) := (hD z).prod isOpen_Ioo
  have hsub (z : U) : V z ⊆ U :=
    (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans (hQ z)
  refine weak_sign_of_open_cover hd V hopen hsub (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hmem _⟩) ?_
  intro j φ hφ
  rw [← cylinder_measure_eq_restrict]
  exact paired_max_smooth_test (ν := ν) (Λ := Λ) A (hD j) ((hc j).isBounded.subset subset_closure) (hab j)
    (hu.restrict (hopen j) (hsub j)) (hv.restrict (hopen j) (hsub j))
    (Eu.2.2 (D j) (hD j) (hc j) (a j) (b j) (hab j) (hQ j))
    (Ev.2.2 (D j) (hD j) (hc j) (a j) (b j) (hab j) (hQ j)) φ hφ

/-- Take the maximum of two same-field weak subsolutions with the branch gradient. -/
theorem _root_.PParabolic.Coefficient.Internal.weakSubsolutionWith_max
    {n : ℕ} {p : Exponent} {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} {u v : Space n × ℝ → ℝ} {Gu Gv : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.Coefficient.IsWeakSubsolutionWith p A U u Gu)
    (hv : PParabolic.Coefficient.IsWeakSubsolutionWith p A U v Gv) :
    PParabolic.Coefficient.IsWeakSubsolutionWith p A U (fun z => max (u z) (v z))
      (fun z => if v z < u z then Gu z else Gv z) :=
  weak_subsolution_with_max (ν := ν) (Λ := Λ) hu hv

set_option linter.unusedVariables false in
/-- In dimension at least two in the Wiener exponent range, the maximum of a nonempty finite family
of continuous weak subsolutions for the same structural field is a continuous weak subsolution. -/
theorem _root_.PParabolic.Coefficient.Internal.finite_weak_subsolution_maxima
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (v : ℕ → Space n × ℝ → ℝ) (I : Finset ℕ) (hI : I.Nonempty)
    (hv : ∀ j ∈ I, ContinuousOn (v j) U ∧ PParabolic.Coefficient.IsWeakSubsolution p A U (v j)) :
    let m := fun z => I.sup' hI (fun j => v j z)
    ContinuousOn m U ∧ PParabolic.Coefficient.IsWeakSubsolution p A U m := by
  have hi : ContinuousOn (I.sup' hI v) U ∧
      PParabolic.Coefficient.IsWeakSubsolution p A U (I.sup' hI v) := by
    apply Finset.sup'_induction hI v (p := fun w =>
      ContinuousOn w U ∧ PParabolic.Coefficient.IsWeakSubsolution p A U w)
    · rintro u ⟨huc, Gu, hu⟩ w ⟨hwc, Gw, hw⟩
      exact ⟨huc.sup' hwc, _, weak_subsolution_with_max (ν := ν) (Λ := Λ) hu hw⟩
    · exact hv
  have he : I.sup' hI v = (fun z => I.sup' hI (fun j => v j z)) := by
    funext z
    exact Finset.sup'_apply hI v z
  simpa only [he] using hi

end MaximumAssembly


section OrderedPaste

open _root_.PParabolic.Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure
  testSpatialGradient testTimeDerivative)
open _root_.PParabolic.Equation.Internal.LocalEnergy.Weak (HasLocalEnergy
  exists_enclosing_subcylinder continuous_box_max_paste_geometry paste_positive_gap_compact)

/-- A countable compact exhaustion makes the local slice identities simultaneous
before taking an arbitrary spatial test. -/
private theorem full_energy_of_local_and_memLp {n : ℕ} {p : Exponent}
    {E : Set (Space n)} {a b : ℝ} (hE : IsOpen E) (hab : a < b)
    {q : Space n × ℝ → ℝ} {Gq : Space n × ℝ → HilbertVec n}
    (h : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (spaceTimeCylinder E a b) q Gq)
    (hq : MemLp q p.q (cylinderMeasure E a b)) (hGq : MemLp Gq p.q (cylinderMeasure E a b)) :
    HasEnergyOn p E a b q Gq := by
  let L := spaceTimeCylinder E a b
  let : LocallyCompactSpace L := (hE.prod isOpen_Ioo).locallyCompactSpace
  let K := CompactExhaustion.choice L
  let S (j : ℕ) := (Subtype.val : L → Space n × ℝ) '' K j
  have hc (j : ℕ) : IsCompact (S j) := (K.isCompact j).image continuous_subtype_val
  have hs (j : ℕ) : S j ⊆ L := by
    rintro z ⟨x, _, rfl⟩
    exact x.property
  choose D hD hcD hDE a' b' haa' ha'b' hb'b hSD using
    fun j => exists_enclosing_subcylinder hE hab (hc j) (hs j)
  have he (j : ℕ) : HasEnergyOn p (D j) (a' j) (b' j) q Gq :=
    h.2.2 _ (hD j) (hcD j) _ _ (ha'b' j) fun _ hz =>
      ⟨hDE j hz.1, (haa' j).trans_le hz.2.1, hz.2.2.trans_lt (hb'b j)⟩
  have hae (j : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (a' j) (b' j) →
      FunctionSpaces.HasWeakGradientOn (D j) (fun x => q (x,t)) (fun x i => Gq (x,t) i) :=
    (ae_restrict_iff' measurableSet_Ioo).mp (he j).weakGradient
  refine ⟨hq, hGq, (ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
  filter_upwards [ae_all_iff.mpr hae] with t ht htI i φ hφ hcφ hsφ
  by_cases hempty : (tsupport φ).Nonempty
  · have hprod : tsupport φ ×ˢ ({t} : Set ℝ) ⊆ L := by
      intro z hz
      have hzt : z.2 = t := hz.2
      exact ⟨hsφ hz.1, hzt.symm ▸ htI⟩
    have hcomp : IsCompact ((Subtype.val : L → Space n × ℝ) ⁻¹' (tsupport φ ×ˢ {t})) :=
      by
        rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
        · exact hcφ.isCompact.prod isCompact_singleton
        · simpa only [Subtype.range_coe] using hprod
    obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact hcomp
    have hinside : tsupport φ ×ˢ ({t} : Set ℝ) ⊆ spaceTimeCylinder (D j) (a' j) (b' j) :=
      fun z hz => hSD j ⟨⟨z, hprod hz⟩, hj hz, rfl⟩
    obtain ⟨x, hx⟩ := hempty
    have hxt : (x,t) ∈ tsupport φ ×ˢ ({t} : Set ℝ) := ⟨hx, mem_singleton t⟩
    have htj : t ∈ Ioo (a' j) (b' j) := (hinside hxt).2
    have hφD : tsupport φ ⊆ D j := by
      intro y hy
      have hyt : (y,t) ∈ tsupport φ ×ˢ ({t} : Set ℝ) := ⟨hy, mem_singleton t⟩
      exact (hinside hyt).1
    have eq1 (U : Set (Space n)) (hsub : tsupport φ ⊆ U) :
        (∫ y in U, q (y,t) * fderiv ℝ φ y (FunctionSpaces.Internal.basisVec i)) =
          ∫ y, q (y,t) * fderiv ℝ φ y (FunctionSpaces.Internal.basisVec i) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [fderiv_of_notMem_tsupport ℝ (fun hy' => hy (hsub hy')), zero_apply, mul_zero]
    have eq2 (U : Set (Space n)) (hsub : tsupport φ ⊆ U) :
        (∫ y in U, Gq (y,t) i * φ y) = ∫ y, Gq (y,t) i * φ y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun hy' => hy (hsub hy')), mul_zero]
    rw [eq1 _ hsφ, eq2 _ hsφ, ← eq1 _ hφD, ← eq2 _ hφD]
    exact ht j htj i φ hφ hcφ hφD
  · have hzero : φ = 0 := by
      funext y
      exact image_eq_zero_of_notMem_tsupport (fun hy => hempty ⟨y, hy⟩)
    simp [hzero]

/-- Restrict open-set raw energy to the compact cylinders of the local carrier. -/
private theorem local_energy_of_raw_cylinder {n : ℕ} {p : Exponent}
    {D : Set (Space n)} {a b : ℝ} {v : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (h : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (spaceTimeCylinder D a b) v G) :
    HasLocalEnergy p D a b v G := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cylinder_measure_eq_restrict]
    exact h.1
  · rw [cylinder_measure_eq_restrict]
    exact h.2.1
  · intro V hV hcV hVD α β haα hαβ hβb
    exact h.2.2 V hV hcV α β hαβ fun _ hz =>
      ⟨hVD hz.1, haα.trans_le hz.2.1, hz.2.2.trans_lt hβb⟩

/-- A downward shift separates the active region from the lateral interface. -/
private theorem shifted_coefficient_box_paste {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D E : Set (Space n)} (hD : IsOpen D) (hE : IsOpen E) (hbE : Bornology.IsBounded E) (hED : E ⊆ D)
    {a b : ℝ} {v q : Space n × ℝ → ℝ} {Gv Gq : Space n × ℝ → HilbertVec n}
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b)) (hqC : ContinuousOn q (closure E ×ˢ Icc a b))
    (hv : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a b) v Gv)
    (hq : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder E a b) q Gq)
    (hEq : HasEnergyOn p E a b q Gq) (hbd : ∀ y ∈ frontier E ×ˢ Icc a b, q y ≤ v y)
    (δ : ℝ) (hδ : 0 < δ) :
    PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a b)
      (fun y => @ite ℝ (y.1 ∈ E) (Classical.propDecidable _) (max (v y) (q y-δ)) (v y))
      (fun y => @ite (HilbertVec n) (y.1 ∈ E ∧ v y < q y-δ) (Classical.propDecidable _) (Gq y) (Gv y)) := by
  classical
  have hEqδ : HasEnergyOn p E a b (fun y => q y-δ) Gq := by
    simpa only [sub_zero] using Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub hE hbE hEq
      (Equation.Internal.Comparison.constant_energy p hbE a b δ)
  have hqδ : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder E a b)
      (fun y => q y - δ) Gq := by
    simpa only [sub_eq_add_neg] using hq.add_const (-δ)
  have hraw := Wiener.LocalEnergy.Weak.HasLocalEnergy.max_paste
    (hv := local_energy_of_raw_cylinder hv.1.rawEnergy) hD hE hbE hED hEqδ hvC
    (hqC.sub continuousOn_const) (fun y hy => (sub_le_self _ hδ.le).trans (hbd y hy))
  let P := fun y : Space n × ℝ => @ite ℝ (y.1 ∈ E) (Classical.propDecidable _)
    (max (v y) (q y-δ)) (v y)
  let G := fun y : Space n × ℝ => @ite (HilbertVec n) (y.1 ∈ E ∧ v y < q y-δ)
    (Classical.propDecidable _) (Gq y) (Gv y)
  have hd : WeakData p A (spaceTimeCylinder D a b) P G 0 :=
    WeakData.of_rawEnergy (ν := ν) (Λ := Λ) (hD.prod isOpen_Ioo)
      (hasEnergyOnOpen_of_coherent hraw.open_carriers.1 hraw.open_carriers.2) MemLp.zero
  let K := (closure E ×ˢ Icc a b) ∩ (fun y => q y-v y) ⁻¹' Ici δ
  obtain ⟨hK,hKE⟩ := paste_positive_gap_compact hE hbE hED a b v q hvC hqC hbd hδ
  let V : Bool → Set (Space n × ℝ) := fun i =>
    if i then spaceTimeCylinder E a b else spaceTimeCylinder D a b \ K
  have ho : ∀ i, IsOpen (V i) := by
    intro i
    cases i
    · exact (hD.prod isOpen_Ioo).sdiff hK.isClosed
    · exact hE.prod isOpen_Ioo
  have hs : ∀ i, V i ⊆ spaceTimeCylinder D a b := by
    intro i
    cases i
    · exact sdiff_subset
    · exact prod_mono hED (Subset.rfl : Ioo a b ⊆ Ioo a b)
  change PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a b) P G
  refine weak_sign_of_open_cover hd V ho hs ?_ ?_
  · intro y hy
    by_cases hyE : y.1 ∈ E
    · exact mem_iUnion.mpr ⟨true,hyE,hy.2⟩
    · exact mem_iUnion.mpr ⟨false,hy,fun hk => hyE (hKE hk).1⟩
  · intro i φ hφ
    cases i
    · have hvi := (hv.restrict (ho false) (hs false)).2 φ hφ
      simp only [Pi.zero_apply, zero_mul, integral_zero] at hvi
      refine le_trans (le_of_eq (integral_congr_ae ?_)) hvi
      filter_upwards [ae_restrict_mem (ho false).measurableSet] with y hy
      change y ∈ spaceTimeCylinder D a b \ K at hy
      have hval : y.1 ∈ E → q y - δ ≤ v y := by
        intro hyE
        have hn : ¬δ ≤ q y-v y := fun hh =>
          hy.2 ⟨⟨subset_closure hyE,hy.1.2.1.le,hy.1.2.2.le⟩,hh⟩
        linarith only [lt_of_not_ge hn]
      have hp : P y = v y := by
        by_cases hyE : y.1 ∈ E
        · exact (if_pos hyE).trans (max_eq_left (hval hyE))
        · exact if_neg hyE
      have hg : G y = Gv y := if_neg fun hh => (not_lt_of_ge (hval hh.1)) hh.2
      change weakIntegrand A P G φ.val y = weakIntegrand A v Gv φ.val y
      simp only [weakIntegrand, hp, hg]
    · have hqi := (weak_subsolution_with_max (ν := ν) (Λ := Λ) hqδ
        (hv.restrict (ho true) (hs true))).2 φ hφ
      simp only [Pi.zero_apply, zero_mul, integral_zero] at hqi
      refine le_trans (le_of_eq (integral_congr_ae ?_)) hqi
      filter_upwards [ae_restrict_mem (ho true).measurableSet] with y hy
      have hyE : y.1 ∈ E := hy.1
      have hp : P y = max (q y - δ) (v y) := (if_pos hyE).trans (max_comm _ _)
      change weakIntegrand A P G φ.val y =
        weakIntegrand A (fun z => max (q z - δ) (v z))
          (fun z => if v z < q z - δ then Gq z else Gv z) φ.val y
      simp only [weakIntegrand, hp, G, hyE, true_and]

/-- A downward-shifted maximum is dominated by the original two source values. -/
private theorem shifted_max_norm_le (v q δ : ℝ) (hδ : 0 ≤ δ) :
    ‖max v (q-δ)‖ ≤ ‖v‖+‖q‖ := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have hn : -(‖v‖+‖q‖) ≤ v := by
      rw [Real.norm_eq_abs,Real.norm_eq_abs]
      linarith only [neg_abs_le v,abs_nonneg q]
    exact hn.trans (le_max_left _ _)
  · exact max_le ((le_abs_self v).trans (le_add_of_nonneg_right (abs_nonneg q)))
      ((sub_le_self q hδ).trans ((le_abs_self q).trans (le_add_of_nonneg_left (abs_nonneg v))))

/-- Exact shift removal for the actual spatial paste. Both source-value and
ORIGINAL-flux envelopes are integrable on every compact test cylinder. -/
private theorem coefficient_box_paste {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D E : Set (PParabolic.Space n)} (hD : IsOpen D) (hE : IsOpen E) (hbE : Bornology.IsBounded E) (hED : E ⊆ D)
    {a b : ℝ} (hab : a < b) (v q : PParabolic.Space n × ℝ → ℝ) (Gq : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b)) (hqC : ContinuousOn q (closure E ×ˢ Icc a b))
    {Gv : Space n × ℝ → HilbertVec n}
    (hv : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a b) v Gv)
    (hq : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder E a b) q Gq) (hEq : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b q Gq)
    (hbd : ∀ y ∈ frontier E ×ˢ Icc a b, q y ≤ v y) :
    PParabolic.Coefficient.IsWeakSubsolution p A (spaceTimeCylinder D a b)
      (fun y => @ite ℝ (y.1 ∈ E) (Classical.propDecidable _) (max (v y) (q y)) (v y)) := by
  classical
  have Hv := local_energy_of_raw_cylinder hv.1.rawEnergy
  let P := fun y : PParabolic.Space n × ℝ => if y.1 ∈ E then max (v y) (q y) else v y
  let G := fun y : PParabolic.Space n × ℝ => @ite (PParabolic.HilbertVec n) (y.1 ∈ E ∧ v y < q y) (Classical.propDecidable _) (Gq y) (Gv y)
  have hPraw : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D a b P G := by
    simpa only [P,G] using (Wiener.LocalEnergy.Weak.HasLocalEnergy.max_paste (hv := Hv) hD hE hbE hED hEq hvC hqC hbd)
  obtain ⟨hPB,hPG⟩ := hPraw.open_carriers
  have hd : WeakData p A (spaceTimeCylinder D a b) P G 0 :=
    WeakData.of_rawEnergy (ν := ν) (Λ := Λ) (hD.prod isOpen_Ioo)
      (hasEnergyOnOpen_of_coherent hPB hPG) MemLp.zero
  refine ⟨G, hd, ?_⟩
  intro φ hφ
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  obtain ⟨V,hV,hcV,hVD,α,β,haα,hαβ,hβb,hsφ⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder hD hab φ.property.2.1 φ.property.2.2
  have hbV := hcV.isBounded.subset subset_closure
  have hvE := Hv.localEnergy V hV hcV hVD α β haα hαβ hβb
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β
  let : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr hbV.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo α β)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict V).prod (volume.restrict (Ioo α β))))
  let δ : ℕ → ℝ := fun j => (((j+1:ℕ):ℝ))⁻¹
  have hδ (j : ℕ) : 0 < δ j := inv_pos.mpr (by positivity)
  have htδ : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let Ps := fun j (y : PParabolic.Space n × ℝ) => if y.1 ∈ E then max (v y) (q y-δ j) else v y
  let Gs := fun j (y : PParabolic.Space n × ℝ) => @ite (PParabolic.HilbertVec n) (y.1 ∈ E ∧ v y < q y-δ j) (Classical.propDecidable _) (Gq y) (Gv y)
  have hφ1 : ContDiff ℝ 1 φ.val := φ.property.1.of_le (by simp)
  have hshift (j : ℕ) := shifted_coefficient_box_paste (ν := ν) (Λ := Λ) hD hE hbE hED
    hvC hqC hv hq hEq hbd (δ j) (hδ j)
  let Φ : Analysis.smoothTestSubmodule (spaceTimeCylinder V α β) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, hsφ⟩
  have hsub : spaceTimeCylinder V α β ⊆ spaceTimeCylinder D a b := fun _ hz =>
    ⟨hVD (subset_closure hz.1), haα.trans hz.2.1, hz.2.2.trans hβb⟩
  have htransport (u : Space n × ℝ → ℝ) (H : Space n × ℝ → HilbertVec n) :
      (∫ y in spaceTimeCylinder D a b, weakIntegrand A u H φ.val y) =
        ∫ y, weakIntegrand A u H φ.val y ∂μ := by
    rw [show μ = volume.restrict (spaceTimeCylinder V α β) from cylinder_measure_eq_restrict ..]
    exact (integral_weakIntegrand_of_subset hsub Φ).symm
  have his (j : ℕ) : Integrable (weakIntegrand A (Ps j) (Gs j) φ.val) μ := by
    rw [show μ = volume.restrict (spaceTimeCylinder V α β) from cylinder_measure_eq_restrict ..]
    exact ((hshift j).1.restrict (hV.prod isOpen_Ioo) hsub).integrableTests Φ
  have hsign (j : ℕ) : (∫ y, weakIntegrand A (Ps j) (Gs j) φ.val y ∂μ) ≤ 0 := by
    rw [← htransport]
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using (hshift j).2 φ hφ
  let q0 := fun y : PParabolic.Space n × ℝ => E.indicator (fun x => q (x,y.2)) y.1
  let Gq0 := fun y : PParabolic.Space n × ℝ => E.indicator (fun x => Gq (x,y.2)) y.1
  have htime : Ioo α β ⊆ Ioo a b := fun _ ht => ⟨haα.trans ht.1,ht.2.trans hβb⟩
  have hq0 : MemLp q0 p.q μ := (Wiener.LocalEnergy.Weak.memLp_spatial_zeroExtension hE.measurableSet (subset_univ E) hEq.value_memLp).mono_measure
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ V) htime)
  have hGq0 : MemLp Gq0 p.q μ := (Wiener.LocalEnergy.Weak.memLp_spatial_zeroExtension hE.measurableSet (subset_univ E) hEq.gradient_memLp).mono_measure
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ V) htime)
  have hdφ : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) p.dual.q μ :=
    ((hφ1.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (φ.property.2.1.fderiv_apply ℝ (0,1))
  have hDφ : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) p.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hφ1 φ.property.2.1 p.q μ
  let bound := fun y => (‖v y‖+‖q0 y‖)*‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y‖+
    (‖A y (Gv y)‖+‖A y (Gq0 y)‖)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y‖
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hbi : Integrable bound μ :=
    ((hvE.value_memLp.norm.add hq0.norm).integrable_mul hdφ.norm).add
      (((show MemLp (fun y => A y (Gv y)) p.dual.q μ from max_memLp_flux (ν := ν) (Λ := Λ) A hvE.gradient_memLp).norm.add
        (show MemLp (fun y => A y (Gq0 y)) p.dual.q μ from max_memLp_flux (ν := ν) (Λ := Λ) A hGq0).norm).integrable_mul hDφ.norm)
  have hb (j : ℕ) : ∀ᵐ y ∂μ, ‖weakIntegrand A (Ps j) (Gs j) φ.val y‖ ≤ bound y := by
    filter_upwards with y
    have hval : ‖Ps j y‖ ≤ ‖v y‖+‖q0 y‖ := by
      by_cases hy : y.1 ∈ E
      · simpa only [Ps,q0,if_pos hy,indicator_of_mem hy] using shifted_max_norm_le (v y) (q y) (δ j) (hδ j).le
      · simp only [Ps,q0,if_neg hy,indicator_of_notMem hy,norm_zero,add_zero,le_refl]
    have hflux : ‖A y (Gs j y)‖ ≤ ‖A y (Gv y)‖+‖A y (Gq0 y)‖ := by
      by_cases hy : y.1 ∈ E ∧ v y < q y-δ j
      · rw [show Gs j y = Gq y from if_pos hy,show Gq0 y = Gq y from indicator_of_mem hy.1 _]
        exact le_add_of_nonneg_left (norm_nonneg _)
      · rw [show Gs j y = Gv y from if_neg hy]
        exact le_add_of_nonneg_right (norm_nonneg _)
    calc
      _ ≤ ‖-(Ps j y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y‖+
        ‖inner ℝ (A y (Gs j y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)‖ := norm_add_le _ _
      _ ≤ (‖v y‖+‖q0 y‖)*‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y‖+
          (‖A y (Gv y)‖+‖A y (Gq0 y)‖)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y‖ := by
        rw [norm_mul,norm_neg]
        exact add_le_add (mul_le_mul_of_nonneg_right hval (norm_nonneg _))
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hflux (norm_nonneg _)))
      _ = _ := rfl
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun j => weakIntegrand A (Ps j) (Gs j) φ.val y) atTop
      (𝓝 (weakIntegrand A P G φ.val y)) := by
    filter_upwards with y
    have hPt : Tendsto (fun j => Ps j y) atTop (𝓝 (P y)) := by
      by_cases hy : y.1 ∈ E
      · simpa only [Ps,P,if_pos hy,sub_zero] using
          (tendsto_const_nhds.max ((tendsto_const_nhds.sub htδ)))
      · simp only [Ps,P,if_neg hy]
        exact tendsto_const_nhds
    have hGe : ∀ᶠ j in atTop, Gs j y = G y := by
      by_cases hy : y.1 ∈ E ∧ v y < q y
      · dsimp only [G]
        rw [if_pos hy]
        filter_upwards [htδ.eventually (gt_mem_nhds (sub_pos.mpr hy.2))] with j hj
        exact if_pos ⟨hy.1,by linarith only [hj]⟩
      · dsimp only [G]
        rw [if_neg hy]
        filter_upwards with j
        exact if_neg (fun hh => hy ⟨hh.1,hh.2.trans_le (sub_le_self _ (hδ j).le)⟩)
    have hFt : Tendsto (fun j => A y (Gs j y)) atTop (𝓝 (A y (G y))) :=
      tendsto_const_nhds.congr' (hGe.mono fun _ hj => (congrArg (A y) hj).symm)
    exact (hPt.neg.mul_const (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y)).add (hFt.inner tendsto_const_nhds)
  have ht := tendsto_integral_of_dominated_convergence bound (fun j => (his j).1) hbi hb hlim
  rw [htransport]
  exact le_of_tendsto ht (Eventually.of_forall hsign)

open scoped Classical in
set_option linter.unusedVariables false in
/-- Same-field ordered pasting in Poisson modification of a subsolution. -/
theorem _root_.PParabolic.Coefficient.Internal.fitted_ordered_weak_paste
    {n N : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (lo hi : Fin N → Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun js : Fin N × Bool =>
      if js.2 then hi js.1 i else lo js.1 i))
    (a b : ℝ) (hab : a < b) (i : Fin N) (v q : Space n × ℝ → ℝ)
    (Gq : Space n × ℝ → HilbertVec n) :
    let D := (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j))
    let K := spaceTimeCylinder D a b
    let C := closure D ×ˢ Icc a b
    let B := parabolicBoundary D a b
    let E := Analysis.Comparison.spatialBox (lo i) (hi i)
    let L := spaceTimeCylinder E a b
    let CL := closure E ×ˢ Icc a b
    let BL := parabolicBoundary E a b
    ContinuousOn v C → PParabolic.Coefficient.IsWeakSubsolution p A K v →
      ContinuousOn q CL → PParabolic.Coefficient.IsWeakSolutionWith p A L q Gq →
      MemLp q p.q (volume.restrict L) → MemLp Gq p.q (volume.restrict L) →
      MemLp q 2 (volume.restrict L) → (∀ z ∈ BL, q z ≤ v z) →
      let w := fun z => if z ∈ CL then max (v z) (q z) else v z
      ContinuousOn w C ∧ PParabolic.Coefficient.IsWeakSubsolution p A K w := by
  classical
  intro D K C B E L CL BL hvC hv hqC hq hqLp hGqLp _ hbd w
  have hD : IsOpen D := isOpen_iUnion fun j =>
    Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j)
  have hE : IsOpen E := Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)
  have hbE : Bornology.IsBounded E :=
    (Equation.Internal.Comparison.spatialBox_closure_isCompact (lo i) (hi i)).isBounded.subset
      subset_closure
  have hED : E ⊆ D := Set.subset_iUnion (fun j => Analysis.Comparison.spatialBox (lo j) (hi j)) i
  have hlat : ∀ y ∈ frontier E ×ˢ Icc a b, q y ≤ v y := fun y hy => hbd y (Or.inr hy)
  have hEq : HasEnergyOn p E a b q Gq := full_energy_of_local_and_memLp hE hab hq.1.rawEnergy
    (cylinder_measure_eq_restrict E a b ▸ hqLp) (cylinder_measure_eq_restrict E a b ▸ hGqLp)
  let P (z : Space n × ℝ) := @ite ℝ (z.1 ∈ E ∧ z.2 ∈ Ioc a b)
    (Classical.propDecidable _) (max (v z) (q z)) (v z)
  have hcont : ContinuousOn P C :=
    (continuous_box_max_paste_geometry D hD a b (lo i) (hi i) hED v q hvC hqC hbd).1
  have hCW : EqOn w P C := by
    intro z hz
    by_cases hzP : z.1 ∈ E ∧ z.2 ∈ Ioc a b
    · have hzCL : z ∈ CL := ⟨subset_closure hzP.1, hzP.2.1.le, hzP.2.2⟩
      simp only [w, P, if_pos hzP, if_pos hzCL]
    · by_cases hzCL : z ∈ CL
      · have hbz : z ∈ BL := by
          by_cases he : z.1 ∈ E
          · have hza : z.2 = a := le_antisymm (le_of_not_gt fun h => hzP ⟨he,h,hzCL.2.2⟩) hzCL.2.1
            exact Or.inl ⟨hzCL.1,hza⟩
          · exact Or.inr ⟨by rw [hE.frontier_eq]; exact ⟨hzCL.1,he⟩,hzCL.2⟩
        simp only [w, P, if_neg hzP, if_pos hzCL, max_eq_left (hbd z hbz)]
      · simp only [w, P, if_neg hzP, if_neg hzCL]
  refine ⟨hcont.congr hCW, ?_⟩
  obtain ⟨Gv, hv⟩ := hv
  obtain ⟨G, hG⟩ := coefficient_box_paste (ν := ν) (Λ := Λ) hD hE hbE hED hab
    v q Gq hvC hqC hv hq.to_super_and_sub.2 hEq hlat
  let W (y : Space n × ℝ) := if y.1 ∈ E then max (v y) (q y) else v y
  have hKW : EqOn W w K := by
    intro y hy
    calc
      W y = P y := by
        simp only [W, P, and_iff_left (show y.2 ∈ Ioc a b from ⟨hy.2.1,hy.2.2.le⟩)]
      _ = w y := (hCW ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩).symm
  have hK : IsOpen K := hD.prod isOpen_Ioo
  have hae : W =ᵐ[volume.restrict K] w := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hKW hz
  have hwraw := Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hG.1.rawEnergy hae
  refine ⟨G, WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hK hwraw MemLp.zero, ?_⟩
  intro φ hφ
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (hG.2 φ hφ)
  filter_upwards [hae] with z hz
  change weakIntegrand A w G φ.val z = weakIntegrand A W G φ.val z
  simp only [weakIntegrand, ← hz]

end OrderedPaste


section DirichletBinding

open PParabolic.Equation.LocalEnergy.Weak (cylinderMeasure testSpatialGradient testTimeDerivative)
open PParabolic.Equation.Internal.LocalEnergy.Weak.Trace
open PParabolic.FunctionSpaces (DirichletSpace)
open PParabolic.Existence.Internal.Replacement (hasDerivAt_compact_smooth_pairing)

/-- Integration by parts for the scalar pairing of the smooth lift against a fixed pivot test. -/
private theorem lift_pairing_ibp {n : ℕ} {D : Set (Space n)} {a c : ℝ}
    (hDb : Bornology.IsBounded D)
    {F : Space n × ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hcF : HasCompactSupport F)
    (v : ValueLp D) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ Ioo a c) :
    (∫ t : Time a c, (∫ x, F (x,t.val) * v x ∂spatialMeasure D) * deriv η t.val
      ∂timeMeasure a c) =
      -(∫ t : Time a c, (∫ x, testTimeDerivative F (x,t.val) * v x ∂spatialMeasure D) *
        η t.val ∂timeMeasure a c) := by
  let J (t : ℝ) := ∫ x, F (x,t) * v x ∂spatialMeasure D
  let K (t : ℝ) := ∫ x, testTimeDerivative F (x,t) * v x ∂spatialMeasure D
  obtain ⟨hK, hJK⟩ := hasDerivAt_compact_smooth_pairing hDb F hF hcF v
  change Continuous K at hK
  change ∀ t, HasDerivAt J (K t) t at hJK
  have hJ : Continuous J := continuous_iff_continuousAt.mpr fun t => (hJK t).continuousAt
  have hparts := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := J) (u' := K) (v := η) (v' := deriv η)
    (fun t _ => hJK t) (fun t _ => (hη.differentiable (by norm_num) t).hasDerivAt)
    ((hJ.mul (hη.continuous_deriv (by norm_num))).integrable_of_hasCompactSupport hcη.deriv.mul_left)
    ((hK.mul hη.continuous).integrable_of_hasCompactSupport hcη.mul_left)
    ((hJ.mul hη.continuous).integrable_of_hasCompactSupport hcη.mul_left)
  change (∫ t : Time a c, J t.val * deriv η t.val ∂timeMeasure a c) =
    -(∫ t : Time a c, K t.val * η t.val ∂timeMeasure a c)
  rw [FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := a) (T := c)
      (fun t => J t * deriv η t),
    FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := a) (T := c)
      (fun t => K t * η t)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a c)
      (f := fun t => J t * deriv η t)
      (fun t ht => by rw [deriv_of_notMem_tsupport (fun hh => ht (hsη hh)), mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a c)
      (f := fun t => K t * η t)
      (fun t ht => by rw [image_eq_zero_of_notMem_tsupport (fun hh => ht (hsη hh)), mul_zero])]
  exact hparts

/-- Identify the supplied increment path with the actual coefficient-flux derivative. -/
private theorem dirichlet_increment_derivative {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsEnergyExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ}
    {u F : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hcF : HasCompactSupport F)
    (hG : MemLp G p.q (cylinderMeasure D a c))
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G)
    (P : HPath D a c)
    (hP : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (u - F) P t) :
    ∃ d : Time a c → DirichletDual hn p hD hDb, MemLp d p.dual.q (timeMeasure a c) ∧
      FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb
        ((isEnergyExponent_iff n p).mp hp) P d ∧
      ∀ᵐ t ∂timeMeasure a c, ∀ v : DirichletSpace hn p hD hDb,
        d t v = (∫ x, -testTimeDerivative F (x,t.val) * v.scalarLp x ∂spatialMeasure D) -
          (∫ x, inner ℝ (A (x,t.val) (G (x,t.val))) (v.gradientLp x) ∂spatialMeasure D) := by
  let : IsFiniteMeasureOnCompacts (cylinderMeasure D a c) :=
    (cylinder_measure_eq_restrict D a c).symm ▸ inferInstanceAs
      (IsFiniteMeasureOnCompacts (volume.restrict (spaceTimeCylinder D a c)))
  have hflux := max_memLp_flux (ν := ν) (Λ := Λ) A hG
  have hFtime := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative
    hF hcF p.dual.q (cylinderMeasure D a c)).neg
  have hzero : MemLp (0 : Space n × ℝ → ℝ) p.dual.q (cylinderMeasure D a c) := MemLp.zero
  obtain ⟨e, he, heraw⟩ := PParabolic.Coefficient.exists_source_flux_dual
    (hn := hn) (ho := hD) (hb := hDb) hflux hzero
  obtain ⟨d, hd, hdraw⟩ := PParabolic.Coefficient.exists_source_flux_dual
    (hn := hn) (ho := hD) (hb := hDb) hflux hFtime
  refine ⟨d, hd, ?_, hdraw⟩
  let hp' := (isEnergyExponent_iff n p).mp hp
  apply weakIdentity_of_supportedSmooth hp' (P.memLp_interior ∞) hd
  intro ψ hψ hcψ hsψ η hη hcη hsη
  let v := DirichletSpace.ofSupportedSmooth
    (hn := hn) (p := p) (ho := hD) (hb := hDb) ψ hψ hcψ hsψ
  let V := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' v
  have hval : (v.scalarLp : Space n → ℝ) =ᵐ[spatialMeasure D] ψ :=
    ofSupportedSmooth_scalar_ae ψ hψ hcψ hsψ
  have hg : (v.gradientLp : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
      FunctionSpaces.smoothSpatialGradient ψ :=
    ofSupportedSmooth_gradient_ae ψ hψ hcψ hsψ
  have hV : (V : Space n → ℝ) =ᵐ[spatialMeasure D] ψ :=
    (DirichletSpace.toValueLp_ae hp' v).trans hval
  have hU :
      (∫ t : Time a c, (∫ x, u (x,t.val) * ψ x ∂spatialMeasure D) * deriv η t.val
        ∂timeMeasure a c) = -(∫ t, e t v * η t.val ∂timeMeasure a c) := by
    rw [hu.integral_tensor_identity (ν := ν) (Λ := Λ) ψ hψ hcψ hsψ η hη hcη hsη]
    congr 1
    apply integral_congr_ae
    filter_upwards [heraw] with t ht
    rw [ht v, integral_congr_ae (hg.mono fun x hx =>
      congrArg (inner ℝ (A (x,t.val) (G (x,t.val)))) hx)]
    simp
  have hL :
      (∫ t : Time a c, inner ℝ (P.interior t) V * deriv η t.val +
        ((∫ x, F (x,t.val) * V x ∂spatialMeasure D) * deriv η t.val)
        ∂timeMeasure a c) =
      ∫ t : Time a c, (∫ x, u (x,t.val) * ψ x ∂spatialMeasure D) * deriv η t.val
        ∂timeMeasure a c := by
    apply integral_congr_ae
    filter_upwards with t
    rw [← add_mul, L2.inner_def, ← integral_add]
    · congr 1
      apply integral_congr_ae
      filter_upwards [hP (Time.toClosed t), hV] with x hx hVx
      change u (x,t.val) - F (x,t.val) = P.interior t x at hx
      simp only [← hx, hVx, Real.inner_apply]
      ring
    · exact L2.integrable_inner _ _
    · let : IsFiniteMeasure (spatialMeasure D) :=
        isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
      obtain ⟨C, hC⟩ := hF.continuous.bounded_above_of_compact_support hcF
      have hFs : MemLp (fun x => F (x,t.val)) 2 (spatialMeasure D) :=
        MemLp.of_bound
          ((hF.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
          C (Eventually.of_forall fun x => hC (x,t.val))
      exact hFs.integrable_mul (Lp.memLp V)
  have hR :
      (∫ t : Time a c, d t v * η t.val ∂timeMeasure a c) =
        ∫ t : Time a c, e t v * η t.val -
          ((∫ x, testTimeDerivative F (x,t.val) * V x ∂spatialMeasure D) * η t.val)
          ∂timeMeasure a c := by
    apply integral_congr_ae
    filter_upwards [hdraw, heraw] with t ht he'
    rw [ht v, he' v]
    simp only [Pi.neg_apply, Pi.zero_apply, zero_mul, integral_zero]
    have hsign : (∫ x, -testTimeDerivative F (x,t.val) * v.scalarLp x ∂spatialMeasure D) =
        -(∫ x, testTimeDerivative F (x,t.val) * V x ∂spatialMeasure D) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hval.trans hV.symm] with x hx
      rw [hx, neg_mul]
    rw [hsign]
    ring
  change (∫ t : Time a c, inner ℝ (P.interior t) V * deriv η t.val ∂timeMeasure a c) =
    -(∫ t : Time a c, d t v * η t.val ∂timeMeasure a c)
  have hPi : Integrable (fun t : Time a c => inner ℝ (P.interior t) V * deriv η t.val)
      (timeMeasure a c) := by
    have hPi : MemLp (fun t : Time a c => inner ℝ (P.interior t) V) ∞ (timeMeasure a c) := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ V).comp_memLp' (P.memLp_interior ∞)
    exact ((hPi.integrable le_top).mul_of_top_right
      (FunctionSpaces.Internal.Evolution.memLp_time_restriction
        (hη.continuous_deriv (by norm_num)) ∞)).congr
          (Eventually.of_forall fun t => mul_comm (deriv η t.val) (inner ℝ (P.interior t) V))
  have hFi : Integrable (fun t : Time a c =>
      (∫ x, F (x,t.val) * V x ∂spatialMeasure D) * deriv η t.val) (timeMeasure a c) := by
    obtain ⟨_, hder⟩ := hasDerivAt_compact_smooth_pairing hDb F hF hcF V
    have hcont : Continuous (fun t : ℝ => ∫ x, F (x,t) * V x ∂spatialMeasure D) :=
      continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
    exact (FunctionSpaces.Internal.Evolution.memLp_time_restriction
      (hcont.mul (hη.continuous_deriv (by norm_num))) ∞).integrable le_top
  have hei : Integrable (fun t : Time a c => e t v * η t.val) (timeMeasure a c) := by
    have hev : Integrable (fun t => e t v) (timeMeasure a c) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' he).integrable p.dual.q_one_lt.le
    exact (hev.mul_of_top_right
      (FunctionSpaces.Internal.Evolution.memLp_time_restriction hη.continuous ∞)).congr
        (Eventually.of_forall fun t => mul_comm (η t.val) (e t v))
  have hKi : Integrable (fun t : Time a c =>
      (∫ x, testTimeDerivative F (x,t.val) * V x ∂spatialMeasure D) * η t.val) (timeMeasure a c) := by
    have hcont : Continuous (fun t : ℝ =>
        ∫ x, testTimeDerivative F (x,t) * V x ∂spatialMeasure D) :=
      (hasDerivAt_compact_smooth_pairing hDb F hF hcF V).1
    exact (FunctionSpaces.Internal.Evolution.memLp_time_restriction
      (hcont.mul hη.continuous) ∞).integrable le_top
  rw [integral_add hPi hFi, hU] at hL
  rw [hR, integral_sub hei hKi]
  linarith only [hL, lift_pairing_ibp hDb hF hcF V hη hcη hsη]


/-- The actual smooth lift and zero-lateral profile give full-cylinder value and gradient energy. -/
private theorem dirichlet_full_energy {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    {u F : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hcF : HasCompactSupport F)
    (hu : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (spaceTimeCylinder D a c) u G)
    (hzero : HasZeroLateralProfileOn p hD (Ioo a c) (u - F) (G - testSpatialGradient F)) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G := by
  obtain ⟨z, hz, hzrep⟩ := hzero
  let Lv : SobolevZero p hD →L[ℝ] Lp ℝ p.q (spatialMeasure D) :=
    (WithLp.fstL p.q ℝ _ _).comp (FunctionSpaces.zeroTraceGraph p hD).subtypeL
  let Lg : SobolevZero p hD →L[ℝ] Lp (HilbertVec n) p.q (spatialMeasure D) :=
    (WithLp.sndL p.q ℝ _ _).comp (FunctionSpaces.zeroTraceGraph p hD).subtypeL
  let : IsFiniteMeasure (spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasureOnCompacts (cylinderMeasure D a c) :=
    (cylinder_measure_eq_restrict D a c).symm ▸ inferInstanceAs
      (IsFiniteMeasureOnCompacts (volume.restrict (spaceTimeCylinder D a c)))
  have hFmem : MemLp F p.q (cylinderMeasure D a c) :=
    hF.continuous.memLp_of_hasCompactSupport hcF
  have hFG : MemLp (testSpatialGradient F) p.q (cylinderMeasure D a c) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hF hcF _
      (cylinderMeasure D a c)
  have hu₀ : AEStronglyMeasurable u (cylinderMeasure D a c) :=
    (cylinder_measure_eq_restrict D a c).symm ▸ hu.1
  have hG₀ : AEStronglyMeasurable G (cylinderMeasure D a c) :=
    (cylinder_measure_eq_restrict D a c).symm ▸ hu.2.1
  have hvLp : MemLp (u - F) p.q (cylinderMeasure D a c) := by
    have hm := hu₀.sub hFmem.aestronglyMeasurable
    have heq := PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections
      p.q_lt_top.ne hm (fun t => Lv (z t)) (hzrep.mono fun _ ht => ht.1)
    exact (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
      (heq ▸ (Lv.comp_memLp' hz).eLpNorm_lt_top)
  have hgvLp : MemLp (G - testSpatialGradient F) p.q (cylinderMeasure D a c) := by
    have hm := hG₀.sub hFG.aestronglyMeasurable
    have heq := PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections
      p.q_lt_top.ne hm (fun t => Lg (z t)) (hzrep.mono fun _ ht => ht.2)
    exact (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
      (heq ▸ (Lg.comp_memLp' hz).eLpNorm_lt_top)
  exact full_energy_of_local_and_memLp hD hac hu
    (by simpa only [sub_add_cancel] using hvLp.add hFmem)
    (by simpa only [sub_add_cancel] using hgvLp.add hFG)

/-- Use the lift's open-neighborhood smoothness to bind the original path and flux globally. -/
private theorem stopped_dirichlet_path_binding {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    {u F : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hF : ∃ U : Set (Space n × ℝ), IsOpen U ∧ (closure D ×ˢ Icc a c) ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G)
    (hzero : HasZeroLateralProfileOn p hD (Ioo a c) (u - F) (G - testSpatialGradient F))
    (P : HPath D a c)
    (hP : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (u - F) P t) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G ∧
    ∃ d : Time a c → DirichletDual hn p hD hDb, MemLp d p.dual.q (timeMeasure a c) ∧
      FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb
        ((isEnergyExponent_iff n p).mp (hp.isEnergyExponent hn p)) P d ∧
      ∀ᵐ t ∂timeMeasure a c, ∀ v : DirichletSpace hn p hD hDb,
        d t v = (∫ x, -testTimeDerivative F (x,t.val) * v.scalarLp x ∂spatialMeasure D) -
          (∫ x, inner ℝ (A (x,t.val) (G (x,t.val))) (v.gradientLp x) ∂spatialMeasure D) := by
  obtain ⟨U, hU, hfit, hFs⟩ := hF
  let L : PParabolic.Existence.Replacement.SmoothLifting D a c := ⟨F, U, hU, hfit, hFs⟩
  obtain ⟨F₀, hF₀, hcF₀, hloc⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb L
  have hs (t : ℝ) (ht : t ∈ Icc a c) :
      ∀ᵐ x ∂spatialMeasure D, F₀ (x,t) = F (x,t) ∧
        testSpatialGradient F₀ (x,t) = testSpatialGradient F (x,t) ∧
        testTimeDerivative F₀ (x,t) = testTimeDerivative F (x,t) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hl : F₀ =ᶠ[𝓝 (x,t)] F := hloc (x,t) ⟨subset_closure hx, ht⟩
    exact ⟨hl.eq_of_nhds, by
      unfold testSpatialGradient testTimeDerivative
      rw [hl.fderiv_eq]; exact ⟨rfl, rfl⟩⟩
  have hzero₀ : HasZeroLateralProfileOn p hD (Ioo a c) (u - F₀) (G - testSpatialGradient F₀) := by
    obtain ⟨z, hz, hrep⟩ := hzero
    refine ⟨z, hz, ?_⟩
    filter_upwards [hrep, ae_restrict_mem (measurableSet_Ioo (a := a) (b := c))] with t ht htI
    refine ⟨ht.1.trans ?_, ht.2.trans ?_⟩
    · exact (hs t (Ioo_subset_Icc_self htI)).mono fun x hx => by
        simp only [Pi.sub_apply, hx.1]
    · exact (hs t (Ioo_subset_Icc_self htI)).mono fun x hx => by
        simp only [Pi.sub_apply, hx.2.1]
  have hP₀ (t : ClosedTime a c) :
      PParabolic.Coefficient.IsIdentifiedSlice (u - F₀) P t := by
    filter_upwards [hP t, hs t.val t.property] with x hx hl
    simpa only [Pi.sub_apply, hl.1] using hx
  have hE := dirichlet_full_energy p hD hDb hac hF₀ hcF₀ hu.1.rawEnergy hzero₀
  obtain ⟨d, hd, hder, hdraw⟩ :=
    dirichlet_increment_derivative hn p (hp.isEnergyExponent hn p) (ν := ν) (Λ := Λ)
      A hD hDb hF₀ hcF₀ hE.gradient_memLp hu P hP₀
  refine ⟨hE, d, hd, hder, ?_⟩
  filter_upwards [hdraw] with t ht
  intro v
  rw [ht, integral_congr_ae ((hs t.val (Ioo_subset_Icc_self t.property)).mono fun x hx => by
    rw [hx.2.2])]

/-- The nonpositive smooth data order the literal solution by zero on the full slab. -/
private theorem dirichlet_nonpos_of_ordered_balance {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) 
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    {u : Space n × ℝ → ℝ} {G B : Space n × ℝ → HilbertVec n}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a c)
    (hF : ∀ z ∈ closure D ×ˢ Icc a c, F.toFun z ≤ 0)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G)
    (hBG : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ inner ℝ (B z) (G z))
    (hzero : HasZeroLateralProfileOn p hD (Ioo a c)
      (u - F.toFun) (G - testSpatialGradient F.toFun))
    (P : HPath D a c)
    (hP : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (u - F.toFun) P t)
    (hPa : P (initialTime hac) = 0)
    (L : HPath D a c)
    (hL : ∀ t : ClosedTime a c, (fun x => F.toFun (x,t.val)) =ᵐ[spatialMeasure D] L t)
    (d : Time a c → DirichletDual hn p hD hDb)
    (hd : MemLp d p.dual.q (timeMeasure a c))
    (hder : FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb
      ((isEnergyExponent_iff n p).mp (hp.isEnergyExponent hn p)) (P + L) d)
    (hdraw : ∀ᵐ t ∂timeMeasure a c, ∀ v : DirichletSpace hn p hD hDb,
      d t v = -(∫ x, inner ℝ (B (x,t.val)) (v.gradientLp x) ∂spatialMeasure D)) :
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a c), u z ≤ 0 := by
  classical
  let hp' := (isEnergyExponent_iff n p).mp (hp.isEnergyExponent hn p)
  let W : HPath D a c := P + L
  have hW (t : ClosedTime a c) : PParabolic.Coefficient.IsIdentifiedSlice u W t := by
    filter_upwards [hP t, hL t, Lp.coeFn_add (P t) (L t)] with x hx hLx hW
    change u (x,t.val) = (P t + L t : ValueLp D) x
    change u (x,t.val) - F.toFun (x,t.val) = P t x at hx
    rw [hW, Pi.add_apply, ← hx, hLx, sub_add_cancel]
  obtain ⟨F₀, hF₀, hcF₀, hloc⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  obtain ⟨l, hl, hlv, _⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth
      p hD hDb F₀ hF₀ hcF₀
  obtain ⟨z, hz, hzrep⟩ := hzero
  let z₀ (t : Time a c) := FunctionSpaces.ZeroTraceClass.toSobolev p hD (z t.val)
  let r (t : Time a c) := - l t.val
  have hz₀ : MemLp z₀ p.q (timeMeasure a c) :=
    (FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp_memLp'
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hz)
  have hr : MemLp r p.q (timeMeasure a c) :=
    FunctionSpaces.Internal.Evolution.memLp_time_restriction hl.neg p.q
  have hzz : ∀ᵐ t ∂timeMeasure a c, z₀ t ∈ FunctionSpaces.Internal.zeroTraceSubspace p hD :=
    Eventually.of_forall fun t => (z t.val).property
  have hlF (t : Time a c) : ((l t.val).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => F.toFun (x,t.val) := by
    filter_upwards [hlv t.val, ae_restrict_mem hD.measurableSet] with x hx hDx
    exact hx.trans (hloc (x,t.val) ⟨subset_closure hDx, Ioo_subset_Icc_self t.property⟩).eq_of_nhds
  have hrF (t : Time a c) : ((r t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => -F.toFun (x,t.val) := by
    change (-(l t.val).val.fst : Lp ℝ p.q (spatialMeasure D)) =ᵐ[spatialMeasure D] _
    exact (Lp.coeFn_neg (l t.val).val.fst).trans ((hlF t).mono fun _ ht => congrArg Neg.neg ht)
  have hrn : ∀ᵐ t ∂timeMeasure a c, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (r t).val.fst x := by
    filter_upwards with t
    filter_upwards [hrF t, ae_restrict_mem hD.measurableSet] with x hx hDx
    exact hx.symm ▸ neg_nonneg.mpr (hF (x,t.val) ⟨subset_closure hDx, Ioo_subset_Icc_self t.property⟩)
  obtain ⟨w, hw, hwrep⟩ := exists_dirichlet_positivePart_profile_of_nonneg (hb := hDb) hn p z₀ r hz₀ hr hzz hrn
  have hzs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hzrep
  have hwv : ∀ᵐ t ∂timeMeasure a c, (w t).scalarLp =ᵐ[spatialMeasure D]
      fun x => max (u (x,t.val)) 0 := by
    filter_upwards [hwrep, hzs] with t ht hz'
    filter_upwards [ht, hz'.1, hrF t] with x hx hzv hrx
    change (z₀ t).val.fst x = (u - F.toFun) (x,t.val) at hzv
    rw [hx, hzv, hrx]
    simp only [Pi.sub_apply, sub_neg_eq_add, sub_add_cancel]
  have hshared : ∀ᵐ t ∂timeMeasure a c,
      FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' (w t) =
        Lp.posPart (W.interior t - 0) := by
    filter_upwards [hwv] with t ht
    rw [sub_zero]
    apply Lp.ext
    filter_upwards [DirichletSpace.toValueLp_ae hp' (w t), ht, Lp.coeFn_posPart (W.interior t),
      hW (Time.toClosed t)] with x hx hval hpos hW'
    change u (x,t.val) = W.interior t x at hW'
    rw [hx, hval, hpos, hW']
  obtain ⟨g, _, hgrep⟩ := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile
    hD hDb hE
  have hg := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hgrep
  have hco := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hBG)
  have hdle : ∀ᵐ t ∂timeMeasure a c, d t (w t) ≤ 0 := by
    filter_upwards [hdraw, hwv, hg, hco] with t hdt hwt hgt hct
    have hgEq : DirichletSpace.toSobolevContinuousLinearMap (w t) =
        FunctionSpaces.Internal.Replacement.Order.positivePartClass (g t.val) := by
      apply Sobolev.value_injective p hD
      change (w t).scalarLp = (FunctionSpaces.Internal.Replacement.Order.positivePartClass (g t.val)).val.fst
      apply Lp.ext
      filter_upwards [hwt, hgt.1,
        FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (g t.val)]
        with x hwx hgx hpx
      rw [hwx, hpx, hgx]
    have hwg := FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae (g t.val)
    rw [← hgEq, DirichletSpace.toSobolevContinuousLinearMap_snd] at hwg
    rw [hdt]
    rw [neg_nonpos]
    apply integral_nonneg_of_ae
    filter_upwards [hwg, hgt.1, hgt.2, hct] with x hx hgx hgx' hcx
    rw [hx]
    simp only [FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq, hgx, hgx']
    split_ifs
    · exact hcx
    · simp only [Pi.zero_apply, inner_zero_right, le_refl]
  obtain ⟨_, hchain⟩ := FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity
    hp' hac W 0 hd hw hder hshared
  have hWa : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (W (initialTime hac)) 0 = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    change ∀ᵐ x ∂spatialMeasure D, (P (initialTime hac) + L (initialTime hac) : ValueLp D) x ≤ _
    rw [hPa, zero_add]
    filter_upwards [hL (initialTime hac), ae_restrict_mem hD.measurableSet,
      Lp.coeFn_zero (E := ℝ) (p := 2) (μ := spatialMeasure D)] with x hx hDx hzero'
    rw [← hx, hzero']
    exact hF _ ⟨subset_closure hDx, (initialTime hac).property⟩
  have hWle (t : ClosedTime a c) : ∀ᵐ x ∂spatialMeasure D, u (x,t.val) ≤ 0 := by
    have hinc := hchain (initialTime hac) t t.property.1
    rw [hWa, sub_zero] at hinc
    have ht : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (W t) 0 = 0 :=
      le_antisymm (hinc.trans_le (integral_nonpos_of_ae (ae_mono Measure.restrict_le_self hdle)))
        (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _)
    filter_upwards [(PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp ht,
      hW t, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := spatialMeasure D)] with x hx hu' hzero'
    rwa [← hu', hzero'] at hx
  have hs : ∀ᵐ t ∂volume.restrict (Ioo a c), ∀ᵐ x ∂spatialMeasure D, u (x,t) ≤ 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht =>
      hWle ⟨t, Ioo_subset_Icc_self ht⟩)
  have hum : AEStronglyMeasurable u (cylinderMeasure D a c) := hE.value_memLp.aestronglyMeasurable
  let V := hum.mk u
  have hV : u =ᵐ[cylinderMeasure D a c] V := hum.ae_eq_mk
  have hsec := FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hV
  have hVs : ∀ᵐ t ∂volume.restrict (Ioo a c), ∀ᵐ x ∂spatialMeasure D, V (x,t) ≤ 0 := by
    filter_upwards [hs, hsec] with t ht he
    filter_upwards [ht, he] with x hx hxe
    exact hxe ▸ hx
  have hVm : MeasurableSet {z | V z ≤ 0} :=
    measurableSet_le hum.stronglyMeasurable_mk.measurable measurable_const
  have hVle : ∀ᵐ z ∂cylinderMeasure D a c, V z ≤ 0 :=
    (Measure.ae_prod_iff_ae_ae hVm).mpr ((Measure.ae_ae_comm hVm).mpr hVs)
  rw [← cylinder_measure_eq_restrict]
  filter_upwards [hVle, hV] with x hx he
  exact he.symm ▸ hx


/-- The order on the smooth data passes to the two actual homogeneous paths. -/
private theorem stopped_dirichlet_order {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    {u v : Space n × ℝ → ℝ} {Gu Gv : Space n × ℝ → HilbertVec n}
    (F H : PParabolic.Existence.Replacement.SmoothLifting D a c)
    (hFH : ∀ z ∈ closure D ×ˢ Icc a c, F.toFun z ≤ H.toFun z)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u Gu)
    (hv : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) v Gv)
    (hu₀ : HasZeroLateralProfileOn p hD (Ioo a c)
      (u - F.toFun) (Gu - testSpatialGradient F.toFun))
    (hv₀ : HasZeroLateralProfileOn p hD (Ioo a c)
      (v - H.toFun) (Gv - testSpatialGradient H.toFun))
    (Pu Pv : HPath D a c)
    (hPu : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (u - F.toFun) Pu t)
    (hPv : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (v - H.toFun) Pv t)
    (hPua : Pu (initialTime hac) = 0) (hPva : Pv (initialTime hac) = 0) :
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a c), u z ≤ v z := by
  let hp' := (isEnergyExponent_iff n p).mp (hp.isEnergyExponent hn p)
  let J : PParabolic.Existence.Replacement.SmoothLifting D a c :=
    ⟨F.toFun - H.toFun, F.neighborhood ∩ H.neighborhood, F.isOpen.inter H.isOpen,
      fun z hz => ⟨F.contains hz, H.contains hz⟩,
      (F.smooth.mono inter_subset_left).sub (H.smooth.mono inter_subset_right)⟩
  have hJ : ∀ z ∈ closure D ×ˢ Icc a c, J.toFun z ≤ 0 :=
    fun z hz => sub_nonpos.mpr (hFH z hz)
  have hJG (z : Space n × ℝ) (hz : z ∈ closure D ×ˢ Icc a c) :
      testSpatialGradient J.toFun z =
        testSpatialGradient F.toFun z - testSpatialGradient H.toFun z := by
    have hFz := F.smooth.contDiffAt (F.isOpen.mem_nhds (F.contains hz))
    have hHz := H.smooth.contDiffAt (H.isOpen.mem_nhds (H.contains hz))
    change testSpatialGradient (F.toFun - H.toFun) z = _
    apply PiLp.ext
    intro i
    unfold testSpatialGradient
    rw [fderiv_sub (hFz.differentiableAt (by simp)) (hHz.differentiableAt (by simp))]
    rfl
  have hzero : HasZeroLateralProfileOn p hD (Ioo a c)
      (u - v - J.toFun) (Gu - Gv - testSpatialGradient J.toFun) := by
    obtain ⟨zu, hzu, hzUr⟩ := hu₀
    obtain ⟨zv, hzv, hzVr⟩ := hv₀
    refine ⟨zu - zv, hzu.sub hzv, ?_⟩
    filter_upwards [hzUr, hzVr, ae_restrict_mem (measurableSet_Ioo (a := a) (b := c))]
      with t hut hvt ht
    constructor
    · change ((zu t).val.fst - (zv t).val.fst : Lp ℝ p.q (spatialMeasure D)) =ᵐ[spatialMeasure D] _
      filter_upwards [Lp.coeFn_sub (zu t).val.fst (zv t).val.fst, hut.1, hvt.1] with x hx hux hvx
      rw [hx, Pi.sub_apply, hux, hvx]
      change (u (x,t) - F.toFun (x,t)) - (v (x,t) - H.toFun (x,t)) =
        (u (x,t) - v (x,t)) - (F.toFun (x,t) - H.toFun (x,t))
      ring
    · change ((zu t).val.snd - (zv t).val.snd : Lp (HilbertVec n) p.q (spatialMeasure D)) =ᵐ[spatialMeasure D] _
      filter_upwards [Lp.coeFn_sub (zu t).val.snd (zv t).val.snd, hut.2, hvt.2,
        ae_restrict_mem hD.measurableSet] with x hx hux hvx hDx
      rw [hx, Pi.sub_apply, hux, hvx]
      simp only [Pi.sub_apply, hJG (x,t) ⟨subset_closure hDx, Ioo_subset_Icc_self ht⟩]
      abel
  obtain ⟨Eu, _⟩ := stopped_dirichlet_path_binding hn p hp (ν := ν) (Λ := Λ) A hD hDb hac
    ⟨F.neighborhood, F.isOpen, F.contains, F.smooth⟩ hu hu₀ Pu hPu
  obtain ⟨Ev, _⟩ := stopped_dirichlet_path_binding hn p hp (ν := ν) (Λ := Λ) A hD hDb hac
    ⟨H.neighborhood, H.isOpen, H.contains, H.smooth⟩ hv hv₀ Pv hPv
  obtain ⟨Lu, hLu⟩ := PParabolic.Existence.Internal.Replacement.exists_lifting_HPath hD hDb F
  obtain ⟨Lv, hLv⟩ := PParabolic.Existence.Internal.Replacement.exists_lifting_HPath hD hDb H
  have hsU (t : ClosedTime a c) :
      PParabolic.Coefficient.IsIdentifiedSlice (u - 0) (Pu + Lu) t := by
    filter_upwards [hPu t, hLu t, Lp.coeFn_add (Pu t) (Lu t)] with x hx hLx hW
    change (u (x,t.val) - 0) = (Pu t + Lu t : ValueLp D) x
    rw [sub_zero]
    change u (x,t.val) - F.toFun (x,t.val) = Pu t x at hx
    rw [hW, Pi.add_apply, ← hx, hLx, sub_add_cancel]
  have hsV (t : ClosedTime a c) :
      PParabolic.Coefficient.IsIdentifiedSlice (v - 0) (Pv + Lv) t := by
    filter_upwards [hPv t, hLv t, Lp.coeFn_add (Pv t) (Lv t)] with x hx hLx hW
    change (v (x,t.val) - 0) = (Pv t + Lv t : ValueLp D) x
    rw [sub_zero]
    change v (x,t.val) - H.toFun (x,t.val) = Pv t x at hx
    rw [hW, Pi.add_apply, ← hx, hLx, sub_add_cancel]
  obtain ⟨du, hdu, hderU, hdrU⟩ :=
    dirichlet_increment_derivative hn p (hp.isEnergyExponent hn p) (ν := ν) (Λ := Λ) A hD hDb
      (F := 0) contDiff_const HasCompactSupport.zero Eu.gradient_memLp hu (Pu + Lu) hsU
  obtain ⟨dv, hdv, hderV, hdrV⟩ :=
    dirichlet_increment_derivative hn p (hp.isEnergyExponent hn p) (ν := ν) (Λ := Λ) A hD hDb
      (F := 0) contDiff_const HasCompactSupport.zero Ev.gradient_memLp hv (Pv + Lv) hsV
  let d := fun t => du t - dv t
  have hd : MemLp d p.dual.q (timeMeasure a c) := hdu.sub hdv
  have hder : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb
      hp' ((Pu - Pv) + (Lu - Lv)) d := by
    rw [show (Pu - Pv) + (Lu - Lv) = (Pu + Lu) - (Pv + Lv) by abel]
    exact hderU.sub hp' hderV hdu hdv
  have hP (t : ClosedTime a c) :
      PParabolic.Coefficient.IsIdentifiedSlice (u - v - J.toFun) (Pu - Pv) t := by
    filter_upwards [hPu t, hPv t, Lp.coeFn_sub (Pu t) (Pv t)] with x hux hvx hx
    change (u (x,t.val) - v (x,t.val)) - (F.toFun (x,t.val) - H.toFun (x,t.val)) =
      (Pu t - Pv t : ValueLp D) x
    change u (x,t.val) - F.toFun (x,t.val) = Pu t x at hux
    change v (x,t.val) - H.toFun (x,t.val) = Pv t x at hvx
    rw [hx, Pi.sub_apply, ← hux, ← hvx]
    ring
  have hL (t : ClosedTime a c) :
      (fun x => J.toFun (x,t.val)) =ᵐ[spatialMeasure D] (Lu - Lv) t := by
    filter_upwards [hLu t, hLv t, Lp.coeFn_sub (Lu t) (Lv t)] with x hux hvx hx
    change F.toFun (x,t.val) - H.toFun (x,t.val) = (Lu t - Lv t : ValueLp D) x
    rw [hx, Pi.sub_apply, hux, hvx]
  let B (z : Space n × ℝ) := A z (Gu z) - A z (Gv z)
  have hBG : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ inner ℝ (B z) ((Gu - Gv) z) := by
    rw [cylinder_measure_eq_restrict]
    filter_upwards [ae_mono Measure.restrict_le_self
      (IsPStructure.strictMono (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz
    by_cases h : Gu z = Gv z
    · simp [B, Pi.sub_apply, h]
    · exact (hz _ _ h).le
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hfluxU := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (PParabolic.Analysis.Internal.ae_memLp_sections p.dual
      (max_memLp_flux (ν := ν) (Λ := Λ) A Eu.gradient_memLp))
  have hfluxV := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (PParabolic.Analysis.Internal.ae_memLp_sections p.dual
      (max_memLp_flux (ν := ν) (Λ := Λ) A Ev.gradient_memLp))
  have hdraw : ∀ᵐ t ∂timeMeasure a c, ∀ w : DirichletSpace hn p hD hDb,
      d t w = -(∫ x, inner ℝ (B (x,t.val)) (w.gradientLp x) ∂spatialMeasure D) := by
    filter_upwards [hdrU, hdrV, hfluxU, hfluxV] with t heu hev hfu hfv
    intro w
    have htimezero : testTimeDerivative (0 : Space n × ℝ → ℝ) = 0 := by
      ext z
      simp [testTimeDerivative]
    have hiu := PParabolic.Analysis.Internal.integrable_dual_inner p hfu (Lp.memLp w.gradientLp)
    have hiv := PParabolic.Analysis.Internal.integrable_dual_inner p hfv (Lp.memLp w.gradientLp)
    change du t w - dv t w = _
    rw [heu w, hev w, htimezero]
    simp only [Pi.zero_apply, neg_zero, zero_mul, integral_zero, zero_sub, B, inner_sub_left]
    rw [integral_sub hiu hiv]
    ring
  have hE := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient hD hDb Eu Ev
  have hPa : (Pu - Pv) (initialTime hac) = 0 := by
    change Pu (initialTime hac) - Pv (initialTime hac) = 0
    rw [hPua, hPva, sub_zero]
  have horder := dirichlet_nonpos_of_ordered_balance hn p hp hD hDb hac J hJ hE hBG
    hzero (Pu - Pv) hP hPa (Lu - Lv) hL d hd hder hdraw
  exact horder.mono fun z hz => sub_nonpos.mp hz

/-- The order on the two smooth lifts bounds the solution difference by the same shift. -/
private theorem stopped_dirichlet_one_sided_shift {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    {u v : Space n × ℝ → ℝ} {Gu Gv : Space n × ℝ → HilbertVec n}
    (F H : PParabolic.Existence.Replacement.SmoothLifting D a c) (k : ℝ)
    (hFH : ∀ z ∈ closure D ×ˢ Icc a c, F.toFun z - H.toFun z ≤ k)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u Gu)
    (hv : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) v Gv)
    (hu₀ : HasZeroLateralProfileOn p hD (Ioo a c)
      (u - F.toFun) (Gu - testSpatialGradient F.toFun))
    (hv₀ : HasZeroLateralProfileOn p hD (Ioo a c)
      (v - H.toFun) (Gv - testSpatialGradient H.toFun))
    (Pu Pv : HPath D a c)
    (hPu : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (u - F.toFun) Pu t)
    (hPv : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (v - H.toFun) Pv t)
    (hPua : Pu (initialTime hac) = 0) (hPva : Pv (initialTime hac) = 0) :
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a c), u z - v z ≤ k := by
  let J : PParabolic.Existence.Replacement.SmoothLifting D a c :=
    ⟨fun z => F.toFun z - k, F.neighborhood, F.isOpen, F.contains, F.smooth.sub contDiffOn_const⟩
  let w (z : Space n × ℝ) := u z - k
  have hw : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) w Gu :=
    by simpa only [w, sub_eq_add_neg] using hu.add_const (-k)
  have heq : w - J.toFun = u - F.toFun := by
    funext z
    change (u z - k) - (F.toFun z - k) = u z - F.toFun z
    ring
  have hG : testSpatialGradient J.toFun = testSpatialGradient F.toFun := by
    funext z
    unfold testSpatialGradient
    change HilbertVec.ofVec (fun i => (fderiv ℝ (fun y => F.toFun y - k) z)
      (FunctionSpaces.Internal.basisVec i, 0)) = _
    rw [fderiv_sub_const]
  have hw₀ : HasZeroLateralProfileOn p hD (Ioo a c)
      (w - J.toFun) (Gu - testSpatialGradient J.toFun) := by
    rwa [heq, hG]
  have hPw (t : ClosedTime a c) : PParabolic.Coefficient.IsIdentifiedSlice (w - J.toFun) Pu t := by
    rw [heq]
    exact hPu t
  have ho : ∀ z ∈ closure D ×ˢ Icc a c, J.toFun z ≤ H.toFun z :=
    fun z hz => sub_le_comm.mp (hFH z hz)
  have hae := stopped_dirichlet_order hn p hp (ν := ν) (Λ := Λ) A hD hDb hac J H ho
    hw hv hw₀ hv₀ Pu Pv hPw hPv hPua hPva
  exact hae.mono fun _ hz => sub_le_comm.mp hz

/-- Individual boundary control and sup-norm contraction give uniform control on a
bounded equicontinuous family of traces on the compact closed cylinder. -/
private theorem uniform_boundary_control_of_contraction
    {X : Type*} [MetricSpace X] {C S : Set X} (hC : IsCompact C) (hSC : S ⊆ C)
    (F v : ℕ → X → ℝ) (hF : ∀ j, ContinuousOn (F j) C)
    (M : ℝ) (hbound : ∀ j z, z ∈ C → |F j z| ≤ M)
    (hmod : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ j z z', z ∈ C → z' ∈ C → dist z z' < r → |F j z - F j z'| ≤ ε)
    (hcontract : ∀ i j k, (∀ z ∈ C, |F i z - F j z| ≤ k) → ∀ z ∈ C, |v i z - v j z| ≤ k)
    (hind : ∀ j ζ, ζ ∈ S → ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ z ∈ C, dist z ζ < r → |v j z - F j ζ| ≤ ε) :
    ∀ ζ ∈ S, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ j z, z ∈ C → dist z ζ < r → |v j z - F j ζ| ≤ ε := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let f (j : ℕ) : C →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => F j z, continuousOn_iff_continuous_domRestrict.mp (hF j)⟩
  have heq₀ : UniformEquicontinuous (fun j (z : C) => f j z) := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro e he
    obtain ⟨r, hr, hm⟩ := hmod (e / 2) (half_pos he)
    exact ⟨r, hr, fun x y hxy j => (by
      rw [Real.dist_eq]
      exact (hm j x y x.property y.property hxy).trans_lt (half_lt_self he))⟩
  have heq : Equicontinuous ((↑) : range f → C → ℝ) := by
    have hcompat : ((↑) : range f → C → ℝ) =
        (fun j z => f j z) ∘ (fun g : range f => g.property.choose) := by
      funext g z
      exact (congrArg (fun w : C →ᵇ ℝ => w z) g.property.choose_spec).symm
    rw [hcompat]
    exact heq₀.equicontinuous.comp _
  have hcompact := BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc
    (range f) (by
      rintro _ x ⟨j, rfl⟩
      exact abs_le.mp (hbound j x x.property)) heq
  intro ζ hζ ε hε
  let e := ε / 8
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨T, hTs, hTf, hTc⟩ := hcompact.finite_cover_balls he
  have hcent (g : T) : ∃ j, dist g.val (f j) < e := by
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp (hTs g.property) e he
    exact ⟨j, hj⟩
  choose i hi using hcent
  choose δ hδ using fun g : T => hind (i g) ζ hζ e he
  obtain ⟨g₀, hg₀, _⟩ := mem_iUnion₂.mp (hTc (subset_closure (mem_range_self 0)))
  let : Fintype T := hTf.fintype
  obtain ⟨gmin, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset T) δ
    ⟨⟨g₀, hg₀⟩, Finset.mem_univ _⟩
  refine ⟨δ gmin, (hδ gmin).1, ?_⟩
  intro j z hz hdist
  obtain ⟨g, hg, hj⟩ := mem_iUnion₂.mp (hTc (subset_closure (mem_range_self j)))
  let g' : T := ⟨g, hg⟩
  have hclose : dist (f j) (f (i g')) ≤ e + e :=
    (dist_triangle (f j) g (f (i g'))).trans (add_le_add hj.le (hi g').le)
  have hdata (y : X) (hy : y ∈ C) : |F j y - F (i g') y| ≤ e + e := by
    exact (Real.dist_eq _ _) ▸ (BoundedContinuousFunction.dist_le
      (add_nonneg he.le he.le)).mp hclose ⟨y, hy⟩
  have hv := hcontract j (i g') (e + e) hdata z hz
  have hf := hdata ζ (hSC hζ)
  have hiζ := (hδ g').2 z hz (hdist.trans_le (hmin g' (Finset.mem_univ _)))
  rw [← Real.dist_eq] at hv hf hiζ ⊢
  have ht := dist_triangle4 (v j z) (v (i g') z) (F (i g') ζ) (F j ζ)
  rw [dist_comm (F (i g') ζ)] at ht
  exact ht.trans (by dsimp [e] at *; linarith only [hε, hv, hf, hiζ])

/-- On either boundary carrier it suffices to obtain continuous interior representatives
and the essential boundary estimate for each individual smooth datum. -/
private theorem stopped_dirichlet_control_of_individual {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    (S : Set (Space n × ℝ)) (hS : S ⊆ closure D ×ˢ Icc a c)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a c)
    (u w : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n)
    (P : ℕ → HPath D a c)
    (M : ℝ) (hbound : ∀ j z, z ∈ closure D ×ˢ Icc a c → |(F j).toFun z| ≤ M)
    (hmod : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ j z z',
      z ∈ closure D ×ˢ Icc a c → z' ∈ closure D ×ˢ Icc a c → dist z z' < r →
      |(F j).toFun z - (F j).toFun z'| ≤ ε)
    (henergy : ∀ j,
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) (u j) (G j) ∧
      HasZeroLateralProfileOn p hD (Ioo a c) (u j - (F j).toFun)
        (G j - testSpatialGradient (F j).toFun) ∧
      (∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (u j - (F j).toFun) (P j) t) ∧
      P j (initialTime hac) = 0)
    (hw : ∀ j, ContinuousOn (w j) (spaceTimeCylinder D a c))
    (hwu : ∀ j, w j =ᵐ[volume.restrict (spaceTimeCylinder D a c)] u j)
    (hess : ∀ j ζ, ζ ∈ S → ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a c ∩ Metric.ball ζ r),
        |u j z - (F j).toFun ζ| ≤ ε) :
    ∃ v : ℕ → Space n × ℝ → ℝ,
      (∀ j, v j =ᵐ[volume.restrict (spaceTimeCylinder D a c)] u j) ∧
      (∀ j, ContinuousOn (v j) (spaceTimeCylinder D a c)) ∧
      ∀ ζ ∈ S, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
        ∀ j z, z ∈ closure D ×ˢ Icc a c → dist z ζ < r → |v j z - (F j).toFun ζ| ≤ ε := by
  classical
  let Q := spaceTimeCylinder D a c
  let C := closure D ×ˢ Icc a c
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hC : IsCompact C := hDb.isCompact_closure.prod isCompact_Icc
  have hF (j : ℕ) : ContinuousOn (F j).toFun C :=
    (F j).smooth.continuousOn.mono (F j).contains
  let v (j : ℕ) := Q.piecewise (w j) (F j).toFun
  have hvQ (j : ℕ) : EqOn (v j) (w j) Q := fun z hz => if_pos hz
  have hvu (j : ℕ) : v j =ᵐ[volume.restrict Q] u j := by
    filter_upwards [ae_restrict_mem hQ.measurableSet, hwu j] with z hz hwu'
    exact (hvQ j hz).trans hwu'
  have hv (j : ℕ) : ContinuousOn (v j) Q := (hw j).congr (hvQ j)
  have ae_to_pointwise {V : Set (Space n × ℝ)} (hV : IsOpen V)
      {f : Space n × ℝ → ℝ} (hf : ContinuousOn f V) {k : ℝ}
      (hle : ∀ᵐ z ∂volume.restrict V, f z ≤ k) :
      ∀ z ∈ V, f z ≤ k := by
    have hclip : (fun z => min (f z) k) =ᵐ[volume.restrict V] f :=
      hle.mono (fun _ hz => min_eq_left hz)
    intro z hz
    exact (Measure.eqOn_open_of_ae_eq hclip hV (hf.inf continuousOn_const) hf hz).symm.trans_le
      (min_le_right _ _)
  have hcontract (i j : ℕ) (k : ℝ) (hk : ∀ z ∈ C, |(F i).toFun z - (F j).toFun z| ≤ k) :
      ∀ z ∈ C, |v i z - v j z| ≤ k := by
    obtain ⟨hui, hzi, hPi, hPia⟩ := henergy i
    obtain ⟨huj, hzj, hPj, hPja⟩ := henergy j
    have h₁ := stopped_dirichlet_one_sided_shift hn p hp (ν := ν) (Λ := Λ) A hD hDb hac (F i)
      (F j) k (fun z hz => (abs_le.mp (hk z hz)).2) hui huj hzi hzj (P i) (P j) hPi hPj hPia hPja
    have h₂ := stopped_dirichlet_one_sided_shift hn p hp (ν := ν) (Λ := Λ) A hD hDb hac (F j)
      (F i) k (fun z hz => (abs_le.mp ((abs_sub_comm ((F j).toFun z) ((F i).toFun z)).trans_le (hk z hz))).2)
      huj hui hzj hzi (P j) (P i) hPj hPi hPja hPia
    have hae : ∀ᵐ z ∂volume.restrict Q, |v i z - v j z| ≤ k := by
      filter_upwards [h₁, h₂, hvu i, hvu j] with z hi hj hvi hvj
      rw [hvi, hvj, abs_le]
      exact ⟨by linarith only [hj], hi⟩
    intro z hz
    by_cases hzQ : z ∈ Q
    · exact ae_to_pointwise hQ ((hv i).sub (hv j)).abs hae z hzQ
    · simpa only [v, piecewise_eq_of_notMem Q _ _ hzQ] using hk z hz
  have hind (j : ℕ) (ζ : Space n × ℝ) (hζ : ζ ∈ S) (ε : ℝ) (hε : 0 < ε) :
      ∃ r : ℝ, 0 < r ∧ ∀ z ∈ C, dist z ζ < r → |v j z - (F j).toFun ζ| ≤ ε := by
    obtain ⟨r₁, hr₁, hm⟩ := hmod ε hε
    obtain ⟨r₂, hr₂, he⟩ := hess j ζ hζ ε hε
    let V := Q ∩ Metric.ball ζ r₂
    have hV : IsOpen V := hQ.inter Metric.isOpen_ball
    have hAE : v j =ᵐ[volume.restrict V] u j :=
      (hvu j).filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))
    have hboundV : ∀ᵐ z ∂volume.restrict V, |v j z - (F j).toFun ζ| ≤ ε := by
      filter_upwards [hAE, he] with z hz hb
      rwa [hz]
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz hdist => ?_⟩
    by_cases hzQ : z ∈ Q
    · exact ae_to_pointwise hV (((hv j).mono inter_subset_left).sub continuousOn_const).abs
        hboundV z ⟨hzQ, hdist.trans_le (min_le_right _ _)⟩
    · rw [show v j z = (F j).toFun z from if_neg hzQ]
      exact hm j z ζ hz (hS hζ) (hdist.trans_le (min_le_left _ _))
  exact ⟨v, hvu, hv, uniform_boundary_control_of_contraction hC hS (fun j => (F j).toFun) v hF
    M hbound hmod hcontract hind⟩


/-- The nonnegative levels of the actual zero-trace increment are valid energy
tests on the entire original cylinder, with zero incoming energy. -/
private theorem stopped_dirichlet_increment_level {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDL : Analysis.HasLipschitzBoundary D) {a c : ℝ} (hac : a < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G)
    (hzero : HasZeroLateralProfileOn p hD (Ioo a c)
      (u - F.toFun) (G - testSpatialGradient F.toFun))
    (P : HPath D a c)
    (hP : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (u - F.toFun) P t)
    (hPa : P (initialTime hac) = 0)
    (k : ℝ) (hk : 0 ≤ k) :
    ∃ (κ : ValueLp D) (w : Time a c → DirichletSpace hn p hD hDb)
      (d : Time a c → DirichletDual hn p hD hDb),
      (κ =ᵐ[spatialMeasure D] fun _ => k) ∧
      MemLp w p.q (timeMeasure a c) ∧
      (∀ᵐ t ∂timeMeasure a c, (∀ᵐ x ∂spatialMeasure D,
        (w t).scalarLp x = max (u (x,t.val) - F.toFun (x,t.val) - k) 0 ∧
        (w t).gradientLp x =
          if k < u (x,t.val) - F.toFun (x,t.val) then
            G (x,t.val) - testSpatialGradient F.toFun (x,t.val) else 0)) ∧
      (∀ᵐ t ∂timeMeasure a c,
        d t (w t) = (∫ x, -testTimeDerivative F.toFun (x,t.val) * (w t).scalarLp x ∂spatialMeasure D) -
          (∫ x, inner ℝ (A (x,t.val) (G (x,t.val))) ((w t).gradientLp x) ∂spatialMeasure D)) ∧
      Integrable (fun t => d t (w t)) (timeMeasure a c) ∧
      ∀ t : ClosedTime a c, PParabolic.Analysis.Internal.Analysis.positivePartEnergy (P t) κ =
        ∫ τ, d τ (w τ) ∂timeSliceMeasure (initialTime hac) t := by
  classical
  let hp' := (isEnergyExponent_iff n p).mp (hp.isEnergyExponent hn p)
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hkLp : MemLp (fun _ : Space n => k) 2 (spatialMeasure D) := memLp_const k
  let κ := hkLp.toLp _
  have hκ : (κ : Space n → ℝ) =ᵐ[spatialMeasure D] fun _ => k := hkLp.coeFn_toLp
  obtain ⟨_, d, hd, hder, hdraw⟩ := stopped_dirichlet_path_binding hn p hp (ν := ν) (Λ := Λ)
    A hD hDb hac ⟨F.neighborhood, F.isOpen, F.contains, F.smooth⟩ hu hzero P hP
  obtain ⟨C, hCv, hCg, _⟩ := Wiener.Replacement.exists_unit_sobolevClass hn p hD hDb hDL
  obtain ⟨z, hz, hzrep⟩ := hzero
  let Z (t : Time a c) := FunctionSpaces.ZeroTraceClass.toSobolev p hD (z t.val)
  have hZ : MemLp Z p.q (timeMeasure a c) :=
    (FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp_memLp'
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hz)
  let r : Sobolev p hD := k • C
  have hrv : ((r.val.fst : Lp ℝ p.q (spatialMeasure D)) : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun _ => k := by
    change (↑(k • C.val.fst) : Space n → ℝ) =ᵐ[spatialMeasure D] _
    filter_upwards [Lp.coeFn_smul k C.val.fst, hCv] with x hx hCx
    rw [hx, Pi.smul_apply, hCx, smul_eq_mul, mul_one]
  have hrg : ((r.val.snd : Lp (HilbertVec n) p.q (spatialMeasure D)) : Space n → HilbertVec n)
      =ᵐ[spatialMeasure D] 0 := by
    change (↑(k • C.val.snd) : Space n → HilbertVec n) =ᵐ[spatialMeasure D] _
    filter_upwards [Lp.coeFn_smul k C.val.snd, hCg] with x hx hCx
    rw [hx, Pi.smul_apply, hCx, smul_zero, Pi.zero_apply]
  obtain ⟨w, hw, hwrep⟩ :=
    exists_dirichlet_positivePart_profile_of_nonneg (hb := hDb) hn p Z (fun _ => r) hZ
      (memLp_const r) (Eventually.of_forall fun t => (z t.val).property)
      (Eventually.of_forall fun _ => hrv.mono fun _ hx => hx.symm ▸ hk)
  have hzs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hzrep
  have hwv : ∀ᵐ t ∂timeMeasure a c, (w t).scalarLp =ᵐ[spatialMeasure D]
      fun x => max (u (x,t.val) - F.toFun (x,t.val) - k) 0 := by
    filter_upwards [hwrep, hzs] with t ht hz'
    filter_upwards [ht, hz'.1, hrv] with x hx hzv hrx
    change (Z t).val.fst x = (u - F.toFun) (x,t.val) at hzv
    rw [hx, hzv, hrx]
    rfl
  have hwg : ∀ᵐ t ∂timeMeasure a c, ∀ᵐ x ∂spatialMeasure D,
      (w t).gradientLp x =
        if k < u (x,t.val) - F.toFun (x,t.val) then
          G (x,t.val) - testSpatialGradient F.toFun (x,t.val) else 0 := by
    filter_upwards [hwrep, hzs] with t ht hz'
    let Y := Z t - r
    have hgEq : DirichletSpace.toSobolevContinuousLinearMap (w t) =
        FunctionSpaces.Internal.Replacement.Order.positivePartClass Y := by
      apply Sobolev.value_injective p hD
      change (w t).scalarLp = (FunctionSpaces.Internal.Replacement.Order.positivePartClass Y).val.fst
      apply Lp.ext
      filter_upwards [ht, FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae Y,
        Lp.coeFn_sub (Z t).val.fst r.val.fst] with x hwx hpx hYx
      change Y.val.fst x = _ at hYx
      rw [hwx, hpx, hYx, Pi.sub_apply]
    have hgrad := FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae Y
    rw [← hgEq, DirichletSpace.toSobolevContinuousLinearMap_snd] at hgrad
    filter_upwards [hgrad, Lp.coeFn_sub (Z t).val.fst r.val.fst, Lp.coeFn_sub (Z t).val.snd r.val.snd,
      hz'.1, hz'.2, hrv, hrg] with x hx hy hg hzv hzg hkv hkg
    change Y.val.fst x = _ at hy
    change Y.val.snd x = _ at hg
    change (Z t).val.fst x = _ at hzv
    change (Z t).val.snd x = _ at hzg
    simp only [Pi.sub_apply, hzv, hkv] at hy
    simp only [Pi.sub_apply, hzg, hkg, Pi.zero_apply, sub_zero] at hg
    have hmem : x ∈ {y | 0 < Y.val.fst y} ↔ k < u (x,t.val) - F.toFun (x,t.val) := by
      change 0 < Y.val.fst x ↔ _
      rw [hy, sub_pos]
    rw [hx, FunctionSpaces.SobolevTruncation.levelGradient]
    by_cases hlt : k < u (x,t.val) - F.toFun (x,t.val)
    · rw [indicator_of_mem (hmem.mpr hlt), if_pos hlt, hg]
    · rw [indicator_of_notMem (fun hm => hlt (hmem.mp hm)), if_neg hlt]
  have hshared : ∀ᵐ t ∂timeMeasure a c,
      FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' (w t) = Lp.posPart (P.interior t - κ) := by
    filter_upwards [hwv] with t ht
    apply Lp.ext
    filter_upwards [DirichletSpace.toValueLp_ae hp' (w t), ht, Lp.coeFn_posPart (P.interior t - κ),
      hP (Time.toClosed t), Lp.coeFn_sub (P.interior t) κ, hκ] with x hx hval hpos hP' hsub hkx
    change u (x,t.val) - F.toFun (x,t.val) = P.interior t x at hP'
    rw [hx, hval, hpos, hsub, Pi.sub_apply, hkx, hP']
  obtain ⟨hi, hchain⟩ := FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity
    hp' hac P κ hd hw hder hshared
  have hstart : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (P (initialTime hac)) κ = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    rw [hPa]
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := spatialMeasure D), hκ]
      with x hx hκx
    rw [hx, hκx]
    exact hk
  refine ⟨κ, w, d, hκ, hw, ?_, hdraw.mono (fun t ht => ht (w t)), hi, ?_⟩
  · filter_upwards [hwv, hwg] with t hvt hgt
    exact hvt.and hgt
  · intro t
    have ht := hchain (initialTime hac) t t.property.1
    rwa [hstart, sub_zero] at ht


/-- A bounded additive gradient lift gives the coercivity with a constant defect
required by the abstract Rothe operator, keeping the original flux at the lift. -/
private theorem unshifted_lift_field_bounds {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsPStructure p ν Λ A] {M : ℝ} (hM : 0 ≤ M) :
    ∃ c B : ℝ, 0 < c ∧ 0 ≤ B ∧ ∀ᵐ z, ∀ a J : HilbertVec n, ‖a‖ ≤ M →
      ‖A z (a + J)‖ ≤ Λ * (M + ‖J‖) ^ (p.val - 1) ∧
        c * ‖J‖ ^ p.val - B ≤ inner ℝ (A z (a + J)) J := by
  have hν := IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hΛ := IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  let R := max 1 (max M (2 * Λ * M / ν))
  let c := (ν / 2) / ((2 : ℝ) ^ p.val)
  let B := c * (R + M) ^ p.val + Λ * R ^ (p.val - 1) * M
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hRM : M ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hc : 0 < c := by dsimp [c]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨c, B, hc, hB, ?_⟩
  filter_upwards [IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A),
    IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)] with z hG hC
  intro a J ha
  have hp₁ := sub_nonneg.mpr p.one_lt.le
  let y := a + J
  have hy : ‖y‖ ≤ M + ‖J‖ :=
    (norm_add_le a J).trans (add_le_add ha le_rfl)
  refine ⟨(hG y).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hy hp₁) hΛ.le), ?_⟩
  have hJy : ‖J‖ ≤ ‖y‖ + M := by
    have hJ : J = y - a := by dsimp [y]; abel
    calc
      ‖J‖ = ‖y - a‖ := congrArg norm hJ
      _ ≤ ‖y‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ ‖y‖ + M := add_le_add le_rfl ha
  have hcorr : inner ℝ (A z y) a ≤ Λ * ‖y‖ ^ (p.val - 1) * M := calc
    _ ≤ ‖A z y‖ * ‖a‖ := real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul (hG y) ha (norm_nonneg _) (by positivity)
  have hsplit : inner ℝ (A z y) y = inner ℝ (A z y) a + inner ℝ (A z y) J :=
    inner_add_right _ _ _
  have hpair : ν * ‖y‖ ^ p.val - Λ * ‖y‖ ^ (p.val - 1) * M ≤ inner ℝ (A z y) J :=
    sub_le_iff_le_add.mpr (by rw [add_comm]; exact (hC y).trans (hsplit.le.trans (add_le_add hcorr le_rfl)))
  by_cases hRy : R ≤ ‖y‖
  · have hypos := hR.trans_le hRy
    have hJ₂ : ‖J‖ ≤ 2 * ‖y‖ := hJy.trans (by linarith only [hRM.trans hRy])
    have hcJ : c * ‖J‖ ^ p.val ≤ (ν / 2) * ‖y‖ ^ p.val := calc
      _ ≤ c * (2 * ‖y‖) ^ p.val :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hJ₂ p.pos.le) hc.le
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (norm_nonneg _)]
        have h₂ : (2 : ℝ) ^ p.val ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        rw [← mul_assoc, show c * (2 : ℝ) ^ p.val = ν / 2 from div_mul_cancel₀ _ h₂]
    have hRΛ : 2 * Λ * M / ν ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have hΛM : Λ * M ≤ (ν / 2) * ‖y‖ := by
      have hh := (div_le_iff₀ hν).mp (hRΛ.trans hRy)
      linarith only [hh]
    have hpow : ‖y‖ ^ p.val = ‖y‖ ^ (p.val - 1) * ‖y‖ := by
      rw [← Real.rpow_add_one hypos.ne', sub_add_cancel]
    have herr : Λ * ‖y‖ ^ (p.val - 1) * M ≤ (ν / 2) * ‖y‖ ^ p.val := by
      rw [hpow]
      have h := mul_le_mul_of_nonneg_left hΛM (Real.rpow_nonneg hypos.le (p.val - 1))
      calc
        _ = ‖y‖ ^ (p.val - 1) * (Λ * M) := by ring
        _ ≤ ‖y‖ ^ (p.val - 1) * ((ν / 2) * ‖y‖) := h
        _ = _ := by ring
    exact (sub_le_self _ hB).trans (hcJ.trans (by linarith only [hpair, herr]))
  · have hyR : ‖y‖ ≤ R := le_of_not_ge hRy
    have hcJ : c * ‖J‖ ^ p.val ≤ c * (R + M) ^ p.val :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
        (hJy.trans (add_le_add hyR le_rfl)) p.pos.le) hc.le
    have herr : Λ * ‖y‖ ^ (p.val - 1) * M ≤ Λ * R ^ (p.val - 1) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hyR hp₁) hΛ.le) hM
    have hnon : 0 ≤ ν * ‖y‖ ^ p.val := by positivity
    dsimp only [B]
    linarith only [hcJ, herr, hnon, hpair]


/-- The flux defect and the bounded time derivative contribute only on the active
level set of the increment. -/
private theorem increment_level_pair_bound {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hDb : Bornology.IsBounded D)
    {g L flux J : Space n → HilbertVec n} {s y w : Space n → ℝ}
    (c B T M : ℝ) (hT : 0 ≤ T) (k : ℝ)
    (hJ : MemLp J p.q (spatialMeasure D)) (hw : MemLp w p.q (spatialMeasure D))
    (hf : MemLp flux p.dual.q (spatialMeasure D)) (hs : MemLp s p.dual.q (spatialMeasure D))
    (hwm : Measurable w)
    (hco : ∀ᵐ x ∂spatialMeasure D, c * ‖g x - L x‖ ^ p.val - B ≤ inner ℝ (flux x) (g x - L x))
    (hsrc : ∀ᵐ x ∂spatialMeasure D, |s x| ≤ T)
    (hval : ∀ᵐ x ∂spatialMeasure D, w x = max (y x - k) 0 ∧ w x ≤ M ∧
      J x = if k < y x then g x - L x else 0) :
    (∫ x, s x * w x ∂spatialMeasure D) - (∫ x, inner ℝ (flux x) (J x) ∂spatialMeasure D) +
      c * (∫ x, ‖J x‖ ^ p.val ∂spatialMeasure D) ≤
      (B + T * M) * (spatialMeasure D {x | 0 < w x}).toReal := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let E := {x | 0 < w x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hwm
  have hgInt : Integrable (fun x => ‖J x‖ ^ p.val) (spatialMeasure D) :=
    by simpa only [Exponent.q, ENNReal.toReal_ofReal p.pos.le] using hJ.integrable_norm_rpow'
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have htime : Integrable (fun x => s x * w x) (spatialMeasure D) := hs.integrable_mul hw
  have hflux := PParabolic.Analysis.Internal.integrable_dual_inner p hf hJ
  have hdiff : Integrable (fun x => s x * w x - inner ℝ (flux x) (J x)) (spatialMeasure D) :=
    htime.sub hflux
  have hbound : ∀ᵐ x ∂spatialMeasure D, s x * w x - inner ℝ (flux x) (J x) +
      c * ‖J x‖ ^ p.val ≤ E.indicator (fun _ => B + T * M) x := by
    filter_upwards [hco, hsrc, hval] with x hco' hs' hv
    by_cases h : k < y x
    · have hpos : 0 < w x := hv.1.symm ▸ (sub_pos.mpr h).trans_le (le_max_left _ _)
      rw [hv.2.2, if_pos h, indicator_of_mem (show x ∈ E from hpos)]
      have hm : s x * w x ≤ T * M :=
        mul_le_mul ((le_abs_self _).trans hs') hv.2.1 hpos.le hT
      linarith only [hm, hco']
    · have hzero : w x = 0 := hv.1.trans (max_eq_right (sub_nonpos.mpr (le_of_not_gt h)))
      rw [hv.2.2, if_neg h, hzero, indicator_of_notMem (show x ∉ E from by simp [E, hzero])]
      simp [p.pos.ne']
  have hi := integral_mono_ae (hdiff.add (hgInt.const_mul c))
    ((integrable_const (B + T * M)).indicator hE) hbound
  change (∫ x, ((s x * w x - inner ℝ (flux x) (J x)) + c * ‖J x‖ ^ p.val) ∂spatialMeasure D) ≤
    ∫ x, E.indicator (fun _ => B + T * M) x ∂spatialMeasure D at hi
  rw [integral_add hdiff (hgInt.const_mul c), integral_sub htime hflux,
    integral_const_mul, integral_indicator hE, setIntegral_const, smul_eq_mul] at hi
  simpa only [Measure.real, mul_comm ((spatialMeasure D E).toReal)] using hi


/-- The nonnegative levels of one smooth-data increment share a coercive
differential estimate with a right-hand side proportional to the active measure. -/
private theorem stopped_dirichlet_increment_level_estimate {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDL : Analysis.HasLipschitzBoundary D) {a c : ℝ} (hac : a < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G)
    (hzero : HasZeroLateralProfileOn p hD (Ioo a c)
      (u - F.toFun) (G - testSpatialGradient F.toFun))
    (P : HPath D a c)
    (hP : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (u - F.toFun) P t)
    (hPa : P (initialTime hac) = 0)
    (L T M : ℝ) (hL : 0 ≤ L) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hgrad : ∀ᵐ z ∂cylinderMeasure D a c, ‖testSpatialGradient F.toFun z‖ ≤ L)
    (hsource : MemLp (testTimeDerivative F.toFun) p.dual.q (cylinderMeasure D a c))
    (htime : ∀ᵐ z ∂cylinderMeasure D a c, |testTimeDerivative F.toFun z| ≤ T)
    (hval : ∀ᵐ z ∂cylinderMeasure D a c, u z - F.toFun z ≤ M) :
    ∃ (γ C : ℝ), 0 < γ ∧ 0 ≤ C ∧ ∀ k : ℝ, 0 ≤ k →
      ∃ (κ : ValueLp D) (w : Time a c → DirichletSpace hn p hD hDb)
        (d : Time a c → DirichletDual hn p hD hDb),
        (κ =ᵐ[spatialMeasure D] fun _ => k) ∧
        MemLp w p.q (timeMeasure a c) ∧
        (∀ᵐ t ∂timeMeasure a c, ∀ᵐ x ∂spatialMeasure D,
          (w t).scalarLp x = max (u (x,t.val) - F.toFun (x,t.val) - k) 0 ∧
          (w t).gradientLp x =
            if k < u (x,t.val) - F.toFun (x,t.val) then
              G (x,t.val) - testSpatialGradient F.toFun (x,t.val) else 0) ∧
        (∀ᵐ t ∂timeMeasure a c, d t (w t) +
          γ * (∫ x, ‖(w t).gradientLp x‖ ^ p.val ∂spatialMeasure D) ≤
          C * (spatialMeasure D {x | 0 < (w t).scalarLp x}).toReal) ∧
        Integrable (fun t => d t (w t)) (timeMeasure a c) ∧
        ∀ t : ClosedTime a c, PParabolic.Analysis.Internal.Analysis.positivePartEnergy (P t) κ =
          ∫ τ, d τ (w τ) ∂timeSliceMeasure (initialTime hac) t := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨γ, B, hγ, hB, hco⟩ := unshifted_lift_field_bounds p ν Λ A hL
  have hco' : ∀ᵐ z ∂cylinderMeasure D a c,
      γ * ‖G z - testSpatialGradient F.toFun z‖ ^ p.val - B ≤
        inner ℝ (A z (G z)) (G z - testSpatialGradient F.toFun z) := by
    have hm : cylinderMeasure D a c ≤ volume := by
      rw [cylinder_measure_eq_restrict]
      exact Measure.restrict_le_self
    filter_upwards [ae_mono hm hco, hgrad] with z hcz hz
    have h := (hcz (testSpatialGradient F.toFun z) (G z - testSpatialGradient F.toFun z) hz).2
    have heq : testSpatialGradient F.toFun z + (G z - testSpatialGradient F.toFun z) = G z := by abel
    simpa only [heq] using h
  obtain ⟨hE, _⟩ := stopped_dirichlet_path_binding hn p hp (ν := ν) (Λ := Λ)
    A hD hDb hac ⟨F.neighborhood, F.isOpen, F.contains, F.smooth⟩ hu hzero P hP
  have hfs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (PParabolic.Analysis.Internal.ae_memLp_sections p.dual
      (max_memLp_flux (ν := ν) (Λ := Λ) A hE.gradient_memLp))
  have hs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (PParabolic.Analysis.Internal.ae_memLp_sections p.dual hsource.neg)
  have hc' := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hco')
  have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections htime)
  have hv := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hval)
  refine ⟨γ, B + T * M, hγ, add_nonneg hB (mul_nonneg hT hM), ?_⟩
  intro k hk
  obtain ⟨κ, w, d, hκ, hw, hlevel, hd, hi, henergy⟩ :=
    stopped_dirichlet_increment_level hn p hp (ν := ν) (Λ := Λ) A hD hDb hDL hac
      F hu hzero P hP hPa k hk
  refine ⟨κ, w, d, hκ, hw, hlevel, ?_, hi, henergy⟩
  filter_upwards [hfs, hs, hc', ht, hv, hlevel, hd] with t hf hst hct htt hvt hwt hdt
  rw [hdt]
  apply increment_level_pair_bound p hDb γ B T M hT k
    (Lp.memLp (w t).gradientLp) (Lp.memLp (w t).scalarLp) hf hst
    (Lp.stronglyMeasurable (w t).scalarLp).measurable hct
  · exact htt.mono fun _ hx => (abs_neg _).trans_le hx
  · filter_upwards [hvt, hwt] with x hx hwx
    exact ⟨hwx.1, hwx.1.trans_le (max_le (by linarith only [hk, hx]) hM), hwx.2⟩


end DirichletBinding

section LiftedEuler

open PParabolic.FunctionSpaces (DirichletSpace)
open PParabolic.Equation.LocalEnergy.Weak (cylinderMeasure testSpatialGradient testTimeDerivative)
open PParabolic.Analysis.Internal (fluxLpPairing fluxLpPairing_apply integrable_dual_inner)

/-- The literal growth bound survives passage to the two conjugate Lp classes. -/
private theorem norm_coefficient_flux_lp_le {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume)
    (J : Lp (HilbertVec n) p.q μ) (Q : Lp (HilbertVec n) p.dual.q μ)
    (hQ : (Q : Space n × ℝ → HilbertVec n) =ᵐ[μ] fun z => A z (J z)) :
    ‖Q‖ ≤ Λ * ‖J‖ ^ (p.val - 1) := by
  let : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  have hΛ := IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hnorm : eLpNorm Q p.dual.q μ ≤
      ENNReal.ofReal Λ * eLpNorm J p.q μ ^ (p.val - 1) := by
    calc
      _ ≤ eLpNorm (Λ • fun z => Equation.pFlux p (J z)) p.dual.q μ := by
        apply eLpNorm_mono_ae (Lp.aestronglyMeasurable Q)
        filter_upwards [hQ, ae_mono hμ (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))]
          with z hq hz
        rw [hq, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hΛ.le, Equation.Internal.norm_pFlux]
        exact hz (J z)
      _ = _ := by
        rw [eLpNorm_const_smul, Exponent.dual_q, Existence.Internal.eLpNorm_pFlux,
          Real.enorm_of_nonneg hΛ.le]
  have hfinite : ENNReal.ofReal Λ * eLpNorm J p.q μ ^ (p.val - 1) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr p.one_lt.le) (Lp.memLp J).eLpNorm_ne_top)
  simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_ofReal hΛ.le]
    using ENNReal.toReal_mono hfinite hnorm

/-- Taking a spatial gradient constant in time multiplies its Lp norm by the
cell length to the power 1/p, and preserves its actual spatial sections. -/
private theorem exists_constant_gradient_on_cell {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {s t : ℝ} (hst : s < t) :
    ∃ G : DirichletSpace hn p hD hDb →L[ℝ] Lp (HilbertVec n) p.q (cylinderMeasure D s t),
      (∀ u, (G u : Space n × ℝ → HilbertVec n) =ᵐ[cylinderMeasure D s t]
        fun z => u.gradientLp z.1) ∧
      ∀ u, ‖G u‖ = (t - s) ^ (1 / p.val) * ‖u‖ := by
  let ν := volume.restrict (Ioo s t)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  obtain ⟨e, he, _⟩ := FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
    (μ := spatialMeasure D) (ν := ν) (E := HilbertVec n) p
  let G := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Lp.constL p.q ν ℝ).comp
      (DirichletSpace.gradientContinuousLinearMap (hn := hn) (p := p) (ho := hD) (hb := hDb)))
  refine ⟨G, ?_, ?_⟩
  · intro u
    change (e.symm (Lp.const p.q ν u.gradientLp) : Space n × ℝ → HilbertVec n) =ᵐ[_] _
    apply FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      (Lp.aestronglyMeasurable _) ((Lp.aestronglyMeasurable u.gradientLp).comp_fst)
    filter_upwards [he (e.symm (Lp.const p.q ν u.gradientLp)),
      Lp.coeFn_const (p := p.q) (μ := ν) u.gradientLp] with τ hτ hc
    rw [LinearIsometryEquiv.apply_symm_apply, hc] at hτ
    exact hτ.symm
  · intro u
    change ‖e.symm (Lp.const p.q ν u.gradientLp)‖ = _
    rw [LinearIsometryEquiv.norm_map, Lp.norm_const' p.q ν _ p.q_ne_zero p.q_lt_top.ne,
      Exponent.q_toReal, mul_comm]
    rw [show ‖u.gradientLp‖ = ‖u‖ from rfl, show ν.real univ = t - s by
      simp [ν, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hst.le)]]

private theorem norm_flux_lp_pairing_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (p : Exponent) (W : Lp (HilbertVec n) p.dual.q μ) (Z : Lp (HilbertVec n) p.q μ) :
    ‖fluxLpPairing p W Z‖ ≤ ‖W‖ * ‖Z‖ := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let B := innerSL ℝ (E := HilbertVec n)
  have hp : fluxLpPairing p W Z = MeasureTheory.L1.integral (B.holder 1 W Z) := by
    rw [fluxLpPairing_apply, MeasureTheory.L1.integral_eq_integral]
    exact integral_congr_ae (B.coeFn_holder W Z).symm
  rw [hp]
  have hB : ‖B‖ ≤ 1 := norm_innerSL_le ℝ
  have hnorm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (norm_nonneg W)) (norm_nonneg Z)
  exact (MeasureTheory.L1.norm_integral_le _).trans
    ((B.norm_holder_apply_apply_le W Z (r := 1)).trans (by simpa only [one_mul] using hnorm))

/-- The nonautonomous Euler cell uses the average of the actual shifted flux. -/
private theorem exists_lifted_cell_operator {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {s t : ℝ} (hst : s < t) (L : Space n × ℝ → HilbertVec n)
    (hL : MemLp L p.q (cylinderMeasure D s t)) (M c B : ℝ) (hM : 0 ≤ M)
    (hLbound : ∀ᵐ z ∂cylinderMeasure D s t, ‖L z‖ ≤ M)
    (hco : ∀ᵐ z ∂cylinderMeasure D s t, ∀ J : HilbertVec n,
      c * ‖J‖ ^ p.val - B ≤ inner ℝ (A z (L z + J)) J) :
    ∃ K : DirichletSpace hn p hD hDb → DirichletDual hn p hD hDb,
      Continuous K ∧ (∀ u v, 0 ≤ (K u - K v) (u - v)) ∧
      (∀ u v, K u v = (t - s)⁻¹ * ∫ z,
        inner ℝ (A z (L z + u.gradientLp z.1)) (v.gradientLp z.1)
          ∂cylinderMeasure D s t) ∧
      (∀ u, c * ‖u‖ ^ p.val - B * (spatialMeasure D).real univ ≤ K u u) ∧
      ∀ u, ‖K u‖ ≤ Λ * (M * ((spatialMeasure D).real univ) ^ (1 / p.val) + ‖u‖) ^ (p.val - 1) := by
  let μ := cylinderMeasure D s t
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo s t)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((spatialMeasure D).prod (volume.restrict (Ioo s t))))
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  have hμ : μ ≤ volume := by
    rw [show μ = cylinderMeasure D s t from rfl, cylinder_measure_eq_restrict]
    exact Measure.restrict_le_self
  have hνΛ := IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  obtain ⟨G, hG, hGnorm⟩ := exists_constant_gradient_on_cell hn p hD hDb hst
  let LpL := hL.toLp L
  have hm (r : HilbertVec n) : AEStronglyMeasurable (fun z => A z r) μ :=
    ((IsPStructure.measurable (p := p) (ν := ν) (Λ := Λ) (𝒜 := A) r).aestronglyMeasurable)
  have hc : ∀ᵐ z ∂μ, Continuous (A z) :=
    ae_mono hμ (IsPStructure.continuous (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
  have hg : MemLp (fun _ : Space n × ℝ => (0 : ℝ)) p.dual.q μ := memLp_const 0
  have hbound : ∀ᵐ z ∂μ, ∀ J, ‖A z J‖ ≤ Λ * ((fun _ : Space n × ℝ => (0 : ℝ)) z + ‖J‖ ^ (p.val - 1)) := by
    filter_upwards [ae_mono hμ (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))]
      with z hz J
    simpa only [zero_add] using hz J
  let N := PParabolic.Analysis.Internal.vectorNemytskii p A hm hc _ hg Λ hbound
  let J := fun u => LpL + G u
  let Q := fun u => N (J u)
  let P := fluxLpPairing (μ := μ) (n := n) p
  let K : DirichletSpace hn p hD hDb → DirichletDual hn p hD hDb := fun u =>
    (t - s)⁻¹ • (P (Q u)).comp G
  have hQ (u : DirichletSpace hn p hD hDb) :
      (Q u : Space n × ℝ → HilbertVec n) =ᵐ[μ] fun z => A z (L z + u.gradientLp z.1) := by
    filter_upwards [PParabolic.Analysis.Internal.coeFn_vectorNemytskii p A hm hc _ hg Λ hbound (J u),
      Lp.coeFn_add LpL (G u), hL.coeFn_toLp, hG u] with z hq hj hl hgz
    rw [hq]
    congr 1
    change (LpL + G u) z = _
    rw [hj, Pi.add_apply, show LpL z = L z from hl, hgz]
  have hval (u v : DirichletSpace hn p hD hDb) : K u v = (t - s)⁻¹ * ∫ z,
      inner ℝ (A z (L z + u.gradientLp z.1)) (v.gradientLp z.1) ∂μ := by
    change (t - s)⁻¹ * P (Q u) (G v) = _
    apply congrArg ((t - s)⁻¹ * ·)
    rw [fluxLpPairing_apply]
    apply integral_congr_ae
    filter_upwards [hQ u, hG v] with z hq hz
    rw [hq, hz]
  have hh : 0 < t - s := sub_pos.mpr hst
  have hpos : 0 ≤ (t - s)⁻¹ := inv_nonneg.mpr hh.le
  have hcontN : Continuous N := Equation.Internal.vectorNemytskii_continuous p A hm hc _ hg Λ hbound
  have hcontK : Continuous K :=
    (((ContinuousLinearMap.compL ℝ _ _ ℝ).flip G).continuous.comp
      (P.continuous.comp (hcontN.comp (continuous_const.add G.continuous)))).const_smul (t - s)⁻¹
  have hmass : μ.real univ = (spatialMeasure D).real univ * (t - s) := by
    change ((spatialMeasure D).prod (volume.restrict (Ioo s t))).real univ = _
    rw [measureReal_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def]
    simp [Real.volume_Ioo, ENNReal.toReal_ofReal hh.le]
  refine ⟨K, hcontK, ?_, hval, ?_, ?_⟩
  · intro u v
    change 0 ≤ (t - s)⁻¹ * P (Q u) (G (u - v)) - (t - s)⁻¹ * P (Q v) (G (u - v))
    rw [← mul_sub]
    change 0 ≤ (t - s)⁻¹ * (P (Q u) - P (Q v)) (G (u - v))
    rw [← map_sub, show P = fluxLpPairing p from rfl, fluxLpPairing_apply]
    apply mul_nonneg hpos (integral_nonneg_of_ae ?_)
    have hdG : (G (u - v) : Space n × ℝ → HilbertVec n) =ᵐ[μ] (G u : Space n × ℝ → HilbertVec n) - G v := by
      rw [map_sub]
      exact Lp.coeFn_sub _ _
    filter_upwards [Lp.coeFn_sub (Q u) (Q v), hQ u, hQ v, hdG, hG u, hG v,
      ae_mono hμ (IsPStructure.strictMono (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))]
      with z hq hu hv hdiff hgu hgv hz
    rw [hq, hdiff, Pi.sub_apply, Pi.sub_apply, hu, hv, hgu, hgv]
    have heq : u.gradientLp z.1 - v.gradientLp z.1 =
        (L z + u.gradientLp z.1) - (L z + v.gradientLp z.1) := by abel
    rw [heq]
    by_cases h : L z + u.gradientLp z.1 = L z + v.gradientLp z.1
    · change 0 ≤ _
      rw [h, sub_self, inner_zero_left]
    · exact (hz _ _ h).le
  · intro u
    change c * ‖u‖ ^ p.val - B * (spatialMeasure D).real univ ≤
      (t - s)⁻¹ * P (Q u) (G u)
    apply (le_inv_mul_iff₀ hh).mpr
    rw [fluxLpPairing_apply]
    have hi : Integrable (fun z => ‖G u z‖ ^ p.val) μ := by
      simpa only [Exponent.q_toReal] using (Lp.memLp (G u)).integrable_norm_rpow'
    have hle := integral_mono_ae ((hi.const_mul c).sub (integrable_const B))
      (integrable_dual_inner p (Lp.memLp (Q u)) (Lp.memLp (G u))) (show ∀ᵐ z ∂μ,
        c * ‖G u z‖ ^ p.val - B ≤ inner ℝ (Q u z) (G u z) from by
      filter_upwards [hco, hQ u, hG u] with z hz hq hgz
      rw [hq, hgz]
      exact hz _)
    simp only [Pi.sub_apply] at hle
    rw [integral_sub (hi.const_mul c) (integrable_const B), integral_const_mul,
      integral_const, smul_eq_mul] at hle
    have hpow : (∫ z, ‖G u z‖ ^ p.val ∂μ) = (t - s) * ‖u‖ ^ p.val := by
      rw [← Exponent.q_toReal, FunctionSpaces.Internal.Evolution.integral_norm_rpow_lp p.q_lt_top.ne,
        Exponent.q_toReal, hGnorm, Real.mul_rpow (Real.rpow_nonneg hh.le _) (norm_nonneg _),
        ← Real.rpow_mul hh.le, one_div_mul_cancel p.pos.ne', Real.rpow_one]
    rw [hpow, hmass] at hle
    convert hle using 1; ring
  · intro u
    let k := (t - s) ^ (1 / p.val)
    let L₀ := M * ((spatialMeasure D).real univ) ^ (1 / p.val)
    have hk : 0 < k := Real.rpow_pos_of_pos hh _
    have hLnorm : ‖LpL‖ ≤ k * L₀ := by
      calc
        ‖LpL‖ ≤ ‖Lp.const p.q μ M‖ := by
          apply Lp.norm_le_norm_of_ae_le
          filter_upwards [hL.coeFn_toLp, hLbound, Lp.coeFn_const (p := p.q) (μ := μ) M]
            with z hz hMz hMc
          change ‖LpL z‖ ≤ _
          rw [show LpL z = L z from hz, hMc, Function.const_apply, Real.norm_of_nonneg hM]
          exact hMz
        _ = k * L₀ := by
          rw [Lp.norm_const' p.q μ _ p.q_ne_zero p.q_lt_top.ne, Exponent.q_toReal,
            hmass, Real.mul_rpow (measureReal_nonneg (μ := spatialMeasure D)) hh.le, Real.norm_of_nonneg hM]
          dsimp only [k, L₀]
          ring
    have hJ : ‖J u‖ ≤ k * (L₀ + ‖u‖) := by
      rw [mul_add, ← hGnorm]
      exact (norm_add_le _ _).trans (add_le_add hLnorm le_rfl)
    have hnorm := norm_coefficient_flux_lp_le p (ν := ν) (Λ := Λ) A hμ (J u) (Q u)
      (PParabolic.Analysis.Internal.coeFn_vectorNemytskii p A hm hc _ hg Λ hbound (J u))
    have hquot : (t - s)⁻¹ * (k ^ (p.val - 1) * k) = 1 := by
      rw [← Real.rpow_add_one hk.ne', sub_add_cancel]
      dsimp only [k]
      rw [← Real.rpow_mul hh.le, one_div_mul_cancel p.pos.ne', Real.rpow_one, inv_mul_cancel₀ hh.ne']
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    calc
      ‖K u v‖ = (t - s)⁻¹ * ‖P (Q u) (G v)‖ := by
        change ‖(t - s)⁻¹ * P (Q u) (G v)‖ = _
        exact (norm_mul _ _).trans (by rw [Real.norm_of_nonneg hpos])
      _ ≤ (t - s)⁻¹ * (‖Q u‖ * ‖G v‖) :=
        mul_le_mul_of_nonneg_left (norm_flux_lp_pairing_le p (Q u) (G v)) hpos
      _ ≤ (t - s)⁻¹ * ((Λ * (k * (L₀ + ‖u‖)) ^ (p.val - 1)) * (k * ‖v‖)) := by
        rw [← hGnorm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (hnorm.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hJ
            (sub_nonneg.mpr p.one_lt.le)) hνΛ.le)) (norm_nonneg _)) hpos
      _ = ((t - s)⁻¹ * (k ^ (p.val - 1) * k)) * (Λ * (L₀ + ‖u‖) ^ (p.val - 1) * ‖v‖) := by
        rw [Real.mul_rpow hk.le (by dsimp only [L₀]; positivity)]
        ring
      _ = _ := by rw [hquot, one_mul]

/-- A continuous cell operator with the shifted coercivity estimate admits the
implicit Euler solve for each incoming pivot and each cell load. -/
private theorem exists_coercive_euler_step {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (j : V →L[ℝ] H) (p : Exponent) {h : ℝ} (hh : 0 < h)
    (K : V → StrongDual ℝ V) (hK : Continuous K)
    (hmon : ∀ u v, 0 ≤ (K u - K v) (u - v))
    (hbounded : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ v, ‖v‖ ≤ R → ‖K v‖ ≤ C)
    {c B : ℝ} (hc : 0 < c) (hco : ∀ u, c * ‖u‖ ^ p.val - B ≤ K u u)
    (w : H) (f : StrongDual ℝ V) :
    ∃ u : V, h⁻¹ • hToDual j (j u - w) + K u = f := by
  let P := h⁻¹ • (hToDual j).comp j
  have hP (v : V) : 0 ≤ P v v :=
    mul_nonneg (inv_nonneg.mpr hh.le) real_inner_self_nonneg
  let T : V → StrongDual ℝ V := fun u => P u + K u
  have hcontT : Continuous T := P.continuous.add hK
  have hmonT (u v : V) : 0 ≤ (T u - T v) (u - v) := by
    change 0 ≤ (P u + K u - (P v + K v)) (u - v)
    rw [show P u + K u - (P v + K v) = P (u - v) + (K u - K v) by rw [map_sub]; abel,
      add_apply]
    exact add_nonneg (hP _) (hmon u v)
  have hbT (R : ℝ) (hR : 0 ≤ R) : ∃ C : ℝ, ∀ v, ‖v‖ ≤ R → ‖T v‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbounded R hR
    refine ⟨‖P‖ * R + C, fun v hv => (norm_add_le _ _).trans ?_⟩
    exact add_le_add ((P.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
      (hC v hv)
  have hcoT (M : ℝ) : ∃ R : ℝ, 0 < R ∧ ∀ v, R ≤ ‖v‖ → M ≤ T v v / ‖v‖ := by
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((tendsto_rpow_atTop (sub_pos.mpr p.one_lt)).eventually
        (eventually_ge_atTop ((max 0 M + |B|) / c)))
    refine ⟨max 1 R, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
    intro v hv
    have hv₁ := (le_max_left 1 R).trans hv
    have hv_pos := zero_lt_one.trans_le hv₁
    have hr : max 0 M + |B| ≤ c * ‖v‖ ^ (p.val - 1) := by
      rw [mul_comm]
      exact (div_le_iff₀ hc).mp (hR _ ((le_max_right 1 R).trans hv))
    have he : c * ‖v‖ ^ (p.val - 1) * ‖v‖ = c * ‖v‖ ^ p.val := by
      rw [mul_assoc, ← Real.rpow_add_one hv_pos.ne', sub_add_cancel]
    apply (le_div_iff₀ hv_pos).mpr
    calc
      M * ‖v‖ ≤ (max 0 M + |B|) * ‖v‖ - B := by
        have hm := mul_le_mul_of_nonneg_right (le_max_right 0 M) hv_pos.le
        have hb := mul_le_mul_of_nonneg_left hv₁ (abs_nonneg B)
        rw [mul_one] at hb
        rw [add_mul]
        linarith only [hm, hb, le_abs_self B]
      _ ≤ c * ‖v‖ ^ p.val - B := by
        rw [← he]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_right hr hv_pos.le) _
      _ ≤ T v v := by
        change _ ≤ P v v + K v v
        exact (hco v).trans (le_add_of_nonneg_left (hP v))
  obtain ⟨u, hu⟩ := PParabolic.Analysis.Internal.Resolutivity.Obstacle.exists_stationary_monotone_solution
    href T hmonT hcontT hbT hcoT (f + h⁻¹ • hToDual j w)
  refine ⟨u, ?_⟩
  rw [map_sub, smul_sub]
  have heq : P u + K u = f + h⁻¹ • hToDual j w := hu
  calc
    _ = (P u + K u) - h⁻¹ • hToDual j w := by change P u - _ + _ = _; abel
    _ = _ := by rw [heq, add_sub_cancel_right]

/-- The actual spatial space is separable, via its gradient isometry. -/
private theorem separable_dirichlet_for_euler {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    TopologicalSpace.SeparableSpace (DirichletSpace hn p hD hDb) := by
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let : Fact (p.q ≠ ∞) := ⟨p.q_lt_top.ne⟩
  let : IsSeparable (spatialMeasure D) := inferInstanceAs
    (IsSeparable ((volume : Measure (Space n)).restrict D))
  let : SecondCountableTopology (FunctionSpaces.GradientLp p D) := inferInstanceAs
    (SecondCountableTopology (Lp (HilbertVec n) p.q (spatialMeasure D)))
  let : SecondCountableTopology (DirichletSpace hn p hD hDb) :=
    (DirichletSpace.gradientLinearIsometry (hn := hn) (p := p) (ho := hD) (hb := hDb)).isometry.isEmbedding.secondCountableTopology
  infer_instance

/-- The diagonal energy estimate keeps the actual nodal jump. The forcing and
coercivity defect are estimated before any extraction of a limit. -/
private theorem euler_energy_step {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : V →L[ℝ] H) (p : Exponent) {h : ℝ} (hh : 0 < h)
    {c B : ℝ} (hc : 0 < c) (u : V) (w : H) (f Ku : StrongDual ℝ V)
    (hK : c * ‖u‖ ^ p.val - B ≤ Ku u)
    (he : h⁻¹ • hToDual j (j u - w) + Ku = f) :
    ‖j u‖ ^ 2 / 2 + ‖j u - w‖ ^ 2 / 2 + (h * (c / 2)) * ‖u‖ ^ p.val ≤
      ‖w‖ ^ 2 / 2 + h *
        (B + ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) * ‖f‖ ^ p.conjugate) := by
  have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power p.val p.conjugate
    (c / 2) ‖u‖ ‖f‖ (Real.HolderConjugate.conjExponent p.one_lt)
    (half_pos hc) (norm_nonneg _) (norm_nonneg _)
  have hf : f u ≤ (c / 2) * ‖u‖ ^ p.val +
      ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) * ‖f‖ ^ p.conjugate :=
    (le_abs_self _).trans ((f.le_opNorm u).trans ((mul_comm _ _).le.trans hy))
  have hstep := congrArg (fun g : StrongDual ℝ V => g u) he
  simp only [add_apply, smul_apply, smul_eq_mul,
    FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply] at hstep
  have hstep' := congrArg (h * ·) hstep
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hstep'
  have hid : 2 * inner ℝ (j u - w) (j u) = ‖j u‖ ^ 2 - ‖w‖ ^ 2 + ‖j u - w‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    linarith only [norm_sub_sq_real (j u) w, real_inner_comm w (j u)]
  have hlo := mul_le_mul_of_nonneg_left hK hh.le
  have hhi := mul_le_mul_of_nonneg_left hf hh.le
  linarith only [hstep', hid, hlo, hhi]

/-- Assemble the nodal sequence and its finite energy bound using the same
cell operators on which the implicit equations hold. -/
private theorem exists_coercive_euler_chain {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (j : V →L[ℝ] H) (p : Exponent) {N : ℕ} (h : Fin N → ℝ) (hh : ∀ k, 0 < h k)
    (K : Fin N → V → StrongDual ℝ V) (hK : ∀ k, Continuous (K k))
    (hmon : ∀ k u v, 0 ≤ (K k u - K k v) (u - v))
    (hbounded : ∀ k (R : ℝ), 0 ≤ R → ∃ C : ℝ, ∀ v, ‖v‖ ≤ R → ‖K k v‖ ≤ C)
    {c B : ℝ} (hc : 0 < c) (hco : ∀ k u, c * ‖u‖ ^ p.val - B ≤ K k u u)
    (v₀ : V) (f : Fin N → StrongDual ℝ V) :
    ∃ v : Fin (N + 1) → V, v 0 = v₀ ∧
      (∀ k, (h k)⁻¹ • hToDual j (j (v k.succ) - j (v k.castSucc)) + K k (v k.succ) = f k) ∧
      ∀ i : Fin (N + 1),
        ‖j (v i)‖ ^ 2 / 2 +
          (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells i,
            ‖j (v k.succ) - j (v k.castSucc)‖ ^ 2 / 2) +
          (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells i,
            h k * (c / 2) * ‖v k.succ‖ ^ p.val) ≤
        ‖j v₀‖ ^ 2 / 2 +
          ∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells i,
            h k * (B + ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) *
              ‖f k‖ ^ p.conjugate) := by
  classical
  have hs (k : Fin N) (u : V) := exists_coercive_euler_step href j p (hh k) (K k)
    (hK k) (hmon k) (hbounded k) hc (hco k) (j u) (f k)
  let v : Fin (N + 1) → V := Fin.induction v₀ (fun k u => (hs k u).choose)
  have hzero : v 0 = v₀ := Fin.induction_zero ..
  have he (k : Fin N) : (h k)⁻¹ • hToDual j (j (v k.succ) - j (v k.castSucc)) + K k (v k.succ) = f k := by
    have hv : v k.succ = (hs k (v k.castSucc)).choose := Fin.induction_succ ..
    rw [hv]
    exact (hs k (v k.castSucc)).choose_spec
  refine ⟨v, hzero, he, ?_⟩
  intro i
  have hpre := PParabolic.Existence.Internal.Replacement.finite_energy_prefix
    (fun i => ‖j (v i)‖ ^ 2 / 2) (fun k => ‖j (v k.succ) - j (v k.castSucc)‖ ^ 2 / 2)
    (fun k => h k * (c / 2) * ‖v k.succ‖ ^ p.val)
    (fun k => h k * (B + ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) *
      ‖f k‖ ^ p.conjugate))
    (fun k => euler_energy_step j p (hh k) hc (v k.succ) (j (v k.castSucc))
      (f k) (K k (v k.succ)) (hco k _) (he k)) i
  simpa only [hzero] using hpre

/-- A closed C¹ weight and its derivative on the open time carrier belong to
all time Lp spaces. -/
private theorem memLp_closed_time_weight {a b : ℝ} {η : ℝ → ℝ}
    (hη : ContinuousOn η (Icc a b)) (r : ℝ≥0∞) :
    MemLp (fun t : Time a b => η t.val) r (timeMeasure a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hη
  have hcont : Continuous (fun t : Time a b => η t.val) :=
    hη.comp_continuous continuous_subtype_val (fun t => Ioo_subset_Icc_self t.property)
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    (Eventually.of_forall fun t => hC _ (Ioo_subset_Icc_self t.property))

private theorem memLp_closed_time_deriv {a b : ℝ} (hab : a < b) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (r : ℝ≥0∞) :
    MemLp (fun t : Time a b => deriv η t.val) r (timeMeasure a b) := by
  apply (memLp_closed_time_weight
    (hη.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl) r).ae_eq
  apply Eventually.of_forall
  intro t
  exact derivWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds t.property.1 t.property.2)
    Ioo_subset_Icc_self)

/-- The two weighted observations of an Euler solution are continuous linear
functionals on its primal and dual Bochner classes. -/
private theorem exists_weighted_time_observation {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {a b : ℝ}
    (r : Exponent) (T : X →L[ℝ] ℝ) {η : Time a b → ℝ}
    (hη : MemLp η r.dual.q (timeMeasure a b)) :
    ∃ B : Lp X r.q (timeMeasure a b) →L[ℝ] ℝ, ∀ v,
      B v = ∫ t : Time a b, T (v t) * η t ∂timeMeasure a b := by
  let : ENNReal.HolderConjugate r.q r.dual.q := r.holder_conjugate
  let m := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (timeMeasure a b) r.q r.dual.q
  refine ⟨(m.flip (hη.toLp η)).comp (T.compLpL r.q (timeMeasure a b)), ?_⟩
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [T.coeFn_compLpL v, hη.coeFn_toLp] with t ht he
  change (T.compLpL r.q (timeMeasure a b) v) t * (hη.toLp η) t = _
  rw [ht, he]

/-- Passing the weak bottom formula uses the literal incoming pivot of the affine
approximations. It does not need a continuous representative of the limit. -/
private theorem weak_bottom_of_euler_limits {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : V →L[ℝ] H) (p : Exponent) {a b : ℝ} (hab : a < b)
    (u : ℕ → Lp H p.q (timeMeasure a b)) (U : Lp H p.q (timeMeasure a b))
    (d : ℕ → Lp (StrongDual ℝ V) p.dual.q (timeMeasure a b))
    (D : Lp (StrongDual ℝ V) p.dual.q (timeMeasure a b))
    (w : ℕ → H) (w₀ : H) (hw : Tendsto w atTop (𝓝 w₀))
    (hu : Tendsto u atTop (𝓝 U))
    (hd : ∀ L : StrongDual ℝ (Lp (StrongDual ℝ V) p.dual.q (timeMeasure a b)),
      Tendsto (fun k => L (d k)) atTop (𝓝 (L D)))
    (h : ∀ k (v : V) (η : ℝ → ℝ), ContDiffOn ℝ 1 η (Icc a b) →
      (∃ c ∈ Ioo a b, EqOn η (fun _ => 0) (Icc c b)) →
      -(∫ t : Time a b, inner ℝ (u k t) (j v) * deriv η t.val ∂timeMeasure a b) =
        inner ℝ (w k) (j v) * η a + ∫ t : Time a b, d k t v * η t.val ∂timeMeasure a b) :
    ∀ (v : V) (η : ℝ → ℝ), ContDiffOn ℝ 1 η (Icc a b) →
      (∃ c ∈ Ioo a b, EqOn η (fun _ => 0) (Icc c b)) →
      -(∫ t : Time a b, inner ℝ (U t) (j v) * deriv η t.val ∂timeMeasure a b) =
        inner ℝ w₀ (j v) * η a + ∫ t : Time a b, D t v * η t.val ∂timeMeasure a b := by
  intro v η hη hterm
  obtain ⟨L, hL⟩ := exists_weighted_time_observation p ((innerSL ℝ).flip (j v))
    (memLp_closed_time_deriv hab hη p.dual.q)
  obtain ⟨R, hR⟩ := exists_weighted_time_observation p.dual (ContinuousLinearMap.apply ℝ ℝ v)
    (memLp_closed_time_weight hη.continuousOn p.dual.dual.q)
  have hleft := ((L.continuous.tendsto U).comp hu).neg
  have hw' : Tendsto (fun k => inner ℝ (w k) (j v) * η a) atTop (𝓝 (inner ℝ w₀ (j v) * η a)) :=
    (hw.inner tendsto_const_nhds).mul_const _
  have hright := hw'.add (hd R)
  have hseq (k : ℕ) : -(L (u k)) = inner ℝ (w k) (j v) * η a + R (d k) := by
    rw [hL, hR]
    exact h k v η hη hterm
  have hlim := tendsto_nhds_unique hleft (hright.congr fun k => (hseq k).symm)
  rw [hL, hR] at hlim
  exact hlim

/-- The preliminary derivative suffices for the closed energy identity, before
identification of the weak flux limit. -/
private theorem exists_energy_path_from_weak_bottom {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (j : V →L[ℝ] H) (hinj : Function.Injective j) (hdense : DenseRange j)
    (p : Exponent) {a b : ℝ} (hab : a < b)
    {z : Time a b → V} {d : Time a b → StrongDual ℝ V} (w₀ : H)
    (hz : MemLp z p.q (timeMeasure a b)) (hd : MemLp d p.dual.q (timeMeasure a b))
    (hH : MemLp (fun t => j (z t)) ∞ (timeMeasure a b))
    (hbottom : ∀ (v : V) (η : ℝ → ℝ), ContDiffOn ℝ 1 η (Icc a b) →
      (∃ c ∈ Ioo a b, EqOn η (fun _ => 0) (Icc c b)) →
      -(∫ t : Time a b, inner ℝ (j (z t)) (j v) * deriv η t.val ∂timeMeasure a b) =
        inner ℝ w₀ (j v) * η a + ∫ t : Time a b, d t v * η t.val ∂timeMeasure a b) :
    ∃ U : C(ClosedTime a b, H), U (initialTime hab) = w₀ ∧
      (fun t => j (z t)) =ᵐ[timeMeasure a b] (fun t => U (Time.toClosed t)) ∧
      (∀ t : ClosedTime a b, ‖U t‖ ^ 2 / 2 - ‖w₀‖ ^ 2 / 2 =
        ∫ τ, d τ (z τ) ∂timeSliceMeasure (initialTime hab) t) := by
  have hw (v : V) (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (_hηc : HasCompactSupport η)
      (hηs : tsupport η ⊆ Ioo a b) :
      (∫ t : Time a b, inner ℝ (j (z t)) (j v) * deriv η t.val ∂timeMeasure a b) =
        -(∫ t : Time a b, d t v * η t.val ∂timeMeasure a b) := by
    have hb' : (tsupport η)ᶜ ∈ 𝓝 b := (isClosed_tsupport η).isOpen_compl.mem_nhds
      (fun ht => (lt_irrefl b) (hηs ht).2)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hb'
    let c := max ((a + b) / 2) (b - r / 2)
    have hcb : c < b := max_lt (by linarith only [hab]) (by linarith only [hr])
    have hac : a < c := (show a < (a + b) / 2 by linarith only [hab]).trans_le (le_max_left _ _)
    have hηzero : EqOn η (fun _ => 0) (Icc c b) := by
      intro t ht
      apply image_eq_zero_of_notMem_tsupport
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      have ht' := (le_max_right ((a + b) / 2) (b - r / 2)).trans ht.1
      linarith only [ht', hr]
    have ha : η a = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (lt_irrefl a) (hηs ht).1)
    have he := hbottom v η (hη.contDiffOn.of_le (by simp)) ⟨c, ⟨hac, hcb⟩, hηzero⟩
    simpa only [ha, mul_zero, zero_add, neg_eq_iff_eq_neg] using he
  obtain ⟨U, ⟨hU, _, hwU, henergy, _⟩, _⟩ :=
    FunctionSpaces.Internal.Evolution.AbstractEnergy.existsUnique_energy_path
      j hinj hdense hab p hz hd hH hw
  have hU₀ := FunctionSpaces.Internal.Evolution.AbstractEnergy.initial_eq_of_C1_boundary_identity
    j hinj hdense hab p U hd hwU w₀ (by
      intro v η hη ht
      convert hbottom v η hη ht using 2
      apply integral_congr_ae
      filter_upwards [hU] with t he
      rw [he])
  refine ⟨U, hU₀, hU, fun t => ?_⟩
  have he := henergy (initialTime hab) t t.property.1
  rw [hU₀] at he
  convert he using 1; ring

/-- The finite affine pivot retains its own bottom knot for the full C¹
class of time tests in the stopped-cylinder target. -/
private theorem affine_euler_weak_bottom {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ValueLp D)
    (v : DirichletSpace hn p hD hDb) (η : ℝ → ℝ) (hη : ContDiffOn ℝ 1 η (Icc a b))
    (hvan : ∃ c ∈ Ioo a b, EqOn η (fun _ => 0) (Icc c b)) :
    let P := FunctionSpaces.Internal.Evolution.affinePath hab hN u
    let d := FunctionSpaces.Internal.Evolution.affineDualDerivative hn p hD hDb he hab hN u
    let j := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
      (hn := hn) (ho := hD) (hb := hDb) (p := p) he
    show Prop from -(∫ t : Time a b, inner ℝ (P (Time.toClosed t)) (j v) * deriv η t.val ∂timeMeasure a b) =
      inner ℝ (u 0) (j v) * η a + (∫ t : Time a b, d t v * η t.val ∂timeMeasure a b) := by
  dsimp only
  let j := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
    (hn := hn) (ho := hD) (hb := hDb) (p := p) he
  have hj : Function.Injective j := DirichletSpace.toValueLp_injective he
  have hden : DenseRange j := DirichletSpace.denseRange_toValueContinuousLinearMap he
  let P := FunctionSpaces.Internal.Evolution.affinePath hab hN u
  let d := FunctionSpaces.Internal.Evolution.affineDualDerivative hn p hD hDb he hab hN u
  have hd : MemLp d p.dual.q (timeMeasure a b) :=
    FunctionSpaces.Internal.Evolution.memLp_affineDualDerivative hn p hD hDb he hab hN u _
  have hweak := FunctionSpaces.Internal.Evolution.hasDistributionalTimeDerivative_affinePath
    hn p hD hDb he hab hN u
  have hparts := FunctionSpaces.Internal.Evolution.AbstractEnergy.integral_inner_mul_deriv_boundary_C1
    j hj hden hab p P hd hweak v hη
  obtain ⟨c, hc, hηzero⟩ := hvan
  have hb : η b = 0 := hηzero ⟨hc.2.le, le_rfl⟩
  rw [hb, mul_zero, zero_sub, FunctionSpaces.Internal.Evolution.affinePath_initial] at hparts
  linarith only [hparts]

/-- The actual smooth lift provides uniform derivative bounds on the physical
closed cylinder and the literal bounded forcing on the time carrier. -/
private theorem exists_stopped_lift_data {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ (M S : ℝ) (f : Time a b → DirichletDual hn p hD hDb),
      0 ≤ M ∧ 0 ≤ S ∧ MemLp f p.dual.q (timeMeasure a b) ∧ (∀ t, ‖f t‖ ≤ S) ∧
      (∀ s t, a ≤ s → t ≤ b →
        MemLp (testSpatialGradient F.toFun) p.q (cylinderMeasure D s t) ∧
        ∀ᵐ z ∂cylinderMeasure D s t, ‖testSpatialGradient F.toFun z‖ ≤ M) ∧
      ∀ᵐ t ∂timeMeasure a b, ∀ v : DirichletSpace hn p hD hDb,
        f t v = -(∫ x, testTimeDerivative F.toFun (x,t.val) *
          ((FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) : Space n → ℝ) x ∂spatialMeasure D) := by
  obtain ⟨F₀, hF₀, hcF₀, hloc⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  have hDeriv : Continuous (fderiv ℝ F₀) := hF₀.continuous_fderiv (by simp)
  have hgrad : Continuous (testSpatialGradient F₀) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hF₀.of_le (by simp))
  have htime : Continuous (testTimeDerivative F₀) := hDeriv.clm_apply continuous_const
  let C := closure D ×ˢ Icc a b
  have hC : IsCompact C := hDb.isCompact_closure.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hgrad.continuousOn
  obtain ⟨T, hT⟩ := hC.exists_bound_of_continuousOn htime.continuousOn
  obtain ⟨S, hS, hSval⟩ := DirichletSpace.exists_integral_abs_toValueLp_le hn p hD hDb
  have htime_mem : MemLp (fun z => -testTimeDerivative F₀ z) p.dual.q (cylinderMeasure D a b) := by
    let : IsFiniteMeasureOnCompacts (cylinderMeasure D a b) :=
      (cylinder_measure_eq_restrict D a b).symm ▸ inferInstanceAs
        (IsFiniteMeasureOnCompacts (volume.restrict (spaceTimeCylinder D a b)))
    exact (Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hF₀ hcF₀ _ _).neg
  obtain ⟨f₀, hf₀, hf₀val⟩ := PParabolic.Coefficient.exists_source_flux_dual
    (hn := hn) (ho := hD) (hb := hDb) (F := 0) MemLp.zero htime_mem
  have hf₀literal : ∀ᵐ t ∂timeMeasure a b, ∀ v : DirichletSpace hn p hD hDb,
      f₀ t v = -(∫ x, testTimeDerivative F₀ (x,t.val) *
        ((FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) : Space n → ℝ) x ∂spatialMeasure D) := by
    filter_upwards [hf₀val] with t ht v
    rw [ht, show (∫ x, inner ℝ ((0 : Space n × ℝ → HilbertVec n) (x,t.val)) (v.gradientLp x)
        ∂spatialMeasure D) = 0 by simp, sub_zero, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [DirichletSpace.toValueLp_ae he v] with x hx
    rw [hx, neg_mul]
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hf₀bound : ∀ᵐ t ∂timeMeasure a b, ‖f₀ t‖ ≤ max T 0 * S := by
    filter_upwards [hf₀literal] with t ht
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (le_max_right _ _) hS)
    intro v
    let jv := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v
    have hi : Integrable (fun x => |jv x|) (spatialMeasure D) :=
      ((Lp.memLp jv).integrable (by norm_num)).abs
    rw [ht, norm_neg]
    calc
      _ ≤ ∫ x, ‖testTimeDerivative F₀ (x,t.val) * jv x‖ ∂spatialMeasure D :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, max T 0 * |jv x| ∂spatialMeasure D := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hi.const_mul _)
        filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
        rw [norm_mul, Real.norm_eq_abs (jv x)]
        exact mul_le_mul_of_nonneg_right
          ((hT (x,t.val) ⟨subset_closure hx, Ioo_subset_Icc_self t.property⟩).trans
            (le_max_left _ _)) (abs_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hSval he v) (le_max_right _ _)
  let f : Time a b → DirichletDual hn p hD hDb := fun t =>
    if ‖f₀ t‖ ≤ max T 0 * S then f₀ t else 0
  have hff : f₀ =ᵐ[timeMeasure a b] f := hf₀bound.mono fun _ ht => (if_pos ht).symm
  refine ⟨max M 0, max T 0 * S, f, le_max_right _ _, mul_nonneg (le_max_right _ _) hS,
    hf₀.ae_eq hff, ?_, ?_, ?_⟩
  · intro t
    dsimp only [f]
    split
    · assumption
    · rw [norm_zero]
      exact mul_nonneg (le_max_right _ _) hS
  · intro s t hs ht
    rw [cylinder_measure_eq_restrict]
    let μ := volume.restrict (spaceTimeCylinder D s t)
    have heq : testSpatialGradient F₀ =ᵐ[μ] testSpatialGradient F.toFun := by
      filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz
      have hl := hloc z ⟨subset_closure hz.1, ⟨hs.trans hz.2.1.le, hz.2.2.le.trans ht⟩⟩
      unfold testSpatialGradient
      rw [hl.fderiv_eq]
    have hbound : ∀ᵐ z ∂μ, ‖testSpatialGradient F.toFun z‖ ≤ max M 0 := by
      filter_upwards [heq, ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz hm
      exact hz ▸ (hM z ⟨subset_closure hm.1, ⟨hs.trans hm.2.1.le, hm.2.2.le.trans ht⟩⟩).trans
        (le_max_left _ _)
    exact ⟨(Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hF₀ hcF₀ _ μ).ae_eq heq, hbound⟩
  · filter_upwards [hff, hf₀literal] with t ht hf v
    rw [← ht, hf]
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hl := hloc (x,t.val) ⟨subset_closure hx, Ioo_subset_Icc_self t.property⟩
    unfold testTimeDerivative
    rw [hl.fderiv_eq]

open PParabolic.FunctionSpaces.Internal.Evolution (uniformStep uniformTime uniformTimeAverage
  uniformStep_pos uniformTime_succ_sub uniformTime_castSucc_lt_succ)

/-- The lifted Euler arrays have common coercivity, flux growth and height
budgets. The leftmost knot approaches the arbitrary incoming H value. -/
private theorem exists_stopped_lifted_euler_family {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (w₀ : ValueLp D) :
    let V := DirichletSpace hn p hD hDb
    let j := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
      (hn := hn) (p := p) (ho := hD) (hb := hDb) he
    let h := fun m : ℕ => uniformStep a b (m + 1)
    ∃ (f : Time a b → DirichletDual hn p hD hDb) (c E S L : ℝ)
      (u : ∀ m : ℕ, Fin ((m + 1) + 1) → V),
      MemLp f p.dual.q (timeMeasure a b) ∧ (∀ t, ‖f t‖ ≤ S) ∧
      (∀ᵐ t ∂timeMeasure a b, ∀ v : V,
        f t v = -(∫ x, testTimeDerivative F.toFun (x,t.val) * (j v : Space n → ℝ) x ∂spatialMeasure D)) ∧
      0 < c ∧ 0 ≤ E ∧ 0 ≤ S ∧ 0 ≤ L ∧
      Tendsto (fun m => j (u m 0)) atTop (𝓝 w₀) ∧
      Tendsto (fun m => h m * ‖u m 0‖ ^ p.val) atTop (𝓝 0) ∧
      (∀ (m : ℕ) (k : Fin (m + 1)) (v : V),
        (h m)⁻¹ * inner ℝ (j (u m k.succ) - j (u m k.castSucc)) (j v) +
          (h m)⁻¹ * (∫ z, inner ℝ
            (A z (testSpatialGradient F.toFun z + (u m k.succ).gradientLp z.1)) (v.gradientLp z.1)
              ∂cylinderMeasure D (uniformTime hab (Nat.succ_pos m) k.castSucc).val
                (uniformTime hab (Nat.succ_pos m) k.succ).val) =
          uniformTimeAverage hab (Nat.succ_pos m) f k v) ∧
      (∀ (m : ℕ) (k : Fin (m + 1)), ‖(h m)⁻¹ • hToDual j (j (u m k.succ) - j (u m k.castSucc))‖ ≤
        S + Λ * (L + ‖u m k.succ‖) ^ (p.val - 1)) ∧
      (∀ m i, ‖j (u m i)‖ ^ 2 / 2 ≤ E) ∧
      (∀ m, (∑ k : Fin (m + 1), ‖j (u m k.succ) - j (u m k.castSucc)‖ ^ 2 / 2) +
        (∑ k : Fin (m + 1), h m * (c / 2) * ‖u m k.succ‖ ^ p.val) ≤ E) := by
  dsimp only
  let : TopologicalSpace.SeparableSpace (DirichletSpace hn p hD hDb) :=
    separable_dirichlet_for_euler hn p hD hDb
  let V := DirichletSpace hn p hD hDb
  let j := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
    (hn := hn) (p := p) (ho := hD) (hb := hDb) he
  let h := fun m : ℕ => uniformStep a b (m + 1)
  obtain ⟨M, S, f, hM, hS, hf, hfB, hLift, hForce⟩ := exists_stopped_lift_data hn p hD hDb he F
  obtain ⟨c, B, hc, hB, hfield⟩ := unshifted_lift_field_bounds p ν Λ A hM
  let L := M * ((spatialMeasure D).real univ) ^ (1 / p.val)
  have hL : 0 ≤ L := mul_nonneg hM (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hΛ := IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  let s (m : ℕ) (k : Fin (m + 1)) := uniformTime hab (Nat.succ_pos m) k.castSucc
  let t (m : ℕ) (k : Fin (m + 1)) := uniformTime hab (Nat.succ_pos m) k.succ
  have hK (m : ℕ) (k : Fin (m + 1)) :
      ∃ K : V → StrongDual ℝ V, Continuous K ∧ (∀ u v, 0 ≤ (K u - K v) (u - v)) ∧
        (∀ u v, K u v = ((t m k).val - (s m k).val)⁻¹ * ∫ z,
          inner ℝ (A z (testSpatialGradient F.toFun z + u.gradientLp z.1)) (v.gradientLp z.1)
            ∂cylinderMeasure D (s m k).val (t m k).val) ∧
        (∀ u, c * ‖u‖ ^ p.val - B * (spatialMeasure D).real univ ≤ K u u) ∧
        ∀ u, ‖K u‖ ≤ Λ * (L + ‖u‖) ^ (p.val - 1) := by
    obtain ⟨hgrad, hgradB⟩ := hLift (s m k).val (t m k).val (s m k).property.1 (t m k).property.2
    have hμ : cylinderMeasure D (s m k).val (t m k).val ≤ volume := by
      rw [cylinder_measure_eq_restrict]
      exact Measure.restrict_le_self
    have hco : ∀ᵐ z ∂cylinderMeasure D (s m k).val (t m k).val, ∀ J : HilbertVec n,
        c * ‖J‖ ^ p.val - B ≤ inner ℝ (A z (testSpatialGradient F.toFun z + J)) J := by
      filter_upwards [ae_mono hμ hfield, hgradB] with z hz hzg J
      exact (hz _ J hzg).2
    exact exists_lifted_cell_operator hn p (ν := ν) (Λ := Λ) A hD hDb
      (uniformTime_castSucc_lt_succ hab (Nat.succ_pos m) k)
      (testSpatialGradient F.toFun) hgrad M c B hM hgradB hco
  choose K hcont hmon hval hco hgrowth using hK
  have hbounded m k (R : ℝ) (_hR : 0 ≤ R) : ∃ C : ℝ, ∀ v : V, ‖v‖ ≤ R → ‖K m k v‖ ≤ C := by
    refine ⟨Λ * (L + R) ^ (p.val - 1), fun v hv => (hgrowth m k v).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (add_nonneg hL (norm_nonneg _))
      (add_le_add le_rfl hv) (sub_nonneg.mpr p.one_lt.le)) hΛ.le
  have hh (m : ℕ) : 0 < h m := uniformStep_pos hab (Nat.succ_pos m)
  have hhlim : Tendsto h atTop (𝓝 0) := by
    simp only [h, FunctionSpaces.Internal.Evolution.uniformStep, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    simpa only [one_div, mul_zero] using
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨v₀, hv₀, hv₀rate, hv₀norm⟩ := FunctionSpaces.Internal.DirichletSpace.exists_initial_euler_approximation
    hn hD hDb p he w₀ hhlim
  let g (m : ℕ) := uniformTimeAverage hab (Nat.succ_pos m) f
  have hg (m : ℕ) (k : Fin (m + 1)) : ‖g m k‖ ≤ S :=
    FunctionSpaces.Internal.Evolution.norm_uniformTimeAverage_le hab (Nat.succ_pos m) hfB k
  have hchain (m : ℕ) := exists_coercive_euler_chain DirichletSpace.surjective_inclusionInDoubleDual
    j p (fun _ : Fin (m + 1) => h m) (fun _ => hh m) (K m) (hcont m) (hmon m)
    (hbounded m) hc (hco m) (v₀ m) (g m)
  choose u hu hstep hprefix using hchain
  let C := (p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate
  let E := (‖w₀‖ + 1) ^ 2 / 2 + (b - a) * (B * (spatialMeasure D).real univ + C * S ^ p.conjugate)
  have hB' : 0 ≤ B * (spatialMeasure D).real univ := mul_nonneg hB measureReal_nonneg
  have hC : 0 ≤ C := div_nonneg (Real.rpow_nonneg (mul_nonneg p.pos.le (half_pos hc).le) _) (by
    exact (Real.HolderConjugate.conjExponent p.one_lt).symm.pos.le)
  have hE : 0 ≤ E := by
    exact add_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
      (mul_nonneg (sub_nonneg.mpr hab.le) (add_nonneg hB' (mul_nonneg hC (Real.rpow_nonneg hS _))))
  have hbnd (m : ℕ) : ‖j (v₀ m)‖ ^ 2 / 2 ≤ (‖w₀‖ + 1) ^ 2 / 2 :=
    div_le_div_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hv₀norm m)) (by norm_num)
  have hsum (m : ℕ) : (∑ k : Fin (m + 1), h m * (B * (spatialMeasure D).real univ + C * ‖g m k‖ ^ p.conjugate)) ≤
        (b - a) * (B * (spatialMeasure D).real univ + C * S ^ p.conjugate) := by
    calc
      _ ≤ ∑ _k : Fin (m + 1), h m * (B * (spatialMeasure D).real univ + C * S ^ p.conjugate) := by
        exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hg m k)
            (Real.HolderConjugate.conjExponent p.one_lt).symm.pos.le) hC)) (hh m).le)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        change ((m + 1 : ℕ) : ℝ) * ((b - a) / ((m + 1 : ℕ) : ℝ)) * _ = _
        rw [mul_div_cancel₀ _ (by positivity)]
  refine ⟨f, c, E, S, L, u, hf, hfB, hForce, hc, hE, hS, hL,
    hv₀.congr (fun m => congrArg j (hu m).symm),
    hv₀rate.congr (fun m => by rw [hu]), ?_, ?_, ?_, ?_⟩
  · intro m k v
    have hval' := congrArg (fun F : StrongDual ℝ V => F v) (hstep m k)
    simpa only [add_apply, smul_apply, smul_eq_mul, hval,
      FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply, s, t,
      uniformTime_succ_sub, h] using hval'
  · intro m k
    rw [eq_sub_of_add_eq (hstep m k)]
    exact (norm_sub_le _ _).trans (add_le_add (hg m k) (hgrowth m k _))
  · intro m i
    have hup := hprefix m i
    have hj : 0 ≤ ∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells i,
        ‖j (u m k.succ) - j (u m k.castSucc)‖ ^ 2 / 2 := by
      exact Finset.sum_nonneg fun _ _ => by positivity
    have hv : 0 ≤ ∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells i,
        h m * (c / 2) * ‖u m k.succ‖ ^ p.val := by
      exact Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hh m).le (half_pos hc).le)
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (PParabolic.Existence.Internal.Replacement.precedingCells i))
      (f := fun k => h m * (B * (spatialMeasure D).real univ + C * ‖g m k‖ ^ p.conjugate))
      (fun _ _ _ => mul_nonneg (hh m).le (add_nonneg hB' (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))))
    dsimp only [E]
    linarith only [hup, hj, hv, hbnd m, hsub.trans (hsum m)]
  · intro m
    have hup := hprefix m (Fin.last (m + 1))
    rw [PParabolic.Existence.Internal.Replacement.precedingCells_last] at hup
    dsimp only [E]
    linarith only [hup, div_nonneg (sq_nonneg ‖j (u m (Fin.last (m + 1)))‖) (by norm_num : (0 : ℝ) ≤ 2), hbnd m, hsum m]

open PParabolic.FunctionSpaces.Internal.Evolution (affineProfile uniformRamp
  uniformCellIndex uniformCellIndex_mem uniformCellIndex_eq_iff uniformStepProfile
  uniformStepProfile_apply uniformTime_zero uniformTime_last uniformTime_val)

/-- The uniform source mesh is a grid for the compactness theorem. -/
private abbrev stoppedUniformGrid {a b : ℝ} (hab : a < b) (m : ℕ) : Grid a b hab where
  intervals := m
  node k := (uniformTime hab (Nat.succ_pos m) k).val
  strict := by
    intro i j hij
    simp only [uniformTime_val]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij)
      (uniformStep_pos hab (Nat.succ_pos m))) _
  first := by simp only [uniformTime_zero, FunctionSpaces.Internal.Evolution.initialTime_val]
  last := by simp only [uniformTime_last, FunctionSpaces.Internal.Evolution.terminalTime_val]

private theorem stopped_uniform_grid_length {a b : ℝ} (hab : a < b) (m : ℕ)
    (k : Fin (m + 1)) : gridLength (stoppedUniformGrid hab m) k = uniformStep a b (m + 1) :=
  uniformTime_succ_sub hab (Nat.succ_pos m) k

private theorem stopped_uniform_grid_mesh {a b : ℝ} (hab : a < b) (m : ℕ) :
    gridMesh (stoppedUniformGrid hab m) = uniformStep a b (m + 1) := by
  have he : range (gridLength (stoppedUniformGrid hab m)) = {uniformStep a b (m + 1)} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact mem_singleton_iff.mpr (stopped_uniform_grid_length hab m i)
    · rintro rfl
      exact ⟨0, stopped_uniform_grid_length hab m 0⟩
  rw [gridMesh, he, csSup_singleton]

private theorem stopped_uniform_grid_step {E : Type*} [AddCommGroup E]
    {a b : ℝ} (hab : a < b) (m : ℕ) (u : Fin (m + 2) → E) (t : Time a b) :
    step (stoppedUniformGrid hab m) u t =
      uniformStepProfile hab (Nat.succ_pos m) (fun k => u k.succ) t := by
  classical
  let k := uniformCellIndex hab (Nat.succ_pos m) t
  unfold FunctionSpaces.Internal.Evolution.IntervalPartition.step
  rw [uniformStepProfile_apply]
  refine Finset.sum_eq_single_of_mem k (Finset.mem_univ _) ?_ |>.trans ?_
  · intro i _ hi
    apply indicator_of_notMem
    intro hit
    exact hi ((uniformCellIndex_eq_iff hab (Nat.succ_pos m) t i).mpr hit).symm
  · exact indicator_of_mem (uniformCellIndex_mem hab (Nat.succ_pos m) t) _

private theorem stopped_uniform_grid_slope {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℝ} (hab : a < b) (m : ℕ) (u : Fin (m + 2) → E) (t : Time a b) :
    slope (stoppedUniformGrid hab m) u t = uniformStepProfile hab (Nat.succ_pos m)
      (fun k => (uniformStep a b (m + 1))⁻¹ • (u k.succ - u k.castSucc)) t := by
  classical
  let k := uniformCellIndex hab (Nat.succ_pos m) t
  unfold FunctionSpaces.Internal.Evolution.IntervalPartition.slope
  rw [uniformStepProfile_apply]
  refine Finset.sum_eq_single_of_mem k (Finset.mem_univ _) ?_ |>.trans ?_
  · intro i _ hi
    apply indicator_of_notMem
    intro hit
    exact hi ((uniformCellIndex_eq_iff hab (Nat.succ_pos m) t i).mpr hit).symm
  · have hm : t ∈ gridCell (stoppedUniformGrid hab m) k := uniformCellIndex_mem hab (Nat.succ_pos m) t
    rw [indicator_of_mem hm, stopped_uniform_grid_length]

private theorem stopped_uniform_grid_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) (m : ℕ) (u : Fin (m + 2) → E) (t : ClosedTime a b) :
    affine (stoppedUniformGrid hab m) u t = affineProfile hab (Nat.succ_pos m) u t := by
  unfold FunctionSpaces.Internal.Evolution.IntervalPartition.affine affineProfile
  refine congrArg (u 0 + ·) (Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg (· • (u i.succ - u i.castSucc)) ?_
  unfold uniformRamp
  rw [stopped_uniform_grid_length]
  change min 1 (max 0 ((t.val - (uniformTime hab (Nat.succ_pos m) i.castSucc).val) /
    uniformStep a b (m + 1))) = _
  rw [← min_div_div_right (uniformStep_pos hab (Nat.succ_pos m)).le,
    ← max_div_div_right (uniformStep_pos hab (Nat.succ_pos m)).le, zero_div,
    div_self (uniformStep_pos hab (Nat.succ_pos m)).ne', max_comm, min_comm]

open PParabolic.FunctionSpaces.Internal.Evolution (map_affineProfile
  integral_rpow_affineProfile_le_initial norm_affineProfile_le integral_norm_rpow_uniformStepProfile
  memLp_uniformStepProfile)

/-- Turn integral bounds into extended-real norms using the literal Bochner exponent. -/
private theorem eLpNorm_le_of_power_budget {X : Type*} [NormedAddCommGroup X]
    {a b : ℝ} (p : Exponent) {f : Time a b → X}
    (hf : MemLp f p.q (timeMeasure a b)) {B : ℝ}
    (hB : (∫ t, ‖f t‖ ^ p.val ∂timeMeasure a b) ≤ B) :
    eLpNorm f p.q (timeMeasure a b) ≤ ENNReal.ofReal (B ^ p.val⁻¹) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm p.q_ne_zero p.q_lt_top.ne, Exponent.q_toReal]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) hB (inv_nonneg.mpr p.pos.le))

/-- All the discrete compactness estimates for the actual grid follow from the
prefix energy and cell derivative growth. -/
private theorem stopped_euler_compactness_budgets {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : V →L[ℝ] H) (p : Exponent) {a b : ℝ} (hab : a < b)
    (u : ∀ m : ℕ, Fin (m + 2) → V) {c E S Λ L : ℝ}
    (hc : 0 < c) (hE : 0 ≤ E) (hS : 0 ≤ S) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L)
    (hinit : Tendsto (fun m => uniformStep a b (m + 1) * ‖u m 0‖ ^ p.val) atTop (𝓝 0))
    (hK : ∀ m k, ‖j (u m k)‖ ^ 2 / 2 ≤ E)
    (henergy : ∀ m, (∑ k : Fin (m + 1), uniformStep a b (m + 1) * (c / 2) * ‖u m k.succ‖ ^ p.val) ≤ E)
    (hd : ∀ (m : ℕ) (k : Fin (m + 1)), ‖(uniformStep a b (m + 1))⁻¹ •
      hToDual j (j (u m k.succ) - j (u m k.castSucc))‖ ≤ S + Λ * (L + ‖u m k.succ‖) ^ (p.val - 1)) :
    let τ := stoppedUniformGrid hab
    (∃ M : ℝ≥0∞, M < ∞ ∧ ∀ m,
      eLpNorm (step (τ m) (u m)) p.q (timeMeasure a b) ≤ M ∧
      eLpNorm (fun t : Time a b => affine (τ m) (u m) (Time.toClosed t)) p.q (timeMeasure a b) ≤ M ∧
      eLpNorm (fun t : Time a b => j (step (τ m) (u m) t)) ∞ (timeMeasure a b) ≤ M ∧
      eLpNorm (fun t : Time a b => j (affine (τ m) (u m) (Time.toClosed t))) ∞ (timeMeasure a b) ≤ M ∧
      eLpNorm (fun t : Time a b => hToDual j (j (FunctionSpaces.Internal.Evolution.IntervalPartition.slope
        (τ m) (u m) t))) p.dual.q (timeMeasure a b) ≤ M) ∧
    Tendsto (fun m => eLpNorm (fun t : Time a b => hToDual j
      (j (step (τ m) (u m) t) - j (affine (τ m) (u m) (Time.toClosed t))))
      p.dual.q (timeMeasure a b)) atTop (𝓝 0) := by
  dsimp only
  let μ := timeMeasure a b
  let h (m : ℕ) := uniformStep a b (m + 1)
  let hpos (m : ℕ) := uniformStep_pos hab (Nat.succ_pos m)
  let s (m : ℕ) (t : Time a b) := uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) t
  let P (m : ℕ) (t : Time a b) := affineProfile hab (Nat.succ_pos m) (u m) (Time.toClosed t)
  let J := hToDual j
  let d (m : ℕ) (k : Fin (m + 1)) := (h m)⁻¹ • J (j (u m k.succ) - j (u m k.castSucc))
  let D (m : ℕ) (t : Time a b) := uniformStepProfile hab (Nat.succ_pos m) (d m) t
  have hD (m : ℕ) (t : Time a b) : hToDual j (j
      (FunctionSpaces.Internal.Evolution.IntervalPartition.slope (stoppedUniformGrid hab m) (u m) t)) = D m t := by
    rw [stopped_uniform_grid_slope, uniformStepProfile_apply]
    change J (j ((h m)⁻¹ • (_ - _))) = (h m)⁻¹ • J (j (u m (uniformCellIndex hab (Nat.succ_pos m) t).succ) -
      j (u m (uniformCellIndex hab (Nat.succ_pos m) t).castSucc))
    rw [map_smul, map_smul, map_sub]
  have hs (m : ℕ) : MemLp (s m) p.q μ := memLp_uniformStepProfile hab (Nat.succ_pos m) _ _
  have hP (m : ℕ) : MemLp (P m) p.q μ :=
    Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) _ _
  have hdm (m : ℕ) : MemLp (D m) p.dual.q μ := memLp_uniformStepProfile hab (Nat.succ_pos m) _ _
  let B := E / (c / 2)
  have hB : 0 ≤ B := div_nonneg hE (half_pos hc).le
  have hsB m : (∫ t, ‖s m t‖ ^ p.val ∂μ) ≤ B := by
    rw [show (∫ t, ‖s m t‖ ^ p.val ∂μ) = h m * ∑ k : Fin (m + 1), ‖u m k.succ‖ ^ p.val from
      integral_norm_rpow_uniformStepProfile hab (Nat.succ_pos m) _ _]
    apply (le_div_iff₀ (half_pos hc)).mpr
    have he := henergy m
    rw [← Finset.mul_sum] at he
    calc
      (h m * ∑ k : Fin (m + 1), ‖u m k.succ‖ ^ p.val) * (c / 2) =
          h m * (c / 2) * ∑ k : Fin (m + 1), ‖u m k.succ‖ ^ p.val := by ring
      _ ≤ _ := he
  obtain ⟨B₀, hB₀, hb₀⟩ := Existence.Internal.Evolution.exists_nonneg_bound_of_tendsto_zero hinit
  let BA := 2 ^ (p.val - 1) * (B₀ + 2 * B)
  have hBA : 0 ≤ BA := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity)
  have hPA m : (∫ t, ‖P m t‖ ^ p.val ∂μ) ≤ BA := by
    apply (integral_rpow_affineProfile_le_initial p hab (Nat.succ_pos m) (u m)).trans
    have hp := hsB m
    rw [show (∫ t, ‖s m t‖ ^ p.val ∂μ) = h m * ∑ k : Fin (m + 1), ‖u m k.succ‖ ^ p.val from
      integral_norm_rpow_uniformStepProfile hab (Nat.succ_pos m) _ _] at hp
    change 2 ^ (p.val - 1) * h m * (‖u m 0‖ ^ p.val + 2 * ∑ k : Fin (m + 1), ‖u m k.succ‖ ^ p.val) ≤ BA
    rw [mul_assoc, mul_add, show h m * (2 * ∑ k : Fin (m + 1), ‖u m k.succ‖ ^ p.val) =
      2 * (h m * ∑ k : Fin (m + 1), ‖u m k.succ‖ ^ p.val) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add (hb₀ m) (mul_le_mul_of_nonneg_left hp (by norm_num)))
      (Real.rpow_nonneg (by norm_num) _)
  let M₀ := Real.sqrt (2 * E)
  have hM₀ : 0 ≤ M₀ := Real.sqrt_nonneg _
  have hK' (m : ℕ) (k : Fin (m + 2)) : ‖j (u m k)‖ ≤ M₀ :=
    Real.le_sqrt_of_sq_le (by linarith only [hK m k])
  have hsTop m : eLpNorm (fun t => j (s m t)) ∞ μ ≤ ENNReal.ofReal M₀ := by
    have hm : MemLp (s m) p.q μ := memLp_uniformStepProfile hab (Nat.succ_pos m) _ _
    rw [eLpNorm_exponent_top (j.continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable)]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun t => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hK' m (uniformCellIndex hab (Nat.succ_pos m) t).succ))
  have hPTop m : eLpNorm (fun t => j (P m t)) ∞ μ ≤ ENNReal.ofReal M₀ := by
    have hm : MemLp (P m) p.q μ := Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) _ _
    rw [eLpNorm_exponent_top (j.continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable)]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun t => by
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      change ‖j (affineProfile hab (Nat.succ_pos m) (u m) (Time.toClosed t))‖ ≤ M₀
      rw [map_affineProfile]
      exact norm_affineProfile_le hab (Nat.succ_pos m) _ (hK' m) _)
  let C := (S + Λ) ^ p.conjugate * 2 ^ (p.val - 1)
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (add_nonneg hS hΛ) _)
    (Real.rpow_nonneg (by norm_num) _)
  have hpow (x : ℝ) (hx : 0 ≤ x) :
      (S + Λ * (L + x) ^ (p.val - 1)) ^ p.conjugate ≤ C * ((L + 1) ^ p.val + x ^ p.val) := by
    have hpos' := (Real.HolderConjugate.conjExponent p.one_lt).symm.pos.le
    have hp' := sub_nonneg.mpr p.one_lt.le
    have hbase : 1 ≤ L + 1 + x := by linarith only [hL, hx]
    have hb : (L + x) ^ (p.val - 1) ≤ (L + 1 + x) ^ (p.val - 1) :=
      Real.rpow_le_rpow (add_nonneg hL hx) (by linarith) hp'
    have hb₁ : 1 ≤ (L + 1 + x) ^ (p.val - 1) := Real.one_le_rpow hbase hp'
    have hconj : (p.val - 1) * p.conjugate = p.val := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (sub_pos.mpr p.one_lt).ne'
    calc
      _ ≤ ((S + Λ) * (L + 1 + x) ^ (p.val - 1)) ^ p.conjugate := by
        apply Real.rpow_le_rpow (by positivity) _ hpos'
        rw [add_mul]
        exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb₁ hS)
          (mul_le_mul_of_nonneg_left hb hΛ)
      _ = (S + Λ) ^ p.conjugate * (L + 1 + x) ^ p.val := by
        rw [Real.mul_rpow (add_nonneg hS hΛ) (Real.rpow_nonneg (zero_le_one.trans hbase) _),
          ← Real.rpow_mul (zero_le_one.trans hbase), hconj]
      _ ≤ _ := by
        have ha : 0 ≤ L + 1 := by positivity
        have hsum : (L + 1 + x) ^ p.val ≤ 2 ^ (p.val - 1) * ((L + 1) ^ p.val + x ^ p.val) := by
          exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
            (⟨L + 1, ha⟩ : NNReal) (⟨x, hx⟩ : NNReal) p.one_lt.le
        rw [show C = (S + Λ) ^ p.conjugate * 2 ^ (p.val - 1) from rfl, mul_assoc]
        exact mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (add_nonneg hS hΛ) _)
  let BD := C * ((μ.real univ) * (L + 1) ^ p.val + B)
  have hBD m : (∫ t, ‖D m t‖ ^ p.conjugate ∂μ) ≤ BD := by
    have hi := (hs m).integrable_norm_rpow'
    have hi' : Integrable (fun t => ‖s m t‖ ^ p.val) μ := by
      simpa only [Exponent.q_toReal] using hi
    calc
      _ ≤ ∫ t, C * ((L + 1) ^ p.val + ‖s m t‖ ^ p.val) ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
          (((integrable_const _).add hi').const_mul _) (Eventually.of_forall fun t => ?_)
        exact (Real.rpow_le_rpow (norm_nonneg _) (hd m (uniformCellIndex hab (Nat.succ_pos m) t))
          (Real.HolderConjugate.conjExponent p.one_lt).symm.pos.le).trans (hpow _ (norm_nonneg _))
      _ ≤ BD := by
        rw [integral_const_mul, integral_add (integrable_const _) hi', integral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hsB m)) hC
  let B' := B ^ p.val⁻¹ + BA ^ p.val⁻¹ + M₀ + BD ^ p.dual.val⁻¹
  have hBD' : 0 ≤ BD := mul_nonneg hC
    (add_nonneg (mul_nonneg measureReal_nonneg (Real.rpow_nonneg (by positivity) _)) hB)
  have rB : 0 ≤ B ^ p.val⁻¹ := Real.rpow_nonneg hB _
  have rBA : 0 ≤ BA ^ p.val⁻¹ := Real.rpow_nonneg hBA _
  have rBD : 0 ≤ BD ^ p.dual.val⁻¹ := Real.rpow_nonneg hBD' _
  refine ⟨⟨ENNReal.ofReal B', ENNReal.ofReal_lt_top, fun m => ?_⟩, ?_⟩
  · change eLpNorm (fun t => step (stoppedUniformGrid hab m) (u m) t) p.q μ ≤ _ ∧ _
    simp only [stopped_uniform_grid_step, stopped_uniform_grid_affine, hD]
    change eLpNorm (s m) p.q μ ≤ ENNReal.ofReal B' ∧ eLpNorm (P m) p.q μ ≤ ENNReal.ofReal B' ∧
      eLpNorm (fun t => j (s m t)) ∞ μ ≤ ENNReal.ofReal B' ∧
      eLpNorm (fun t => j (P m t)) ∞ μ ≤ ENNReal.ofReal B' ∧
      eLpNorm (D m) p.dual.q μ ≤ ENNReal.ofReal B'
    exact ⟨(eLpNorm_le_of_power_budget p (hs m) (hsB m)).trans (ENNReal.ofReal_le_ofReal (by dsimp only [B']; linarith)),
      (eLpNorm_le_of_power_budget p (hP m) (hPA m)).trans (ENNReal.ofReal_le_ofReal (by dsimp only [B']; linarith)),
      (hsTop m).trans (ENNReal.ofReal_le_ofReal (by dsimp only [B']; linarith)),
      (hPTop m).trans (ENNReal.ofReal_le_ofReal (by dsimp only [B']; linarith)),
      (eLpNorm_le_of_power_budget p.dual (hdm m) (hBD m)).trans (ENNReal.ofReal_le_ofReal (by dsimp only [B']; linarith))⟩
  · simp only [stopped_uniform_grid_step, stopped_uniform_grid_affine]
    let g (m : ℕ) (t : Time a b) := J (j (s m t) - j (P m t))
    have hgm m : MemLp (g m) p.dual.q μ := by
      apply (J.comp_memLp' (j.comp_memLp'
        ((memLp_uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) p.dual.q).sub
          (Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) (u m) p.dual.q)))).ae_eq
      exact Eventually.of_forall fun t => congrArg J (map_sub j (s m t) (P m t))
    have hgB m : (∫ t, ‖g m t‖ ^ p.dual.val ∂μ) ≤ (h m) ^ p.conjugate * BD := by
      have he := Existence.Internal.Evolution.affineProfile_sub_step_eq hab (Nat.succ_pos m) (u m)
      have hgpt (t : Time a b) : ‖g m t‖ ≤ h m * ‖D m t‖ := by
        let k := uniformCellIndex hab (Nat.succ_pos m) t
        let θ := 1 - (t.val - (uniformTime hab (Nat.succ_pos m) k.castSucc).val) / h m
        have ht := uniformCellIndex_mem hab (Nat.succ_pos m) t
        have hθ : 0 ≤ θ ∧ θ ≤ 1 := by
          refine ⟨sub_nonneg.mpr ((div_le_one (hpos m)).mpr ?_),
            sub_le_self _ (div_nonneg (sub_nonneg.mpr ht.1.le) (hpos m).le)⟩
          rw [← uniformTime_succ_sub hab (Nat.succ_pos m) k]
          exact sub_le_sub_right ht.2 _
        have hvec : g m t = (θ * h m) • D m t := by
          change J (j (s m t) - j (P m t)) = _
          rw [← map_sub, ← neg_sub, he t, neg_smul, neg_neg, map_smul, map_smul, map_sub]
          change θ • J (j (u m k.succ) - j (u m k.castSucc)) = _
          rw [show D m t = d m k from rfl, show d m k = (h m)⁻¹ • J
              (j (u m k.succ) - j (u m k.castSucc)) from rfl, smul_smul, map_sub,
            mul_assoc, mul_inv_cancel₀ (hpos m).ne', mul_one]
        rw [hvec, norm_smul, Real.norm_of_nonneg (mul_nonneg hθ.1 (hpos m).le)]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hpos m).le hθ.2) (norm_nonneg _)
      have hi : Integrable (fun t => ‖D m t‖ ^ p.conjugate) μ := by
        simpa only [Exponent.q_toReal, Exponent.dual_val] using (hdm m).integrable_norm_rpow'
      have hb := integral_mono_of_nonneg (Eventually.of_forall fun t =>
        Real.rpow_nonneg (norm_nonneg (g m t)) p.conjugate)
        (hi.const_mul ((h m) ^ p.conjugate)) (Eventually.of_forall fun t => by
          change ‖g m t‖ ^ p.conjugate ≤ (h m) ^ p.conjugate * ‖D m t‖ ^ p.conjugate
          rw [← Real.mul_rpow (show 0 ≤ h m from (hpos m).le) (norm_nonneg _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hgpt t)
            (Real.HolderConjugate.conjExponent p.one_lt).symm.pos.le)
      rw [integral_const_mul] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left (hBD m) (Real.rpow_nonneg (hpos m).le _))
    have hhlim : Tendsto h atTop (𝓝 0) := Existence.Internal.Evolution.tendsto_uniformStep_succ a b
    have hp₁ : 0 < p.conjugate := (Real.HolderConjugate.conjExponent p.one_lt).symm.pos
    have hp₂ : 0 < p.dual.val⁻¹ := inv_pos.mpr p.dual.pos
    have h₁ := hhlim.rpow_const (Or.inr hp₁.le)
    have h₂ := (h₁.mul_const BD).rpow_const (Or.inr hp₂.le)
    have hlim' : Tendsto (fun m => ENNReal.ofReal (((h m) ^ p.conjugate * BD) ^ p.dual.val⁻¹)) atTop (𝓝 0) := by
      simpa only [Real.zero_rpow hp₁.ne', zero_mul, Real.zero_rpow hp₂.ne', ENNReal.ofReal_zero]
        using ENNReal.tendsto_ofReal h₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
      (fun _ => bot_le) (fun m => eLpNorm_le_of_power_budget p.dual (hgm m) (hgB m))

/-- The diagonal inequality identifies the physical flux of the actual field on
the measure used for the weak limits. This also applies on each shorter slab. -/
private theorem coefficient_flux_of_weak_diagonal {α : Type*} [MeasurableSpace α] {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {μ : Measure α} (x : α → Space n × ℝ) (hx : Measurable x) (hμ : μ.map x ≤ volume)
    (G : ℕ → Lp (HilbertVec n) p.q μ) (g : Lp (HilbertVec n) p.q μ)
    (Q : ℕ → Lp (HilbertVec n) p.dual.q μ) (q : Lp (HilbertVec n) p.dual.q μ)
    (hQ : ∀ k, (Q k : α → HilbertVec n) =ᵐ[μ] fun z => A (x z) (G k z))
    (hGlim : ∀ L : StrongDual ℝ (Lp (HilbertVec n) p.q μ),
      Tendsto (fun k => L (G k)) atTop (𝓝 (L g)))
    (hQlim : ∀ L : StrongDual ℝ (Lp (HilbertVec n) p.dual.q μ),
      Tendsto (fun k => L (Q k)) atTop (𝓝 (L q)))
    (hdiag : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      (∫ z, inner ℝ (Q k z) (G k z) ∂μ) ≤ (∫ z, inner ℝ (q z) (g z) ∂μ) + ε) :
    (q : α → HilbertVec n) =ᵐ[μ] fun z => A (x z) (g z) := by
  let F : α → HilbertVec n → HilbertVec n := fun z => A (x z)
  have hm (r : HilbertVec n) : AEStronglyMeasurable (fun z => F z r) μ :=
    (IsPStructure.measurable (p := p) (ν := ν) (Λ := Λ) (𝒜 := A) r |>.comp hx).aestronglyMeasurable
  have hc : ∀ᵐ z ∂μ, Continuous (F z) :=
    ae_of_ae_map hx.aemeasurable (ae_mono hμ (IsPStructure.continuous (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)))
  have hg : MemLp (fun _ : α => (0 : ℝ)) p.dual.q μ := by
    change MemLp (0 : α → ℝ) p.dual.q μ
    exact MemLp.zero
  have hbound : ∀ᵐ z ∂μ, ∀ J, ‖F z J‖ ≤ Λ * ((fun _ : α => (0 : ℝ)) z + ‖J‖ ^ (p.val - 1)) := by
    filter_upwards [ae_of_ae_map hx.aemeasurable (ae_mono hμ (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)))]
      with z hz J
    simpa only [zero_add] using hz J
  have hmono : ∀ᵐ z ∂μ, ∀ (u v : HilbertVec n), 0 ≤ inner ℝ (F z u - F z v) (u - v) := by
    filter_upwards [ae_of_ae_map hx.aemeasurable (ae_mono hμ (IsPStructure.strictMono (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)))]
      with z hz u v
    by_cases h : u = v
    · rw [h, sub_self, inner_zero_left]
    · exact (hz _ _ h).le
  let N := PParabolic.Analysis.Internal.vectorNemytskii p F hm hc _ hg Λ hbound
  have hQ' (k : ℕ) : Q k = N (G k) := by
    apply Lp.ext
    exact (hQ k).trans (PParabolic.Analysis.Internal.coeFn_vectorNemytskii
      p F hm hc _ hg Λ hbound (G k)).symm
  have hQlim' (L : StrongDual ℝ (Lp (HilbertVec n) p.dual.q μ)) :
      Tendsto (fun k => L (N (G k))) atTop (𝓝 (L q)) := (hQlim L).congr fun k => congrArg L (hQ' k)
  have hdiag' (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop,
      (∫ z, inner ℝ (F z (G k z)) (G k z) ∂μ) ≤ (∫ z, inner ℝ (q z) (g z) ∂μ) + ε := by
    filter_upwards [hdiag ε hε] with k hk
    convert hk using 1
    apply integral_congr_ae
    filter_upwards [hQ k] with z hz
    rw [hz]
  exact (Equation.Internal.vector_minty_identification p F hm hc _ hg Λ hbound hmono
    G g q hGlim hQlim' hdiag').2.2

/-- The product flux pairing gives one actual dual profile, so weak flux limits
can be tested through a bounded linear map before Minty identification. -/
private theorem exists_joint_flux_to_dirichlet_dual {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (a b : ℝ) :
    ∃ B : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D a b) →L[ℝ]
        Lp (DirichletDual hn p hD hDb) p.dual.q (timeMeasure a b),
      ∀ F, ∀ᵐ t ∂timeMeasure a b, ∀ v : DirichletSpace hn p hD hDb,
        B F t v = ∫ x, inner ℝ (F (x,t)) (v.gradientLp x) ∂spatialMeasure D := by
  let : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  obtain ⟨e, he, _⟩ := FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
    hDb a b (E := HilbertVec n) p.dual
  let T := DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := hD) (hb := hDb)
  let B := (T.compLpL p.dual.q (timeMeasure a b)).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨B, fun F => ?_⟩
  filter_upwards [T.coeFn_compLpL (e F), he F] with t ht htF v
  change (T.compLpL p.dual.q (timeMeasure a b) (e F)) t v = _
  rw [ht, DirichletSpace.fluxDensityToDual_apply]
  apply integral_congr_ae
  filter_upwards [htF] with x hx
  rw [hx]

/-- The uniform Euler approximations select a weak V profile and a weak dual
slope on one subsequence. The weak formula keeps the prescribed bottom value. -/
private theorem exists_stopped_euler_linear_limits {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} (hab : a < b) (w₀ : ValueLp D)
    (u : ∀ m : ℕ, Fin (m + 2) → DirichletSpace hn p hD hDb)
    {c E S Λ L : ℝ} (hc : 0 < c) (hE : 0 ≤ E) (hS : 0 ≤ S) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) :
    let V := DirichletSpace hn p hD hDb
    let j := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
      (hn := hn) (p := p) (ho := hD) (hb := hDb) he
    let h := fun m : ℕ => uniformStep a b (m + 1)
    Tendsto (fun m => j (u m 0)) atTop (𝓝 w₀) →
    Tendsto (fun m => h m * ‖u m 0‖ ^ p.val) atTop (𝓝 0) →
    (∀ m k, ‖j (u m k)‖ ^ 2 / 2 ≤ E) →
    (∀ m, (∑ k : Fin (m + 1), h m * (c / 2) * ‖u m k.succ‖ ^ p.val) ≤ E) →
    (∀ (m : ℕ) (k : Fin (m + 1)), ‖(h m)⁻¹ • hToDual j
        (j (u m k.succ) - j (u m k.castSucc))‖ ≤ S + Λ * (L + ‖u m k.succ‖) ^ (p.val - 1)) →
    let μ := timeMeasure a b
    let v := fun m => uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ)
    let Vbar (m : ℕ) := (memLp_uniformStepProfile hab (Nat.succ_pos m)
      (fun k => u m k.succ) p.q).toLp (v m)
    let Dbar (m : ℕ) := FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp
      (hn := hn) (p := p) (ho := hD) (hb := hDb) he hab (Nat.succ_pos m) (fun k => j (u m k))
    ∃ (σ : ℕ → ℕ) (z : Lp V p.q μ) (d : Lp (StrongDual ℝ V) p.dual.q μ), StrictMono σ ∧
      (∀ R : StrongDual ℝ (Lp V p.q μ), Tendsto (fun m => R (Vbar (σ m))) atTop (𝓝 (R z))) ∧
      (∀ R : StrongDual ℝ (Lp (StrongDual ℝ V) p.dual.q μ),
        Tendsto (fun m => R (Dbar (σ m))) atTop (𝓝 (R d))) ∧
      Tendsto (fun m => eLpNorm (fun t => j (v (σ m) t) - j (z t)) p.q μ) atTop (𝓝 0) ∧
      MemLp (fun t => j (z t)) ∞ μ ∧
      ∀ (v : V) (η : ℝ → ℝ), ContDiffOn ℝ 1 η (Icc a b) →
        (∃ c ∈ Ioo a b, EqOn η (fun _ => 0) (Icc c b)) →
        -(∫ t : Time a b, inner ℝ (j (z t)) (j v) * deriv η t.val ∂μ) =
          inner ℝ w₀ (j v) * η a + ∫ t : Time a b, d t v * η t.val ∂μ := by
  intro V j h hstart hinit hheight henergy hd μ v Vbar Dbar
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  have hj : Function.Injective j := DirichletSpace.toValueLp_injective he
  have hden : DenseRange j := DirichletSpace.denseRange_toValueContinuousLinearMap he
  have hcmp : IsCompactOperator j := DirichletSpace.isCompactOperator_toValueContinuousLinearMap he
  obtain ⟨⟨M, hM, hbudget⟩, hgap⟩ := stopped_euler_compactness_budgets j p hab u
    hc hE hS hΛ hL hinit hheight henergy hd
  let τ := stoppedUniformGrid hab
  have hmesh : Tendsto h atTop (𝓝 0) := Existence.Internal.Evolution.tendsto_uniformStep_succ a b
  have hanti : Antitone h := fun x y hxy => div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le)
    (by change 0 < ((x + 1 : ℕ) : ℝ); positivity) (Nat.cast_le.mpr (Nat.add_le_add_right hxy 1))
  have hvs (m : ℕ) : step (τ m) (u m) = v m := funext (stopped_uniform_grid_step hab m (u m))
  have hwa (m : ℕ) : (fun t : Time a b => affine (τ m) (u m) (Time.toClosed t)) =
      (fun t : Time a b => affineProfile hab (Nat.succ_pos m) (u m) (Time.toClosed t)) :=
    funext fun t => stopped_uniform_grid_affine hab m (u m) (Time.toClosed t)
  obtain ⟨σ, U, _, hσ, hU, _, _, hstrong, _⟩ := stopped_dirichlet_discrete_compactness p D
    j hj hden hcmp a b hab τ u h hanti hmesh (fun m => (stopped_uniform_grid_mesh hab m).le)
    ⟨M, hM, hbudget⟩ hgap
  let B := M.toReal
  let H := hU.toLp U
  let jL := j.compLpL p.q μ
  have hvLp m : MemLp (v m) p.q μ := memLp_uniformStepProfile hab (Nat.succ_pos m) _ _
  have hvCoe m : (Vbar m : Time a b → V) =ᵐ[μ] v m := (hvLp m).coeFn_toLp
  have hvB : ∃ C : ℝ, ∀ k, ‖Vbar (σ k)‖ ≤ C := by
    refine ⟨B, fun k => ?_⟩
    rw [Lp.norm_def, eLpNorm_congr_ae (hvCoe _)]
    apply ENNReal.toReal_mono hM.ne
    rw [← hvs]
    exact (hbudget (σ k)).1
  obtain ⟨z, κ, hκ, _, hz, _⟩ := FunctionSpaces.Internal.BochnerFoundations.exists_time_bochner_weak_subsequence
    hab p DirichletSpace.surjective_inclusionInDoubleDual (fun k => Vbar (σ k)) hvB
  have hdCoe (m : ℕ) : (Dbar m : Time a b → StrongDual ℝ V) =ᵐ[μ] fun t => hToDual j
      (j (FunctionSpaces.Internal.Evolution.IntervalPartition.slope (τ m) (u m) t)) := by
    apply (FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp_coeFn
      he hab (Nat.succ_pos m) (fun k => j (u m k))).trans
    apply Eventually.of_forall
    intro t
    change _ = hToDual j (j (FunctionSpaces.Internal.Evolution.IntervalPartition.slope
      (stoppedUniformGrid hab m) (u m) t))
    rw [stopped_uniform_grid_slope, FunctionSpaces.Internal.Evolution.affineDualDerivative,
      uniformStepProfile_apply, uniformStepProfile_apply, FunctionSpaces.Internal.Evolution.affineDualSlopes,
      map_smul, map_sub]
    rw [map_smul, map_sub, map_smul, map_sub]
    rfl
  have hdB : ∃ C : ℝ, ∀ k, ‖Dbar (σ (κ k))‖ ≤ C := by
    refine ⟨B, fun k => ?_⟩
    rw [Lp.norm_def, eLpNorm_congr_ae (hdCoe _)]
    exact ENNReal.toReal_mono hM.ne ((hbudget (σ (κ k))).2.2.2.2)
  obtain ⟨d, ρ, hρ, _, hd, _⟩ := FunctionSpaces.Internal.BochnerFoundations.exists_time_bochner_weak_subsequence
    hab p.dual DirichletSpace.surjective_inclusionInDoubleDual_strongDual (fun k => Dbar (σ (κ k))) hdB
  let θ := σ ∘ κ ∘ ρ
  have hθ : StrictMono θ := hσ.comp (hκ.comp hρ)
  have hza (R : StrongDual ℝ (Lp V p.q μ)) :
      Tendsto (fun m => R (Vbar (θ m))) atTop (𝓝 (R z)) := (hz R).comp hρ.tendsto_atTop
  have hstrongH : Tendsto (fun k => jL (Vbar (σ k))) atTop (𝓝 H) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ U hU).mpr
    apply hstrong.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [j.coeFn_compLpL (Vbar (σ k)), hvCoe (σ k)] with t ht ht'
    change j (step (τ (σ k)) (u (σ k)) t) - U t = jL (Vbar (σ k)) t - U t
    rw [show jL (Vbar (σ k)) t = j (Vbar (σ k) t) from ht, ht', hvs]
  have hH : jL z = H := by
    have htests (R : StrongDual ℝ (Lp (ValueLp D) p.q μ)) : R (jL z) = R H :=
      tendsto_nhds_unique (hza (R.comp jL))
        ((R.continuous.tendsto _).comp (hstrongH.comp (hκ.tendsto_atTop.comp hρ.tendsto_atTop)))
    obtain ⟨R, _, hR⟩ := exists_dual_vector'' (𝕜 := ℝ) (jL z - H)
    rw [map_sub, htests R, sub_self] at hR
    exact sub_eq_zero.mp (norm_eq_zero.mp hR.symm)
  have hUeq : (fun t => j (z t)) =ᵐ[μ] U := by
    have hcoe := j.coeFn_compLpL z
    change (jL z : Time a b → ValueLp D) =ᵐ[μ] _ at hcoe
    rw [hH] at hcoe
    exact hcoe.symm.trans hU.coeFn_toLp
  have hvTop (m : ℕ) : ∀ᵐ t ∂μ, ‖j (v m t)‖ ≤ B := by
    have hb : eLpNorm (fun t => j (v m t)) ∞ μ ≤ M := by
      simpa only [stopped_uniform_grid_step] using (hbudget m).2.2.1
    filter_upwards [ae_eNorm_le_of_eLpNorm_top_bound hM hb] with t ht
    simpa only [toReal_enorm] using ENNReal.toReal_mono hM.ne ht
  have hzTop : MemLp (fun t => j (z t)) ∞ μ := by
    obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hstrongH).exists_seq_tendsto_ae
    apply memLp_top_of_bound (j.comp_memLp' (Lp.memLp z)).aestronglyMeasurable B
    have hs (m : ℕ) : (jL (Vbar m) : Time a b → ValueLp D) =ᵐ[μ] fun t => j (v m t) :=
      (j.coeFn_compLpL (Vbar m)).trans ((hvCoe m).fun_comp j)
    filter_upwards [hφ, ae_all_iff.mpr (fun k => hs (σ (φ k))), ae_all_iff.mpr (fun k => hvTop (σ (φ k))),
      j.coeFn_compLpL z, hU.coeFn_toLp] with t ht ht' hb hzt hu
    have heq : H t = j (z t) := hH ▸ hzt
    have hpoint : ‖H t‖ ≤ B := le_of_tendsto ht.norm (Eventually.of_forall fun k => ht' k ▸ hb k)
    change ‖j (z t)‖ ≤ B
    rw [← heq]
    exact hpoint
  have hS : Tendsto (fun m => eLpNorm (fun t => j (v (θ m) t) - j (z t)) p.q μ) atTop (𝓝 0) := by
    apply (hstrong.comp (hκ.tendsto_atTop.comp hρ.tendsto_atTop)).congr
    intro m
    apply eLpNorm_congr_ae
    filter_upwards [hUeq] with t ht
    change j (step (τ (θ m)) (u (θ m)) t) - U t = j (v (θ m) t) - j (z t)
    rw [hvs, ht]
  -- The affine/step discrepancy is small in H by the same Ehrling estimate.
  let W (m : ℕ) (t : Time a b) := affineProfile hab (Nat.succ_pos m) (u m) (Time.toClosed t)
  have hWL m : MemLp (W m) p.q μ := Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) _ _
  have hWTop m : ∀ᵐ t ∂μ, ‖j (W m t)‖ ≤ B := by
    have hb : eLpNorm (fun t => j (W m t)) ∞ μ ≤ M := by
      simpa only [stopped_uniform_grid_affine] using (hbudget m).2.2.2.1
    filter_upwards [ae_eNorm_le_of_eLpNorm_top_bound hM hb] with t ht
    simpa only [toReal_enorm] using ENNReal.toReal_mono hM.ne ht
  let Z (m : ℕ) := v m - W m
  have hZ m : MemLp (Z m) p.q μ := (hvLp m).sub (hWL m)
  have hZB m : (∫ t, ‖Z m t‖ ∂μ) ≤ B * μ.real univ ^ (1 - 1 / p.val) * 2 := by
    have hsB := integral_norm_le_lp_budget p (hvLp m).aestronglyMeasurable hM
      (by rw [← hvs]; exact (hbudget m).1)
    have hWB := integral_norm_le_lp_budget p (hWL m).aestronglyMeasurable hM
      (by change eLpNorm (fun t => affineProfile hab (Nat.succ_pos m) (u m) (Time.toClosed t)) p.q μ ≤ M;
          rw [← hwa]; exact (hbudget m).2.1)
    calc
      _ ≤ ∫ t, ‖v m t‖ + ‖W m t‖ ∂μ := integral_mono ((hZ m).integrable p.q_one_lt.le).norm
        (((hvLp m).integrable p.q_one_lt.le).norm.add ((hWL m).integrable p.q_one_lt.le).norm)
        (fun _ => norm_sub_le _ _)
      _ ≤ _ := by
        rw [integral_add ((hvLp m).integrable p.q_one_lt.le).norm ((hWL m).integrable p.q_one_lt.le).norm]
        linarith only [hsB, hWB]
  have hJZ m : MemLp (fun t => hToDual j (j (Z m t))) p.dual.q μ := by
    apply ((hToDual j).comp_memLp' (((j.comp_memLp' ((memLp_uniformStepProfile hab (Nat.succ_pos m)
      (fun k => u m k.succ) p.dual.q))).sub (j.comp_memLp'
        (Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) (u m) p.dual.q))))).ae_eq
    exact Eventually.of_forall fun t => congrArg (hToDual j) (map_sub j (v m t) (W m t)).symm
  have hgap' : Tendsto (fun m => eLpNorm (fun t => hToDual j (j (Z m t))) p.dual.q μ) atTop (𝓝 0) := by
    simpa only [Z, Pi.sub_apply, map_sub, stopped_uniform_grid_step, stopped_uniform_grid_affine] using hgap
  have hL₁ := tendsto_integral_norm_of_dual p j hden hcmp hZ
    (by dsimp only [B]; positivity) hZB (tendsto_integral_norm_of_eLpNorm p.dual hJZ hgap')
  have hdiff : Tendsto (fun m => eLpNorm (fun t => j (Z m t)) p.q μ) atTop (𝓝 0) :=
    Analysis.Internal.tendsto_eLpNorm_zero_of_uniform_bound p.one_lt.le
      (fun m => (j.comp_memLp' (hZ m)).integrable p.q_one_lt.le)
      (fun m => by
        filter_upwards [hvTop m, hWTop m] with t h₁ h₂
        change ‖j (v m t - W m t)‖ ≤ B + B
        rw [map_sub]
        exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)) hL₁
  have hA : Tendsto (fun m => eLpNorm (fun t => j (W (θ m) t) - j (z t)) p.q μ) atTop (𝓝 0) := by
    have hupper : Tendsto (fun m => eLpNorm (fun t => j (Z (θ m) t)) p.q μ +
        eLpNorm (fun t => j (v (θ m) t) - j (z t)) p.q μ) atTop (𝓝 0) := by
      simpa only [zero_add, Function.comp_apply] using ((hdiff.comp hθ.tendsto_atTop).add hS)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ => bot_le) ?_
    intro m
    have heq : (fun t => j (W (θ m) t) - j (z t)) =
        (fun t => -j (Z (θ m) t)) + fun t => j (v (θ m) t) - j (z t) := by
      funext t
      change j (W (θ m) t) - j (z t) = -j (v (θ m) t - W (θ m) t) + (j (v (θ m) t) - j (z t))
      rw [map_sub]
      abel
    change eLpNorm (fun t => j (W (θ m) t) - j (z t)) p.q μ ≤
      eLpNorm (fun t => j (Z (θ m) t)) p.q μ + eLpNorm (fun t => j (v (θ m) t) - j (z t)) p.q μ
    rw [heq]
    have hb := eLpNorm_add_le (μ := μ) (f := -(fun t => j (Z (θ m) t)))
      (g := fun t => j (v (θ m) t) - j (z t)) p.q_one_lt.le
    rwa [eLpNorm_neg] at hb
  let hA_mem m := j.comp_memLp' (hWL (θ m))
  let Aclass (m : ℕ) := (hA_mem m).toLp (fun t => j (W (θ m) t))
  have hAstrong : Tendsto Aclass atTop (𝓝 H) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hA_mem U hU).mpr
    apply hA.congr
    intro m
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hUeq)
  have hfinite m (v : V) (η : ℝ → ℝ) (hη : ContDiffOn ℝ 1 η (Icc a b))
      (ht : ∃ c ∈ Ioo a b, EqOn η (fun _ => 0) (Icc c b)) :
      -(∫ t : Time a b, inner ℝ (Aclass m t) (j v) * deriv η t.val ∂μ) =
        inner ℝ (j (u (θ m) 0)) (j v) * η a + ∫ t : Time a b, Dbar (θ m) t v * η t.val ∂μ := by
    have hmain := affine_euler_weak_bottom hn p hD hDb he hab (Nat.succ_pos (θ m))
      (fun k => j (u (θ m) k)) v η hη ht
    dsimp only at hmain
    rw [show (∫ t : Time a b, inner ℝ (Aclass m t) (j v) * deriv η t.val ∂μ) =
      ∫ t : Time a b, inner ℝ (j (W (θ m) t)) (j v) * deriv η t.val ∂μ from
        integral_congr_ae ((hA_mem m).coeFn_toLp.mono fun t hx => by
          change inner ℝ (Aclass m t) (j v) * deriv η t.val = _
          rw [show Aclass m t = j (W (θ m) t) from hx])]
    simp only [W, map_affineProfile]
    rw [show (∫ t : Time a b, Dbar (θ m) t v * η t.val ∂μ) = ∫ t : Time a b,
      FunctionSpaces.Internal.Evolution.affineDualDerivative hn p hD hDb he hab (Nat.succ_pos (θ m))
        (fun k => j (u (θ m) k)) t v * η t.val ∂μ from
          integral_congr_ae ((FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp_coeFn
            (hn := hn) (p := p) (ho := hD) (hb := hDb) he hab
            (Nat.succ_pos (θ m)) (fun k => j (u (θ m) k))).mono fun t hx => by
              change Dbar (θ m) t v * η t.val = _
              rw [show Dbar (θ m) t = _ from hx])]
    exact hmain
  have hb := weak_bottom_of_euler_limits j p hab Aclass H (fun m => Dbar (θ m)) d
    (fun m => j (u (θ m) 0)) w₀ (hstart.comp hθ.tendsto_atTop) hAstrong hd hfinite
  refine ⟨θ, z, d, hθ, hza, hd, hS, hzTop, fun v η hη ht => ?_⟩
  rw [show (∫ t : Time a b, inner ℝ (j (z t)) (j v) * deriv η t.val ∂μ) =
    ∫ t : Time a b, inner ℝ (H t) (j v) * deriv η t.val ∂μ from
      integral_congr_ae ((hUeq.trans hU.coeFn_toLp.symm).mono fun t hx => by
        change inner ℝ (j (z t)) (j v) * deriv η t.val = _
        rw [show j (z t) = H t from hx])]
  exact hb v η hη ht

/-- The spatial gradient of a time profile as a continuous linear map to the
joint gradient class used by the flux limit. -/
private theorem exists_joint_dirichlet_gradient {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (a b : ℝ) :
    ∃ G : Lp (DirichletSpace hn p hD hDb) p.q (timeMeasure a b) →L[ℝ]
        Lp (HilbertVec n) p.q (spaceTimeMeasure D a b),
      ∀ v, ∀ᵐ t ∂timeMeasure a b,
        (fun x => G v (x,t)) =ᵐ[spatialMeasure D] ((v t).gradientLp : Space n → HilbertVec n) := by
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  obtain ⟨e, he, _⟩ := FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
    hDb a b (E := HilbertVec n) p
  let J := DirichletSpace.gradientContinuousLinearMap (hn := hn) (p := p) (ho := hD) (hb := hDb)
  let G := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (J.compLpL p.q (timeMeasure a b))
  refine ⟨G, fun v => ?_⟩
  filter_upwards [he (G v), J.coeFn_compLpL v] with t ht htJ
  have heq : e (G v) = J.compLpL p.q (timeMeasure a b) v := e.apply_symm_apply _
  rw [heq, htJ] at ht
  exact ht.symm

/-- The Euler time-cell convention and the open real cylinder give the same
physical product integral, including for a last cell ending at the slab top. -/
private theorem integral_cylinder_eq_time_cell {n : ℕ} {D : Set (Space n)} {a b : ℝ}
    (s t : ClosedTime a b) (hst : s.val ≤ t.val) (q : Space n × ℝ → ℝ)
    (hq : Integrable q (cylinderMeasure D s.val t.val)) :
    (∫ z, q z ∂cylinderMeasure D s.val t.val) =
      ∫ τ : Time a b, (∫ x, q (x,τ.val) ∂spatialMeasure D) ∂timeSliceMeasure s t := by
  rw [FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp s t hst (fun r => ∫ x, q (x,r) ∂spatialMeasure D),
    intervalIntegral.integral_of_le hst, ← restrict_Ioo_eq_restrict_Ioc]
  exact integral_prod_symm _ hq

/-- One step of the actual flux equation, with its time-cell dual source. -/
private theorem euler_flux_cell_pairing {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (s t : ClosedTime a b) (hst : s.val < t.val)
    (Q : Space n × ℝ → HilbertVec n) (hQ : MemLp Q p.dual.q (cylinderMeasure D s.val t.val))
    (q : Time a b → DirichletDual hn p hD hDb) (hq : MemLp q p.dual.q (timeMeasure a b))
    (hval : ∀ᵐ τ ∂timeSliceMeasure s t, ∀ v : DirichletSpace hn p hD hDb,
      q τ v = ∫ x, inner ℝ (Q (x,τ.val)) (v.gradientLp x) ∂spatialMeasure D)
    (v : DirichletSpace hn p hD hDb) :
    ((t.val - s.val)⁻¹ • (∫ τ, q τ ∂timeSliceMeasure s t)) v =
      (t.val - s.val)⁻¹ * (∫ z, inner ℝ (Q z) (v.gradientLp z.1) ∂cylinderMeasure D s.val t.val) := by
  let : IsFiniteMeasure (volume.restrict (Ioo s.val t.val)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hv : MemLp (fun z : Space n × ℝ => v.gradientLp z.1) p.q
      (cylinderMeasure D s.val t.val) := (Lp.memLp v.gradientLp).comp_fst _
  have hi := integrable_dual_inner p hQ hv
  rw [smul_apply, smul_eq_mul, integral_cylinder_eq_time_cell s t hst.le _ hi]
  apply congrArg ((t.val - s.val)⁻¹ * ·)
  let L : DirichletDual hn p hD hDb →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  change L (∫ τ, q τ ∂timeSliceMeasure s t) = _
  have hiq : Integrable q (timeSliceMeasure s t) :=
    (hq.integrable p.dual.q_one_lt.le).mono_measure Measure.restrict_le_self
  rw [← L.integral_comp_comm hiq]
  exact integral_congr_ae (hval.mono fun τ hτ => hτ v)

/-- The spatially integrated equation on each literal Euler cell is equivalent
to the time-averaged equation of the affine slope. -/
private theorem stopped_euler_average_balance {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} (hab : a < b) (m : ℕ) (u : Fin (m + 2) → DirichletSpace hn p hD hDb)
    (f q : Time a b → DirichletDual hn p hD hDb) (hq : MemLp q p.dual.q (timeMeasure a b))
    (Q : (k : Fin (m + 1)) → Space n × ℝ → HilbertVec n)
    (hQ : ∀ k, MemLp (Q k) p.dual.q (cylinderMeasure D
      (uniformTime hab (Nat.succ_pos m) k.castSucc).val (uniformTime hab (Nat.succ_pos m) k.succ).val)) :
    let j := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
      (hn := hn) (p := p) (ho := hD) (hb := hDb) he
    let h := uniformStep a b (m + 1)
    let s (k : Fin (m + 1)) := uniformTime hab (Nat.succ_pos m) k.castSucc
    let t (k : Fin (m + 1)) := uniformTime hab (Nat.succ_pos m) k.succ
    (∀ k, ∀ᵐ τ ∂timeSliceMeasure (s k) (t k), ∀ v : DirichletSpace hn p hD hDb,
      q τ v = ∫ x, inner ℝ (Q k (x,τ.val)) (v.gradientLp x) ∂spatialMeasure D) →
    (∀ (k : Fin (m + 1)) (v : DirichletSpace hn p hD hDb),
      h⁻¹ * inner ℝ (j (u k.succ) - j (u k.castSucc)) (j v) +
        h⁻¹ * (∫ z, inner ℝ (Q k z) (v.gradientLp z.1) ∂cylinderMeasure D (s k).val (t k).val) =
        uniformTimeAverage hab (Nat.succ_pos m) f k v) →
    ∀ τ : Time a b, FunctionSpaces.Internal.Evolution.affineDualDerivative hn p hD hDb he hab
      (Nat.succ_pos m) (fun k => j (u k)) τ +
        FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (Nat.succ_pos m) q τ =
        FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (Nat.succ_pos m) f τ := by
  intro j h s t hval hstep τ
  let k := uniformCellIndex hab (Nat.succ_pos m) τ
  apply ContinuousLinearMap.ext
  intro v
  have hflux := euler_flux_cell_pairing hn p hD hDb (s k) (t k)
    (uniformTime_castSucc_lt_succ hab (Nat.succ_pos m) k) (Q k) (hQ k) q hq (hval k) v
  have hlen : (t k).val - (s k).val = h := uniformTime_succ_sub hab (Nat.succ_pos m) k
  rw [hlen] at hflux
  change (uniformTimeAverage hab (Nat.succ_pos m) q k) v = _ at hflux
  change FunctionSpaces.Internal.Evolution.affineDualDerivative hn p hD hDb he hab
        (Nat.succ_pos m) (fun k => j (u k)) τ v + uniformTimeAverage hab (Nat.succ_pos m) q k v =
    uniformTimeAverage hab (Nat.succ_pos m) f k v
  rw [FunctionSpaces.Internal.Evolution.affineDualDerivative_apply, uniformStepProfile_apply,
    hflux, ← inner_sub_left]
  exact hstep k v

open PParabolic.FunctionSpaces.Internal.Evolution (uniformTimeAverageProfile
  integral_eq_sum_timeSlice timeSlice)

/-- The uniform mean of a fixed profile converges strongly in its own time Lp. -/
private theorem tendsto_uniform_euler_mean {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {a b : ℝ} (hab : a < b) (p : Exponent) (g : Time a b → X)
    (hg : MemLp g p.q (timeMeasure a b)) :
    Tendsto (fun m => eLpNorm (fun t => uniformTimeAverageProfile hab (Nat.succ_pos m) g t - g t)
      p.q (timeMeasure a b)) atTop (𝓝 0) := by
  let N := fun m : ℕ => m + 1
  let c (m : ℕ) := uniformTime hab (Nat.succ_pos m)
  have hc m : StrictMono (fun k => (c m k).val) := (stoppedUniformGrid hab m).strict
  have hfirst m : (c m 0).val = a := (stoppedUniformGrid hab m).first
  have hlast m : (c m (Fin.last (N m))).val = b := (stoppedUniformGrid hab m).last
  have hm (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop,
      ∀ k : Fin (N m), (c m k.succ).val - (c m k.castSucc).val < ε := by
    filter_upwards [(Existence.Internal.Evolution.tendsto_uniformStep_succ a b).eventually
      (gt_mem_nhds hε)] with m hm k
    rw [show (c m k.succ).val - (c m k.castSucc).val = uniformStep a b (m + 1) from
      uniformTime_succ_sub hab (Nat.succ_pos m) k]
    exact hm
  have hh := (FunctionSpaces.Evolution.tendsto_interval_average_profile p.q p.q_one_lt.le p.q_lt_top.ne
    hab atTop N Nat.succ_pos c hc hfirst hlast hm g hg).2
  apply hh.congr
  intro m
  apply congrArg (fun f : Time a b → X => eLpNorm f p.q (timeMeasure a b))
  funext t
  apply congrArg (· - g t)
  classical
  let k := uniformCellIndex hab (Nat.succ_pos m) t
  have hsum : (∑ i : Fin (N m), (timeSlice (c m i.castSucc) (c m i.succ)).indicator
    (fun _ => ((c m i.succ).val - (c m i.castSucc).val)⁻¹ •
      ∫ r, g r ∂timeSliceMeasure (c m i.castSucc) (c m i.succ)) t) =
        ((c m k.succ).val - (c m k.castSucc).val)⁻¹ •
          ∫ r, g r ∂timeSliceMeasure (c m k.castSucc) (c m k.succ) := by
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _), indicator_of_mem]
    · exact uniformCellIndex_mem hab (Nat.succ_pos m) t
    · intro i _ hi
      apply indicator_of_notMem
      intro ht
      exact hi ((uniformCellIndex_eq_iff hab (Nat.succ_pos m) t i).mpr ht).symm
  change (∑ i : Fin (N m), (timeSlice (c m i.castSucc) (c m i.succ)).indicator
    (fun _ => ((c m i.succ).val - (c m i.castSucc).val)⁻¹ •
      ∫ r, g r ∂timeSliceMeasure (c m i.castSucc) (c m i.succ)) t) = _
  rw [hsum]
  change _ = (uniformStep a b (m + 1))⁻¹ •
    ∫ r, g r ∂timeSliceMeasure (c m k.castSucc) (c m k.succ)
  rw [show (c m k.succ).val - (c m k.castSucc).val = uniformStep a b (m + 1) from
    uniformTime_succ_sub hab (Nat.succ_pos m) k]

/-- On a common uniform mesh, transferring the cell mean to the other duality
factor preserves the original integral. -/
private theorem integral_uniform_mean_dual_pairing {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a b : ℝ} (hab : a < b) (p : Exponent) {N : ℕ} (hN : 0 < N)
    (w : Time a b → V) (q : Time a b → StrongDual ℝ V)
    (hw : MemLp w p.q (timeMeasure a b)) (hq : MemLp q p.dual.q (timeMeasure a b)) :
    (∫ τ, (uniformTimeAverageProfile hab hN q τ) (w τ) ∂timeMeasure a b) =
      ∫ τ, q τ (uniformTimeAverageProfile hab hN w τ) ∂timeMeasure a b := by
  let μ := timeMeasure a b
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let B := NormedSpace.inclusionInDoubleDual ℝ V
  have hl := memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 hw
    (memLp_uniformStepProfile hab hN (uniformTimeAverage hab hN q) p.dual.q))
  have hr := memLp_one_iff_integrable.mp (B.memLp_of_bilin 1
    (memLp_uniformStepProfile hab hN (uniformTimeAverage hab hN w) p.q) hq)
  rw [integral_eq_sum_timeSlice hab hN (fun τ => (uniformTimeAverageProfile hab hN q τ) (w τ)) hl,
    integral_eq_sum_timeSlice hab hN (fun τ => q τ (uniformTimeAverageProfile hab hN w τ)) hr]
  apply Finset.sum_congr rfl
  intro k _
  let s := uniformTime hab hN k.castSucc
  let t := uniformTime hab hN k.succ
  let ν := timeSliceMeasure s t
  let h := uniformStep a b N
  have hs : ∀ᵐ τ ∂ν, uniformCellIndex hab hN τ = k := by
    filter_upwards [ae_restrict_mem (FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)] with τ hτ
    exact (uniformCellIndex_eq_iff hab hN τ k).mpr hτ
  have hw' : Integrable w ν := (hw.integrable p.q_one_lt.le).mono_measure Measure.restrict_le_self
  have hq' : Integrable q ν := (hq.integrable p.dual.q_one_lt.le).mono_measure Measure.restrict_le_self
  let Q := ∫ τ, q τ ∂ν
  let W := ∫ τ, w τ ∂ν
  calc
    _ = ∫ τ, (h⁻¹ • Q) (w τ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hs] with τ hτ
      rw [uniformTimeAverageProfile, uniformStepProfile_apply, hτ]
      rfl
    _ = (h⁻¹ • Q) W := ContinuousLinearMap.integral_comp_comm (h⁻¹ • Q) hw'
    _ = Q (h⁻¹ • W) := by rw [smul_apply, map_smul]
    _ = ∫ τ, q τ (h⁻¹ • W) ∂ν :=
      ((ContinuousLinearMap.apply ℝ ℝ (h⁻¹ • W)).integral_comp_comm hq').symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hs] with τ hτ
      rw [uniformTimeAverageProfile, uniformStepProfile_apply, hτ]
      rfl

/-- Averaging on the moving grids preserves the weak limit of the dual Bochner
profiles. The adjoint action averages a fixed primal test strongly. -/
private theorem weak_uniform_euler_mean {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a b : ℝ} (hab : a < b) (p : Exponent)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
    (q : ℕ → Lp (StrongDual ℝ V) p.dual.q (timeMeasure a b))
    (q₀ : Lp (StrongDual ℝ V) p.dual.q (timeMeasure a b))
    (hq : ∀ R : StrongDual ℝ (Lp (StrongDual ℝ V) p.dual.q (timeMeasure a b)),
      Tendsto (fun m => R (q m)) atTop (𝓝 (R q₀))) :
    let μ := timeMeasure a b
    let means (m : ℕ) := uniformTimeAverageProfile hab (Nat.succ_pos (σ m)) (q m)
    let hlp (m : ℕ) : MemLp (means m) p.dual.q μ := memLp_uniformStepProfile hab
      (Nat.succ_pos (σ m)) (uniformTimeAverage hab (Nat.succ_pos (σ m)) (q m)) p.dual.q
    ∀ R : StrongDual ℝ (Lp (StrongDual ℝ V) p.dual.q μ),
      Tendsto (fun m => R ((hlp m).toLp (means m))) atTop (𝓝 (R q₀)) := by
  intro μ means hlp R
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have href' := Analysis.Internal.inclusionInDoubleDual_surjective_strongDual href
  obtain ⟨w', hw', _⟩ := FunctionSpaces.Internal.BochnerFoundations.exists_time_dual_density_norm_le
    p.dual href' R
  let e := LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := V)) href
  have hwmem : MemLp (fun t => e.symm (w' t)) p.q μ := by
    have hm := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' (Lp.memLp w')
    exact (congrArg (fun r => MemLp (fun t => e.symm (w' t)) r μ)
      (congrArg Exponent.q p.dual_dual)).mp hm
  let w := hwmem.toLp (fun t => e.symm (w' t))
  let wm (m : ℕ) := uniformTimeAverageProfile hab (Nat.succ_pos (σ m)) w
  have hwm (m : ℕ) : MemLp (wm m) p.q μ := memLp_uniformStepProfile hab (Nat.succ_pos (σ m)) _ _
  have hwm_lim : Tendsto (fun m => (hwm m).toLp (wm m)) atTop (𝓝 w) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ w).mpr
    apply ((tendsto_uniform_euler_mean hab p w (Lp.memLp w)).comp hσ).congr
    intro m
    exact eLpNorm_congr_ae ((hwm m).coeFn_toLp.symm.sub EventuallyEq.rfl)
  have hlim := FunctionSpaces.Internal.BochnerFoundations.tendsto_dual_pairings μ p.q p.dual.q
    (fun m => (hwm m).toLp (wm m)) w q q₀ (Or.inl ⟨hwm_lim, hq⟩)
  have hR (l : Lp (StrongDual ℝ V) p.dual.q μ) : R l = ∫ t, l t (w t) ∂μ := by
    rw [← hw', ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hwmem.coeFn_toLp] with t ht
    change w' t (l t) = l t (w t)
    rw [show w t = e.symm (w' t) from ht]
    exact congrArg (fun F : StrongDual ℝ (StrongDual ℝ V) => F (l t)) (e.apply_symm_apply (w' t)).symm
  rw [hR]
  refine hlim.congr fun m => ?_
  rw [hR]
  calc
    _ = ∫ t, q m t (wm m t) ∂μ := by
      apply integral_congr_ae
      filter_upwards [(hwm m).coeFn_toLp] with t ht
      change q m t ((hwm m).toLp (wm m) t) = _
      rw [ht]
    _ = ∫ t, means m t (w t) ∂μ :=
      (integral_uniform_mean_dual_pairing hab p (Nat.succ_pos (σ m)) w (q m) (Lp.memLp w) (Lp.memLp (q m))).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(hlp m).coeFn_toLp] with t ht
      rw [← ht]

/-- Weak limits of the affine slopes and the unaveraged flux duals retain
the preliminary balance with the actual forcing. -/
private theorem balance_of_weak_uniform_euler_means {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a b : ℝ} (hab : a < b) (p : Exponent)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
    (d q : ℕ → Lp (StrongDual ℝ V) p.dual.q (timeMeasure a b))
    (d₀ q₀ f : Lp (StrongDual ℝ V) p.dual.q (timeMeasure a b))
    (hd : ∀ R : StrongDual ℝ (Lp (StrongDual ℝ V) p.dual.q (timeMeasure a b)),
      Tendsto (fun m => R (d m)) atTop (𝓝 (R d₀)))
    (hq : ∀ R : StrongDual ℝ (Lp (StrongDual ℝ V) p.dual.q (timeMeasure a b)),
      Tendsto (fun m => R (q m)) atTop (𝓝 (R q₀)))
    (hbalance : ∀ m, ∀ᵐ t ∂timeMeasure a b,
      d m t + uniformTimeAverageProfile hab (Nat.succ_pos (σ m)) (q m) t =
        uniformTimeAverageProfile hab (Nat.succ_pos (σ m)) f t) : d₀ + q₀ = f := by
  let μ := timeMeasure a b
  let : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  let mean (g : ℕ → Lp (StrongDual ℝ V) p.dual.q μ) (m : ℕ) :=
    (memLp_uniformStepProfile hab (Nat.succ_pos (σ m))
      (uniformTimeAverage hab (Nat.succ_pos (σ m)) (g m)) p.dual.q).toLp
        (uniformTimeAverageProfile hab (Nat.succ_pos (σ m)) (g m))
  have heq m : d m + mean q m = mean (fun _ => f) m := by
    apply Lp.ext
    filter_upwards [hbalance m, Lp.coeFn_add (d m) (mean q m),
      (memLp_uniformStepProfile hab (Nat.succ_pos (σ m))
        (uniformTimeAverage hab (Nat.succ_pos (σ m)) (q m)) p.dual.q).coeFn_toLp,
      (memLp_uniformStepProfile hab (Nat.succ_pos (σ m))
        (uniformTimeAverage hab (Nat.succ_pos (σ m)) f) p.dual.q).coeFn_toLp]
      with t ht hs hqt hft
    change (d m + mean q m) t = mean (fun _ => f) m t
    rw [hs, Pi.add_apply, show mean q m t = _ from hqt]
    exact ht.trans hft.symm
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro R
  have hl := (hd R).add (weak_uniform_euler_mean hab p href σ hσ q q₀ hq R)
  have hr := weak_uniform_euler_mean hab p href σ hσ (fun _ => f) f
    (fun L => tendsto_const_nhds) R
  rw [map_add]
  apply tendsto_nhds_unique hl (hr.congr fun m => ?_)
  change R (mean (fun _ => f) m) = R (d m) + R (mean q m)
  rw [← heq, map_add]

/-- The measured-time product version of the physical Nemytskii map takes
actual Lp classes to conjugate classes with an exact representative and bound. -/
private theorem exists_coefficient_flux_time {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} {a b : ℝ} (g : Lp (HilbertVec n) p.q (spaceTimeMeasure D a b)) :
    ∃ Q : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D a b),
      (Q : Space n × Time a b → HilbertVec n) =ᵐ[spaceTimeMeasure D a b]
        (fun z => A (z.1,z.2.val) (g z)) ∧ ‖Q‖ ≤ Λ * ‖g‖ ^ (p.val - 1) := by
  let μ := spaceTimeMeasure D a b
  let μr := cylinderMeasure D a b
  let G (z : Space n × ℝ) := if ht : z.2 ∈ Ioo a b then g (z.1, ⟨z.2, ht⟩) else 0
  have hGval (z : Space n × Time a b) : G (z.1,z.2.val) = g z := dif_pos z.2.property
  have hG : MemLp G p.q μr := Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp
    (by simpa only [hGval] using Lp.memLp g)
  have hμ : μr ≤ volume := by
    rw [show μr = cylinderMeasure D a b from rfl, cylinder_measure_eq_restrict]
    exact Measure.restrict_le_self
  have hR := PParabolic.Coefficient.memLp_flux p (ν := ν) (Λ := Λ) A hμ hG
  have hQ : MemLp (fun z : Space n × Time a b => A (z.1,z.2.val) (g z)) p.dual.q μ := by
    simpa only [hGval] using Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hR
  refine ⟨hQ.toLp _, hQ.coeFn_toLp, ?_⟩
  let Gr := hG.toLp G
  let Qr := hR.toLp (fun z => A z (G z))
  have hQr : (Qr : Space n × ℝ → HilbertVec n) =ᵐ[μr] fun z => A z (Gr z) := by
    filter_upwards [hR.coeFn_toLp, hG.coeFn_toLp] with z hq hg
    exact hq.trans (congrArg (A z) hg.symm)
  have heLp {r : ℝ≥0∞} (f : Space n × ℝ → HilbertVec n) :
      eLpNorm (fun z : Space n × Time a b => f (z.1,z.2.val)) r μ = eLpNorm f r μr := by
    change eLpNorm (fun z : Space n × Time a b => f (z.1,z.2.val)) r (spaceTimeMeasure D a b) =
      eLpNorm f r (cylinderMeasure D a b)
    rw [← Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D a b]
    exact (Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) a b).eLpNorm_map_measure.symm
  have hg : ‖g‖ = ‖Gr‖ := by
    rw [Lp.norm_def, Lp.norm_toLp, ← heLp G]
    simp only [hGval, μ]
  have hq : ‖hQ.toLp (fun z => A (z.1,z.2.val) (g z))‖ = ‖Qr‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, ← heLp (fun z => A z (G z))]
    simp only [hGval]
  rw [hg, hq]
  exact norm_coefficient_flux_lp_le p (ν := ν) (Λ := Λ) A hμ Gr Qr hQr

/-- Weak gradient convergence on the joint product follows by applying its
continuous linear gradient map. The actual fluxes have a common weakly
convergent subsequence for those same shifted gradients. -/
private theorem exists_shifted_flux_weak_subsequence {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (Z : ℕ → Lp (DirichletSpace hn p hD hDb) p.q (timeMeasure a b))
    (z : Lp (DirichletSpace hn p hD hDb) p.q (timeMeasure a b))
    (hZ : ∀ R : StrongDual ℝ (Lp (DirichletSpace hn p hD hDb) p.q (timeMeasure a b)),
      Tendsto (fun m => R (Z m)) atTop (𝓝 (R z)))
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖Z m‖ ≤ C)
    (L : Lp (HilbertVec n) p.q (spaceTimeMeasure D a b)) :
    let μ := spaceTimeMeasure D a b
    ∃ (G : Lp (DirichletSpace hn p hD hDb) p.q (timeMeasure a b) →L[ℝ] Lp (HilbertVec n) p.q μ)
      (Q : ℕ → Lp (HilbertVec n) p.dual.q μ) (q : Lp (HilbertVec n) p.dual.q μ)
      (σ : ℕ → ℕ),
      StrictMono σ ∧
      (∀ w, ∀ᵐ t ∂timeMeasure a b,
        (fun x => G w (x,t)) =ᵐ[spatialMeasure D] ((w t).gradientLp : Space n → HilbertVec n)) ∧
      (∀ m, (Q m : Space n × Time a b → HilbertVec n) =ᵐ[μ]
        fun z => A (z.1,z.2.val) ((L + G (Z m)) z)) ∧
      (∀ R : StrongDual ℝ (Lp (HilbertVec n) p.q μ),
        Tendsto (fun m => R (L + G (Z (σ m)))) atTop (𝓝 (R (L + G z)))) ∧
      (∀ R : StrongDual ℝ (Lp (HilbertVec n) p.dual.q μ),
        Tendsto (fun m => R (Q (σ m))) atTop (𝓝 (R q))) := by
  intro μ
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  obtain ⟨G, hG⟩ := exists_joint_dirichlet_gradient hn p hD hDb a b
  have hQ (m : ℕ) := exists_coefficient_flux_time p (ν := ν) (Λ := Λ) A (L + G (Z m))
  choose Q hQval hQnorm using hQ
  obtain ⟨C, hC, hC'⟩ := hbound
  have hΛ := IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hbound' : ∃ B : ℝ, ∀ m, ‖Q m‖ ≤ B := by
    refine ⟨Λ * (‖L‖ + ‖G‖ * C) ^ (p.val - 1), fun m => (hQnorm m).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      ((norm_add_le _ _).trans (add_le_add le_rfl ((G.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hC' m) (norm_nonneg _))))) (sub_nonneg.mpr p.one_lt.le)) hΛ.le
  obtain ⟨q, σ, hσ, hq⟩ := FunctionSpaces.Internal.Evolution.exists_spaceTime_weak_subsequence
    hDb a b p.dual Q hbound'
  refine ⟨G, Q, q, σ, hσ, hG, hQval, ?_, hq⟩
  intro R
  simpa only [map_add, ContinuousLinearMap.comp_apply, Function.comp_apply] using
    (tendsto_const_nhds.add ((hZ (R.comp G)).comp hσ.tendsto_atTop) :
      Tendsto (fun m => R L + R (G (Z (σ m)))) atTop (𝓝 (R L + R (G z))))

/-- The averaged equations from the original cells identify the preliminary
balance before the physical flux is identified. -/
private theorem stopped_pre_minty_balance {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} (hab : a < b) (F : Space n × ℝ → ℝ)
    (u : ∀ m : ℕ, Fin (m + 2) → DirichletSpace hn p hD hDb)
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
    (f d : Lp (DirichletDual hn p hD hDb) p.dual.q (timeMeasure a b))
    (Q : ℕ → Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D a b))
    (q : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D a b))
    (hQ : ∀ m, ∀ᵐ τ ∂timeMeasure a b, ∀ᵐ x ∂spatialMeasure D,
      Q m (x,τ) = A (x,τ.val) (testSpatialGradient F (x,τ.val) +
        (u (σ m) (uniformCellIndex hab (Nat.succ_pos (σ m)) τ).succ).gradientLp x))
    (hQlim : ∀ R : StrongDual ℝ (Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D a b)),
      Tendsto (fun m => R (Q m)) atTop (𝓝 (R q)))
    (hFgrad : ∀ s t, a ≤ s → t ≤ b →
      MemLp (testSpatialGradient F) p.q (cylinderMeasure D s t)) :
    let j := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
      (hn := hn) (p := p) (ho := hD) (hb := hDb) he
    let h (m : ℕ) := uniformStep a b (m + 1)
    let U (m : ℕ) := fun k => j (u m k)
    let dLp (m : ℕ) := FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp
      (hn := hn) (p := p) (ho := hD) (hb := hDb) he hab (Nat.succ_pos m) (U m)
    (∀ R : StrongDual ℝ (Lp (DirichletDual hn p hD hDb) p.dual.q (timeMeasure a b)),
      Tendsto (fun m => R (dLp (σ m))) atTop (𝓝 (R d))) →
    (∀ (m : ℕ) (k : Fin (m + 1)) (v : DirichletSpace hn p hD hDb),
      (h m)⁻¹ * inner ℝ (U m k.succ - U m k.castSucc) (j v) +
        (h m)⁻¹ * (∫ z, inner ℝ
          (A z (testSpatialGradient F z + (u m k.succ).gradientLp z.1)) (v.gradientLp z.1)
            ∂cylinderMeasure D (uniformTime hab (Nat.succ_pos m) k.castSucc).val
              (uniformTime hab (Nat.succ_pos m) k.succ).val) =
        uniformTimeAverage hab (Nat.succ_pos m) f k v) →
    ∃ B : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D a b) →L[ℝ]
        Lp (DirichletDual hn p hD hDb) p.dual.q (timeMeasure a b),
      (∀ Q', ∀ᵐ t ∂timeMeasure a b, ∀ v : DirichletSpace hn p hD hDb,
        B Q' t v = ∫ x, inner ℝ (Q' (x,t)) (v.gradientLp x) ∂spatialMeasure D) ∧
      (∀ (m : ℕ) (k : Fin (σ m + 1)) (v : DirichletSpace hn p hD hDb),
        (h (σ m))⁻¹ * inner ℝ (U (σ m) k.succ - U (σ m) k.castSucc) (j v) +
          uniformTimeAverage hab (Nat.succ_pos (σ m)) (B (Q m)) k v =
          uniformTimeAverage hab (Nat.succ_pos (σ m)) f k v) ∧
      d + B q = f := by
  intro j h U dLp hd hstep
  obtain ⟨B, hB⟩ := exists_joint_flux_to_dirichlet_dual hn p hD hDb a b
  have hBQlim (R : StrongDual ℝ (Lp (DirichletDual hn p hD hDb) p.dual.q (timeMeasure a b))) :
      Tendsto (fun m => R (B (Q m))) atTop (𝓝 (R (B q))) := hQlim (R.comp B)
  have heq (m : ℕ) : ∀ᵐ t ∂timeMeasure a b,
      dLp (σ m) t + uniformTimeAverageProfile hab (Nat.succ_pos (σ m)) (B (Q m)) t =
        uniformTimeAverageProfile hab (Nat.succ_pos (σ m)) f t := by
    let N := σ m
    let s (k : Fin (N + 1)) := uniformTime hab (Nat.succ_pos N) k.castSucc
    let t (k : Fin (N + 1)) := uniformTime hab (Nat.succ_pos N) k.succ
    let C (k : Fin (N + 1)) (y : Space n × ℝ) :=
      A y (testSpatialGradient F y + (u N k.succ).gradientLp y.1)
    have hC (k : Fin (N + 1)) : MemLp (C k) p.dual.q (cylinderMeasure D (s k).val (t k).val) := by
      let : IsFiniteMeasure (volume.restrict (Ioo (s k).val (t k).val)) :=
        isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
      have hm : cylinderMeasure D (s k).val (t k).val ≤ volume := by
        rw [cylinder_measure_eq_restrict]
        exact Measure.restrict_le_self
      exact PParabolic.Coefficient.memLp_flux p (ν := ν) (Λ := Λ) A hm
        ((hFgrad _ _ (s k).property.1 (t k).property.2).add ((Lp.memLp (u N k.succ).gradientLp).comp_fst _))
    have hCval (k : Fin (N + 1)) : ∀ᵐ τ ∂timeSliceMeasure (s k) (t k),
        ∀ v : DirichletSpace hn p hD hDb, B (Q m) τ v =
          ∫ x, inner ℝ (C k (x,τ.val)) (v.gradientLp x) ∂spatialMeasure D := by
      filter_upwards [ae_restrict_of_ae (hQ m), ae_restrict_of_ae (hB (Q m)),
        ae_restrict_mem (FunctionSpaces.Internal.Evolution.measurableSet_timeSlice (s k) (t k))]
        with τ hτ hBt hcell v
      have hk := (uniformCellIndex_eq_iff hab (Nat.succ_pos N) τ k).mpr hcell
      rw [hBt v]
      apply integral_congr_ae
      filter_upwards [hτ] with x hx
      exact congrArg (fun z => inner ℝ z (v.gradientLp x)) (by simpa only [C, hk] using hx)
    have heuler := stopped_euler_average_balance hn p hD hDb he hab N (u N)
      f (B (Q m)) (Lp.memLp _) C hC hCval (hstep N)
    filter_upwards [FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp_coeFn
      (hn := hn) (p := p) (ho := hD) (hb := hDb) he hab (Nat.succ_pos N) (U N)] with τ hτ
    change dLp N τ + _ = _
    rw [show dLp N τ = _ from hτ]
    exact heuler τ
  have heq' := balance_of_weak_uniform_euler_means hab p DirichletSpace.surjective_inclusionInDoubleDual
    σ hσ (fun m => dLp (σ m)) (fun m => B (Q m)) d (B q) f hd hBQlim heq
  refine ⟨B, hB, ?_, heq'⟩
  intro m k v
  have hcell := FunctionSpaces.Internal.Evolution.measurableSet_timeSlice
    (uniformTime hab (Nat.succ_pos (σ m)) k.castSucc) (uniformTime hab (Nat.succ_pos (σ m)) k.succ)
  let C := timeSlice (uniformTime hab (Nat.succ_pos (σ m)) k.castSucc)
    (uniformTime hab (Nat.succ_pos (σ m)) k.succ)
  let : NeZero ((timeMeasure a b).restrict C) := ⟨by
    intro hzero
    have hm := FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ
      (uniformTime hab (Nat.succ_pos (σ m)) k.castSucc) (uniformTime hab (Nat.succ_pos (σ m)) k.succ)
      (uniformTime_castSucc_lt_succ hab (Nat.succ_pos (σ m)) k).le
    rw [show timeSliceMeasure _ _ = (timeMeasure a b).restrict C from rfl, hzero] at hm
    simp only [measureReal_def] at hm
    rw [uniformTime_succ_sub] at hm
    exact (uniformStep_pos hab (Nat.succ_pos (σ m))).ne' hm.symm⟩
  have hlocal : ∀ᵐ τ ∂(timeMeasure a b).restrict C,
      dLp (σ m) τ + uniformTimeAverageProfile hab (Nat.succ_pos (σ m)) (B (Q m)) τ =
        uniformTimeAverageProfile hab (Nat.succ_pos (σ m)) f τ ∧ τ ∈ C ∧
      dLp (σ m) τ = FunctionSpaces.Internal.Evolution.affineDualDerivative hn p hD hDb he hab
        (Nat.succ_pos (σ m)) (U (σ m)) τ := by
    exact (ae_restrict_of_ae (heq m)).and ((ae_restrict_mem hcell).and
      (ae_restrict_of_ae (FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp_coeFn
        (hn := hn) (p := p) (ho := hD) (hb := hDb) he hab (Nat.succ_pos (σ m)) (U (σ m)))))
  obtain ⟨τ, hτ, hτC, hτd⟩ := hlocal.exists
  have hk := (uniformCellIndex_eq_iff hab (Nat.succ_pos (σ m)) τ k).mpr hτC
  have hv := congrArg (fun L : DirichletDual hn p hD hDb => L v) hτ
  simp only [add_apply, hτd, FunctionSpaces.Internal.Evolution.affineDualDerivative_apply,
    uniformTimeAverageProfile, uniformStepProfile_apply, hk, ← inner_sub_left] at hv
  exact hv

/-- After flux identification, the time-Bochner balance gives precisely the
literal spatial equation on one full time-measure set for all Dirichlet tests. -/
private theorem stopped_literal_balance_of_identified_flux {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (A : StructureOperator n) {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {a b : ℝ} (F : Space n × ℝ → ℝ)
    (z : Lp (DirichletSpace hn p hD hDb) p.q (timeMeasure a b))
    (d f : Lp (DirichletDual hn p hD hDb) p.dual.q (timeMeasure a b))
    (Q : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D a b))
    (G : Lp (HilbertVec n) p.q (spaceTimeMeasure D a b))
    (B : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D a b) →L[ℝ]
        Lp (DirichletDual hn p hD hDb) p.dual.q (timeMeasure a b))
    (hB : ∀ᵐ t ∂timeMeasure a b, ∀ v : DirichletSpace hn p hD hDb,
      B Q t v = ∫ x, inner ℝ (Q (x,t)) (v.gradientLp x) ∂spatialMeasure D)
    (hG : ∀ᵐ t ∂timeMeasure a b,
      (fun x => G (x,t)) =ᵐ[spatialMeasure D] fun x =>
        (z t).gradientLp x + testSpatialGradient F (x,t.val))
    (hQ : (Q : Space n × Time a b → HilbertVec n) =ᵐ[spaceTimeMeasure D a b]
      fun y => A (y.1,y.2.val) (G y))
    (hsource : ∀ᵐ t ∂timeMeasure a b, ∀ v : DirichletSpace hn p hD hDb,
      f t v = -(∫ x, testTimeDerivative F (x,t.val) *
        ((FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) : Space n → ℝ) x ∂spatialMeasure D))
    (hbalance : d + B Q = f) :
    ∀ᵐ t ∂timeMeasure a b, ∀ v : DirichletSpace hn p hD hDb,
      d t v + (∫ x in D, inner ℝ (A (x,t.val)
        ((z t).gradientLp x + testSpatialGradient F (x,t.val))) (v.gradientLp x)) =
        -(∫ x in D, testTimeDerivative F (x,t.val) *
          ((FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) : Space n → ℝ) x) := by
  filter_upwards [hB, hG, FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hQ,
    hsource, Lp.coeFn_add d (B Q)] with t hBt hGt hQt ht hadd v
  have heq : d t v + B Q t v = f t v := by
    change ((d t) + (B Q t)) v = f t v
    rw [← show (d + B Q) t = d t + B Q t from hadd, hbalance]
  rw [hBt v, ht v] at heq
  convert heq using 2
  apply integral_congr_ae
  filter_upwards [hGt, hQt] with x hg hq
  rw [hq, hg]

/-- A time slice ending at a mesh node is the disjoint union of its prefix cells. -/
private theorem integral_time_slice_prefix {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin (N + 1)) (g : Time a b → ℝ) (hg : Integrable g (timeMeasure a b)) :
    (∫ τ, g τ ∂timeSliceMeasure (initialTime hab) (uniformTime hab hN j)) =
      ∑ i ∈ PParabolic.Existence.Internal.Replacement.precedingCells j,
        ∫ τ, g τ ∂timeSliceMeasure (uniformTime hab hN i.castSucc) (uniformTime hab hN i.succ) := by
  classical
  let S := timeSlice (initialTime hab) (uniformTime hab hN j)
  let C (i : Fin N) := timeSlice (uniformTime hab hN i.castSucc) (uniformTime hab hN i.succ)
  let I := PParabolic.Existence.Internal.Replacement.precedingCells j
  have hS : MeasurableSet S := FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _
  have hmono : Monotone (fun k : Fin (N + 1) => (uniformTime hab hN k).val) := by
    intro i k hik
    simp only [uniformTime_val]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hik)
      (uniformStep_pos hab hN).le)
  have heq : ⋃ i ∈ I, C i = S := by
    ext τ
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨i, hi, hτ⟩
      have hie : i.val < j.val := (Finset.mem_filter.mp hi).2
      have htj : (uniformTime hab hN i.succ).val ≤ (uniformTime hab hN j).val := hmono (Fin.le_iff_val_le_val.mpr hie)
      exact ⟨τ.property.1, hτ.2.trans htj⟩
    · intro hτ
      let i := uniformCellIndex hab hN τ
      have hCτ : τ ∈ C i := uniformCellIndex_mem hab hN τ
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hCτ⟩
      by_contra! hji
      have hji' := hmono (show j ≤ i.castSucc from Fin.le_iff_val_le_val.mpr hji)
      exact (not_lt_of_ge (hτ.2.trans hji')) hCτ.1
  have hi := integral_biUnion_finset (μ := timeMeasure a b) I (s := C) (f := g)
    (fun i _ => FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)
    (fun i _ k _ hik => (FunctionSpaces.Internal.Evolution.pairwiseDisjoint_uniformTime_cell hab hN) hik)
    (fun _ _ => hg.integrableOn)
  rw [heq] at hi
  exact hi

/-- The diagonal of the finite balance retains the endpoint energy and
uses only the actual force and flux work through that same node. -/
private theorem stopped_prefix_flux_energy {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : V →L[ℝ] H) (p : Exponent) {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (u : Fin (N + 1) → V) (q f : Time a b → StrongDual ℝ V)
    (hq : MemLp q p.dual.q (timeMeasure a b)) (hf : MemLp f p.dual.q (timeMeasure a b))
    (he : ∀ (k : Fin N) (v : V),
      (uniformStep a b N)⁻¹ * inner ℝ (j (u k.succ) - j (u k.castSucc)) (j v) +
        uniformTimeAverage hab hN q k v = uniformTimeAverage hab hN f k v) :
    let v := uniformStepProfile hab hN (fun k => u k.succ)
    ∀ k : Fin N, ‖j (u k.succ)‖ ^ 2 / 2 +
      (∫ t, q t (v t) ∂timeSliceMeasure (initialTime hab) (uniformTime hab hN k.succ)) ≤
      ‖j (u 0)‖ ^ 2 / 2 +
        ∫ t, f t (v t) ∂timeSliceMeasure (initialTime hab) (uniformTime hab hN k.succ) := by
  intro v k
  let s (i : Fin N) := uniformTime hab hN i.castSucc
  let t (i : Fin N) := uniformTime hab hN i.succ
  let h := uniformStep a b N
  have hh : 0 < h := uniformStep_pos hab hN
  let S (i : Fin N) := timeSliceMeasure (s i) (t i)
  have hInt (g : Time a b → StrongDual ℝ V) (hg : MemLp g p.dual.q (timeMeasure a b)) (i : Fin N) :
      uniformTimeAverage hab hN g i (u i.succ) = h⁻¹ * ∫ τ, g τ (v τ) ∂S i := by
    have hi : Integrable g (S i) := (hg.integrable p.dual.q_one_lt.le).mono_measure Measure.restrict_le_self
    have he := (ContinuousLinearMap.apply ℝ ℝ (u i.succ)).integral_comp_comm hi
    change h⁻¹ * (∫ τ, g τ ∂S i) (u i.succ) = _
    apply congrArg (h⁻¹ * ·)
    refine he.symm.trans ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (FunctionSpaces.Internal.Evolution.measurableSet_timeSlice (s i) (t i))]
      with τ hτ
    have hj := (uniformCellIndex_eq_iff hab hN τ i).mpr hτ
    change g τ (u i.succ) = g τ (u (uniformCellIndex hab hN τ).succ)
    rw [hj]
  have hstep (i : Fin N) : ‖j (u i.succ)‖ ^ 2 / 2 +
      ‖j (u i.succ) - j (u i.castSucc)‖ ^ 2 / 2 + (∫ τ, q τ (v τ) ∂S i) ≤
        ‖j (u i.castSucc)‖ ^ 2 / 2 + ∫ τ, f τ (v τ) ∂S i := by
    have e := he i (u i.succ)
    rw [hInt q hq, hInt f hf] at e
    change h⁻¹ * _ + _ = _ at e
    have e' := congrArg (h * ·) e
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul,
      ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at e'
    have hid : 2 * inner ℝ (j (u i.succ) - j (u i.castSucc)) (j (u i.succ)) =
        ‖j (u i.succ)‖ ^ 2 - ‖j (u i.castSucc)‖ ^ 2 + ‖j (u i.succ) - j (u i.castSucc)‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
      linarith only [norm_sub_sq_real (j (u i.succ)) (j (u i.castSucc)),
        real_inner_comm (j (u i.castSucc)) (j (u i.succ))]
    linarith only [e', hid]
  have hpre := PParabolic.Existence.Internal.Replacement.finite_energy_prefix
    (fun i => ‖j (u i)‖ ^ 2 / 2)
    (fun i => ‖j (u i.succ) - j (u i.castSucc)‖ ^ 2 / 2)
    (fun i => ∫ τ, q τ (v τ) ∂S i) (fun i => ∫ τ, f τ (v τ) ∂S i) hstep k.succ
  have hv : MemLp v p.q (timeMeasure a b) := memLp_uniformStepProfile hab hN _ _
  rw [integral_time_slice_prefix hab hN _ _
      (FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hq hv),
    integral_time_slice_prefix hab hN _ _
      (FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hf hv)]
  have hJ : 0 ≤ ∑ i ∈ PParabolic.Existence.Internal.Replacement.precedingCells k.succ,
      ‖j (u i.succ) - j (u i.castSucc)‖ ^ 2 / 2 := Finset.sum_nonneg fun _ _ => by positivity
  linarith only [hpre, hJ]

/-- At a good time, weak--strong pairings remove the moving time-cell collar
in the physical flux limsup, using the energy of the preliminary balance. -/
private theorem stopped_good_time_limsup {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} {D : Set (Space n)} {a b : ℝ} (hab : a < b) (p : Exponent)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (t : Time a b)
    (u₀ uₜ : ℕ → H) (w₀ wₜ : H)
    (hi : Tendsto u₀ atTop (𝓝 w₀)) (ht : Tendsto uₜ atTop (𝓝 wₜ)) :
    let μ := timeMeasure a b
    let μQ := spaceTimeMeasure D a b
    let P := {r : Time a b | r.val < t.val}
    let T (m : ℕ) := {r : Time a b | t.val < r.val ∧ r.val ≤
      (uniformTime hab (Nat.succ_pos (σ m)) (uniformCellIndex hab (Nat.succ_pos (σ m)) t).succ).val}
    let PQ := Prod.snd ⁻¹' P
    let TQ := fun m => Prod.snd ⁻¹' T m
    ∀ (v : ℕ → Lp V p.q μ) (z : Lp V p.q μ) (f : Lp (StrongDual ℝ V) p.dual.q μ)
      (G : ℕ → Lp (HilbertVec n) p.q μQ) (g L : Lp (HilbertVec n) p.q μQ)
      (Q : ℕ → Lp (HilbertVec n) p.dual.q μQ) (q : Lp (HilbertVec n) p.dual.q μQ),
    (∀ R : StrongDual ℝ (Lp V p.q μ), Tendsto (fun m => R (v m)) atTop (𝓝 (R z))) →
    (∀ R : StrongDual ℝ (Lp (HilbertVec n) p.dual.q μQ),
      Tendsto (fun m => R (Q m)) atTop (𝓝 (R q))) →
    (∀ m, ‖uₜ m‖ ^ 2 / 2 + (∫ y in PQ, inner ℝ (Q m y) (G m y) ∂μQ) ≤
      ‖u₀ m‖ ^ 2 / 2 + ((∫ r in P, f r (v m r) ∂μ) + ∫ r in T m, f r (v m r) ∂μ) +
        ((∫ y in PQ, inner ℝ (Q m y) (L y) ∂μQ) + ∫ y in TQ m, inner ℝ (Q m y) (L y) ∂μQ)) →
    (‖wₜ‖ ^ 2 / 2 + (∫ y in PQ, inner ℝ (q y) (g y) ∂μQ) =
      ‖w₀‖ ^ 2 / 2 + (∫ r in P, f r (z r) ∂μ) + (∫ y in PQ, inner ℝ (q y) (L y) ∂μQ)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      (∫ y in PQ, inner ℝ (Q m y) (G m y) ∂μQ) ≤ (∫ y in PQ, inner ℝ (q y) (g y) ∂μQ) + ε := by
  intro μ μQ P T PQ TQ v z f G g L Q q hv hQ hprefix henergy
  have hT (m : ℕ) : MeasurableSet (T m) := (measurableSet_lt measurable_const measurable_subtype_coe).inter
    (measurableSet_le measurable_subtype_coe measurable_const)
  have hTQ (m : ℕ) : MeasurableSet (TQ m) := (hT m).preimage measurable_snd
  have hvan : ∀ᵐ r ∂μ, ∀ᶠ m in atTop, r ∉ T m := Eventually.of_forall fun r =>
    Wiener.Replacement.uniformCell_tail_eventually_empty hab σ hσ t r
  have hvanQ : ∀ᵐ y ∂μQ, ∀ᶠ m in atTop, y ∉ TQ m := Eventually.of_forall fun y =>
    Wiener.Replacement.uniformCell_tail_eventually_empty hab σ hσ t y.2
  have hF := Wiener.Replacement.tendsto_setIntegral_dual_pairings μ p P v z (fun _ => f) f
    (Or.inr ⟨hv, tendsto_const_nhds⟩)
  have hFc := Wiener.Replacement.tendsto_tail_dual_pairings μ p v z (fun _ => f) f hv
    tendsto_const_nhds T hT hvan
  have hL := Wiener.Replacement.tendsto_setIntegral_inner_weak_strong μQ p PQ Q q (fun _ => L) L hQ
    tendsto_const_nhds
  have hLc := Wiener.Replacement.tendsto_tail_inner_pairings μQ p Q q (fun _ => L) L hQ
    tendsto_const_nhds TQ hTQ hvanQ
  have hs : Tendsto (fun m => ((∫ r in P, f r (v m r) ∂μ) + ∫ r in T m, f r (v m r) ∂μ) +
        ((∫ y in PQ, inner ℝ (Q m y) (L y) ∂μQ) + ∫ y in TQ m, inner ℝ (Q m y) (L y) ∂μQ)) atTop
      (𝓝 ((∫ r in P, f r (z r) ∂μ) + ∫ y in PQ, inner ℝ (q y) (L y) ∂μQ)) := by
    simpa only [add_zero] using ((hF.add hFc).add (hL.add hLc))
  exact Analysis.Internal.EnergyDiagonal.eventually_energy_le_of_limit_identity
    (fun m => (hprefix m).trans_eq (add_assoc _ _ _)) ((hi.norm.pow 2).div_const 2) hs
    (fun δ hδ => by
      filter_upwards [((ht.norm.pow 2).div_const 2).eventually
        (lt_mem_nhds (sub_lt_self (‖wₜ‖ ^ 2 / 2) hδ))] with m hm
      linarith only [hm]) (henergy.trans (add_assoc _ _ _))

/-- Pull a measurable time restriction through the spatial-first product. -/
private theorem stopped_set_integral_snd {n : ℕ} {D : Set (Space n)} {a b : ℝ}
    {s : Set (Time a b)} (_hs : MeasurableSet s) (g : Space n × Time a b → ℝ)
    (hg : Integrable g (spaceTimeMeasure D a b)) :
    (∫ y in Prod.snd ⁻¹' s, g y ∂spaceTimeMeasure D a b) =
      ∫ τ in s, (∫ x, g (x,τ) ∂spatialMeasure D) ∂timeMeasure a b := by
  have hm : (spaceTimeMeasure D a b).restrict (Prod.snd ⁻¹' s) =
      (spatialMeasure D).prod ((timeMeasure a b).restrict s) := by
    simpa only [spaceTimeMeasure, univ_prod, Measure.restrict_univ] using
      (Measure.prod_restrict (μ := spatialMeasure D) (ν := timeMeasure a b) univ s).symm
  rw [hm]
  exact integral_prod_symm g (hm ▸ hg.integrableOn)

/-- Coercivity on the physical gradient allows shortening the nonnegative
flux work. The forcing and lifting work must keep their right-cell tails. -/
private theorem stopped_shorten_physical_energy {n : ℕ} (p : Exponent)
    {D : Set (Space n)} {a b : ℝ} (t : Time a b) (c : ℝ) (htc : t.val ≤ c)
    (Q : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D a b))
    (G L : Lp (HilbertVec n) p.q (spaceTimeMeasure D a b))
    (f q : Time a b → ℝ) (hf : Integrable f (timeMeasure a b))
    (hdiag : ∀ᵐ y ∂spaceTimeMeasure D a b, 0 ≤ inner ℝ (Q y) (G y))
    (hrep : ∀ᵐ r ∂timeMeasure a b,
      q r = ∫ x, inner ℝ (Q (x,r)) (G (x,r) - L (x,r)) ∂spatialMeasure D)
    {E₀ E₁ : ℝ}
    (hprefix : E₁ + (∫ r in {r : Time a b | r.val ≤ c}, q r ∂timeMeasure a b) ≤
      E₀ + ∫ r in {r : Time a b | r.val ≤ c}, f r ∂timeMeasure a b) :
    let P := {r : Time a b | r.val < t.val}
    let T := {r : Time a b | t.val < r.val ∧ r.val ≤ c}
    E₁ + (∫ y in Prod.snd ⁻¹' P, inner ℝ (Q y) (G y) ∂spaceTimeMeasure D a b) ≤
      E₀ + ((∫ r in P, f r ∂timeMeasure a b) + ∫ r in T, f r ∂timeMeasure a b) +
        ((∫ y in Prod.snd ⁻¹' P, inner ℝ (Q y) (L y) ∂spaceTimeMeasure D a b) +
          ∫ y in Prod.snd ⁻¹' T, inner ℝ (Q y) (L y) ∂spaceTimeMeasure D a b) := by
  intro P T
  let S := {r : Time a b | r.val ≤ c}
  have hP : MeasurableSet P := measurableSet_lt measurable_subtype_coe measurable_const
  have hT : MeasurableSet T := (measurableSet_lt measurable_const measurable_subtype_coe).inter
    (measurableSet_le measurable_subtype_coe measurable_const)
  have hS : MeasurableSet S := measurableSet_le measurable_subtype_coe measurable_const
  let μ := spaceTimeMeasure D a b
  let W (y : Space n × Time a b) := inner ℝ (Q y) (G y)
  let C (y : Space n × Time a b) := inner ℝ (Q y) (L y)
  have hW := integrable_dual_inner p (Lp.memLp Q) (Lp.memLp G)
  have hC := integrable_dual_inner p (Lp.memLp Q) (Lp.memLp L)
  have hWq : (∫ r in S, q r ∂timeMeasure a b) =
      (∫ y in Prod.snd ⁻¹' S, W y ∂μ) - ∫ y in Prod.snd ⁻¹' S, C y ∂μ := by
    rw [← integral_sub hW.integrableOn hC.integrableOn, stopped_set_integral_snd hS (fun y => inner ℝ (Q y) (G y) - inner ℝ (Q y) (L y)) (hW.sub hC)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hrep] with r hr
    rw [hr]
    exact integral_congr_ae (Eventually.of_forall fun x => inner_sub_right _ _ _)
  have hPS : P ⊆ S := fun _ hy => hy.le.trans htc
  have hWmono : (∫ y in Prod.snd ⁻¹' P, W y ∂μ) ≤ ∫ y in Prod.snd ⁻¹' S, W y ∂μ :=
    integral_mono_measure (Measure.restrict_mono (Set.preimage_mono hPS) le_rfl)
      (ae_restrict_of_ae hdiag) hW.integrableOn
  have hCs : (∫ y in Prod.snd ⁻¹' S, C y ∂μ) = (∫ y in Prod.snd ⁻¹' P, C y ∂μ) +
      ∫ y in Prod.snd ⁻¹' T, C y ∂μ := by
    rw [stopped_set_integral_snd hS _ hC, stopped_set_integral_snd hP _ hC,
      stopped_set_integral_snd hT _ hC]
    exact Wiener.Replacement.setIntegral_time_prefix_split t c htc _ hC.integral_prod_right
  have hfs := Wiener.Replacement.setIntegral_time_prefix_split t c htc f hf
  change E₁ + (∫ r in S, q r ∂timeMeasure a b) ≤ E₀ + ∫ r in S, f r ∂timeMeasure a b at hprefix
  rw [hWq, hCs, hfs] at hprefix
  change E₁ + (∫ y in Prod.snd ⁻¹' P, W y ∂μ) ≤ _ + _ +
    ((∫ y in Prod.snd ⁻¹' P, C y ∂μ) + ∫ y in Prod.snd ⁻¹' T, C y ∂μ)
  linarith only [hprefix, hWmono]

/-- For a structural field pulled back by a measurable map whose pushforward measure is dominated by
volume, weak gradient and flux limits satisfying the Minty upper bound on the restricted set
identify the limiting flux there almost everywhere. -/
private theorem coefficient_flux_of_shortened_diagonal {α : Type*} [MeasurableSpace α]
    {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {μ : Measure α} (x : α → Space n × ℝ) (hx : Measurable x) (hμ : μ.map x ≤ volume)
    (s : Set α) (G : ℕ → Lp (HilbertVec n) p.q μ) (g : Lp (HilbertVec n) p.q μ)
    (Q : ℕ → Lp (HilbertVec n) p.dual.q μ) (q : Lp (HilbertVec n) p.dual.q μ)
    (hQ : ∀ k, (Q k : α → HilbertVec n) =ᵐ[μ] fun y => A (x y) (G k y))
    (hGlim : ∀ R : StrongDual ℝ (Lp (HilbertVec n) p.q μ),
      Tendsto (fun k => R (G k)) atTop (𝓝 (R g)))
    (hQlim : ∀ R : StrongDual ℝ (Lp (HilbertVec n) p.dual.q μ),
      Tendsto (fun k => R (Q k)) atTop (𝓝 (R q)))
    (hdiag : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      (∫ y in s, inner ℝ (Q k y) (G k y) ∂μ) ≤ (∫ y in s, inner ℝ (q y) (g y) ∂μ) + ε) :
    (q : α → HilbertVec n) =ᵐ[μ.restrict s] fun y => A (x y) (g y) := by
  let r := μ.restrict s
  let R : Lp (HilbertVec n) p.q μ →L[ℝ] Lp (HilbertVec n) p.q r :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by simpa only [one_smul] using (Measure.restrict_le_self (μ := μ) (s := s)))
  let S : Lp (HilbertVec n) p.dual.q μ →L[ℝ] Lp (HilbertVec n) p.dual.q r :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by simpa only [one_smul] using (Measure.restrict_le_self (μ := μ) (s := s)))
  have hR (v : Lp (HilbertVec n) p.q μ) : (R v : α → HilbertVec n) =ᵐ[r] v :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ v
  have hS (v : Lp (HilbertVec n) p.dual.q μ) : (S v : α → HilbertVec n) =ᵐ[r] v :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ v
  have hres : r.map x ≤ volume := (Measure.map_mono Measure.restrict_le_self hx).trans hμ
  have hcomp (k : ℕ) : (S (Q k) : α → HilbertVec n) =ᵐ[r] fun y => A (x y) (R (G k) y) := by
    filter_upwards [hR (G k), hS (Q k), ae_restrict_of_ae (hQ k)] with y hy hq hqy
    rw [hq, hy, hqy]
  have hpair (v : Lp (HilbertVec n) p.q μ) (w : Lp (HilbertVec n) p.dual.q μ) :
      (∫ y, inner ℝ (S w y) (R v y) ∂r) = ∫ y in s, inner ℝ (w y) (v y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hR v, hS w] with y hv hw
    rw [hv, hw]
  have hdiag' (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop,
      (∫ y, inner ℝ (S (Q k) y) (R (G k) y) ∂r) ≤ (∫ y, inner ℝ (S q y) (R g y) ∂r) + ε := by
    simp only [hpair]
    exact hdiag ε hε
  have hid := coefficient_flux_of_weak_diagonal p (ν := ν) (Λ := Λ) A x hx hres
    (fun k => R (G k)) (R g) (fun k => S (Q k)) (S q) hcomp
    (fun F => hGlim (F.comp R)) (fun F => hQlim (F.comp S)) hdiag'
  filter_upwards [hR g, hS q, hid] with y hg hq hy
  exact hq.symm.trans (hy.trans (congrArg (A (x y)) hg))

set_option linter.unusedVariables false in
/-- The lifted implicit Euler limit retains the prescribed weak bottom trace. -/
theorem _root_.PParabolic.Coefficient.Internal.stopped_dirichlet_discrete_limit {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDL : Analysis.HasLipschitzBoundary D) (a b : ℝ) (hab : a < b) (F : Space n × ℝ → ℝ) (hF : ∃ U : Set (Space n × ℝ), IsOpen U ∧ (closure D ×ˢ Icc a b) ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U) (w₀ : ValueLp D) : let he := (IsWienerExponent.singular_threshold_and_energy hn p hp).2; ∃ (prof : Time a b → DirichletSpace hn p hD hDb) (d : Time a b → DirichletDual hn p hD hDb), MemLp prof p.q (timeMeasure a b) ∧ MemLp d p.dual.q (timeMeasure a b) ∧ MemLp (fun t => FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he (prof t)) ∞ (timeMeasure a b) ∧ (∀ᵐ t ∂timeMeasure a b, ∀ v : DirichletSpace hn p hD hDb, d t v + (∫ x in D, inner ℝ (A (x,t.val) (((prof t).gradientLp : Space n → HilbertVec n) x + testSpatialGradient F (x,t.val))) ((v.gradientLp : Space n → HilbertVec n) x)) = -(∫ x in D, testTimeDerivative F (x,t.val) * ((FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) : Space n → ℝ) x)) ∧ (∀ (v : (DirichletSpace hn p hD hDb)) (η : ℝ → ℝ), ContDiffOn ℝ 1 η (Icc a b) → (∃ c ∈ Ioo a b, EqOn η (fun _ => 0) (Icc c b)) → -(∫ t : Time a b, inner ℝ (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he (prof t)) (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) * deriv η t.val ∂timeMeasure a b) = inner ℝ w₀ (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) * η a + ∫ t : Time a b, d t v * η t.val ∂timeMeasure a b) := by
  dsimp only
  let he := (IsWienerExponent.singular_threshold_and_energy hn p hp).2
  let V := DirichletSpace hn p hD hDb
  let j := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
    (hn := hn) (p := p) (ho := hD) (hb := hDb) he
  let μ := timeMeasure a b
  let μQ := spaceTimeMeasure D a b
  obtain ⟨N, hN, hfit, hFs⟩ := hF
  let lift : PParabolic.Existence.Replacement.SmoothLifting D a b := ⟨F, N, hN, hfit, hFs⟩
  obtain ⟨f, c, E, S, L, u, hf, _, hforce, hc, hE, hS, hL, hinit, hinitV, hstep, hdual, hheight, hbudget⟩ :=
    exists_stopped_lifted_euler_family hn p (ν := ν) (Λ := Λ) A hD hDb he hab lift w₀
  let h (m : ℕ) := uniformStep a b (m + 1)
  have henergy (m : ℕ) : (∑ k : Fin (m + 1), h m * (c / 2) * ‖u m k.succ‖ ^ p.val) ≤ E :=
    le_trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => by positivity))) (hbudget m)
  have hΛ := (IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).le
  obtain ⟨θ, z, d, hθ, hvweak, hdweak, hvstrong, hzTop, hbottom⟩ :=
    exists_stopped_euler_linear_limits hn p hD hDb he hab w₀ u hc hE hS hΛ hL hinit hinitV hheight henergy hdual
  obtain ⟨W, hW₀, hWz, hWenergy⟩ := exists_energy_path_from_weak_bottom j
    (DirichletSpace.toValueLp_injective he) (DirichletSpace.denseRange_toValueContinuousLinearMap he)
    p hab w₀ (Lp.memLp z) (Lp.memLp d) hzTop hbottom
  let v (m : ℕ) := uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ)
  let hv (m : ℕ) : MemLp (v m) p.q μ := memLp_uniformStepProfile hab (Nat.succ_pos m) _ _
  let Z (m : ℕ) := (hv m).toLp (v m)
  have hgood := tendstoInMeasure_of_tendsto_eLpNorm p.q_ne_zero hvstrong
  obtain ⟨ρ, hρ, hpoint⟩ := hgood.exists_seq_tendsto_ae
  let θ₁ := θ ∘ ρ
  have hθ₁ : StrictMono θ₁ := hθ.comp hρ
  have hZweak (R : StrongDual ℝ (Lp V p.q μ)) :
      Tendsto (fun m => R (Z (θ₁ m))) atTop (𝓝 (R z)) := (hvweak R).comp hρ.tendsto_atTop
  obtain ⟨⟨B, hB, hbud⟩, _⟩ := stopped_euler_compactness_budgets j p hab u
    hc hE hS hΛ hL hinitV hheight henergy hdual
  have hZB : ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖Z (θ₁ m)‖ ≤ C := by
    refine ⟨B.toReal, ENNReal.toReal_nonneg, fun m => ?_⟩
    change ‖(hv (θ₁ m)).toLp (v (θ₁ m))‖ ≤ B.toReal
    rw [Lp.norm_toLp]
    apply ENNReal.toReal_mono hB.ne
    have hb := (hbud (θ₁ m)).1
    have hV : step (stoppedUniformGrid hab (θ₁ m)) (u (θ₁ m)) = v (θ₁ m) :=
      funext (stopped_uniform_grid_step hab (θ₁ m) (u (θ₁ m)))
    rwa [hV] at hb
  obtain ⟨_, _, _, _, _, _, _, hGrad, _⟩ := exists_stopped_lift_data hn p hD hDb he lift
  let ℓraw (y : Space n × Time a b) := testSpatialGradient F (y.1,y.2.val)
  have hℓ : MemLp ℓraw p.q μQ := Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
    (hGrad a b le_rfl le_rfl).1
  let ℓ := hℓ.toLp ℓraw
  obtain ⟨G, Q', q, κ, hκ, hG, hQ', hGweak, hQweak⟩ :=
    exists_shifted_flux_weak_subsequence hn p (ν := ν) (Λ := Λ) A hD hDb
      (fun m => Z (θ₁ m)) z hZweak hZB ℓ
  let σ := θ₁ ∘ κ
  have hσ : StrictMono σ := hθ₁.comp hκ
  let Q (m : ℕ) := Q' (κ m)
  let g (m : ℕ) := ℓ + G (Z (σ m))
  let g₀ := ℓ + G z
  have hQclass m : (Q m : Space n × Time a b → HilbertVec n) =ᵐ[μQ]
      fun y => A (y.1,y.2.val) (g m y) := hQ' (κ m)
  have hℓsec := FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hℓ.coeFn_toLp
  have hgsec (w : Lp V p.q μ) : ∀ᵐ t ∂μ, ∀ᵐ x ∂spatialMeasure D,
      (ℓ + G w) (x,t) = ((w t).gradientLp x + testSpatialGradient F (x,t.val)) := by
    filter_upwards [hG w, hℓsec, FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections
      (Lp.coeFn_add ℓ (G w))] with t ht heq hadd
    filter_upwards [ht, heq, hadd] with x hx hf ha
    rw [ha, Pi.add_apply, hx, hf]
    exact add_comm _ _
  have hQsec (m : ℕ) : ∀ᵐ τ ∂μ, ∀ᵐ x ∂spatialMeasure D,
      Q m (x,τ) = A (x,τ.val) (testSpatialGradient F (x,τ.val) +
        (u (σ m) (uniformCellIndex hab (Nat.succ_pos (σ m)) τ).succ).gradientLp x) := by
    filter_upwards [FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections (hQclass m),
      hgsec (Z (σ m)), (hv (σ m)).coeFn_toLp] with τ hq hg hvτ
    filter_upwards [hq, hg] with x hx hgx
    rw [hx, show g m (x,τ) = _ from hgx, show Z (σ m) τ = v (σ m) τ from hvτ, add_comm]
    rfl
  let fLp := hf.toLp f
  have hforce' : ∀ᵐ t ∂μ, ∀ v : V,
      fLp t v = -(∫ x, testTimeDerivative F (x,t.val) * (j v : Space n → ℝ) x ∂spatialMeasure D) := by
    filter_upwards [hforce, hf.coeFn_toLp] with t ht hf₁ v₁
    rw [show fLp t = f t from hf₁]
    exact ht v₁
  have hstep' (m : ℕ) (k : Fin (m + 1)) (v₁ : V) :
      (h m)⁻¹ * inner ℝ (j (u m k.succ) - j (u m k.castSucc)) (j v₁) +
        (h m)⁻¹ * (∫ y, inner ℝ (A y (testSpatialGradient F y + (u m k.succ).gradientLp y.1))
          (v₁.gradientLp y.1) ∂cylinderMeasure D (uniformTime hab (Nat.succ_pos m) k.castSucc).val
            (uniformTime hab (Nat.succ_pos m) k.succ).val) = uniformTimeAverage hab (Nat.succ_pos m) fLp k v₁ := by
    have hfavg : uniformTimeAverage hab (Nat.succ_pos m) fLp k = uniformTimeAverage hab (Nat.succ_pos m) f k := by
      unfold uniformTimeAverage
      exact congrArg ((h m)⁻¹ • ·) (integral_congr_ae (ae_restrict_of_ae hf.coeFn_toLp))
    rw [hfavg]
    exact hstep m k v₁
  obtain ⟨R, hR, hcell, hbalance⟩ := stopped_pre_minty_balance hn p (ν := ν) (Λ := Λ) A hD hDb he hab
    F u σ hσ.tendsto_atTop fLp d Q q hQsec hQweak (fun s t hs ht => (hGrad s t hs ht).1)
    (fun T => (hdweak T).comp (hρ.tendsto_atTop.comp hκ.tendsto_atTop)) hstep'
  have hΦ (w : Lp V p.q μ) : ∀ᵐ t ∂μ, ∀ᵐ x ∂spatialMeasure D,
      (ℓ + G w) (x,t) - ℓ (x,t) = (w t).gradientLp x := by
    filter_upwards [hgsec w, hℓsec] with t hg hl
    filter_upwards [hg, hl] with x hx hy
    rw [hx, hy, add_sub_cancel_right]
  have hpull : Measurable (fun y : Space n × Time a b => (y.1,y.2.val)) :=
    measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have hμ : μQ.map (fun y : Space n × Time a b => (y.1,y.2.val)) ≤ volume := by
    change (spaceTimeMeasure D a b).map (Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := a) (T := b)) ≤ volume
    rw [Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure, cylinder_measure_eq_restrict]
    exact Measure.restrict_le_self
  have hpos (m : ℕ) : ∀ᵐ y ∂μQ, 0 ≤ inner ℝ (Q m y) (g m y) := by
    filter_upwards [hQclass m, ae_of_ae_map hpull.aemeasurable
      (ae_mono hμ (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)))] with y hy hc'
    rw [hy]
    exact (mul_nonneg (IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).le
      (Real.rpow_nonneg (norm_nonneg _) _)).trans (hc' _)
  have hrep (m : ℕ) : ∀ᵐ r ∂μ, R (Q m) r (v (σ m) r) =
      ∫ x, inner ℝ (Q m (x,r)) (g m (x,r) - ℓ (x,r)) ∂spatialMeasure D := by
    filter_upwards [hR (Q m), hΦ (Z (σ m)), (hv (σ m)).coeFn_toLp] with r hr hφ hv₁
    rw [hr]
    apply integral_congr_ae
    filter_upwards [hφ] with x hx
    rw [show g m (x,r) - ℓ (x,r) = _ from hx, show Z (σ m) r = v (σ m) r from hv₁]
  have hrep₀ : ∀ᵐ r ∂μ, d r (z r) = fLp r (z r) -
      (∫ x, inner ℝ (q (x,r)) (g₀ (x,r) - ℓ (x,r)) ∂spatialMeasure D) := by
    filter_upwards [hR q, hΦ z, Lp.coeFn_add d (R q)] with r hr hφ ha
    have hh : d r (z r) + R q r (z r) = fLp r (z r) := by
      change (d r + R q r) (z r) = fLp r (z r)
      rw [← show (d + R q) r = d r + R q r from ha, hbalance]
    have heq : R q r (z r) = ∫ x, inner ℝ (q (x,r)) (g₀ (x,r) - ℓ (x,r)) ∂spatialMeasure D := by
      rw [hr]
      apply integral_congr_ae
      filter_upwards [hφ] with x hx
      rw [show g₀ (x,r) - ℓ (x,r) = _ from hx]
    linarith only [hh, heq]
  have htenergy (t : Time a b) : ‖W (Time.toClosed t)‖ ^ 2 / 2 +
      (∫ y in {y : Space n × Time a b | y.2.val < t.val}, inner ℝ (q y) (g₀ y) ∂μQ) =
        ‖w₀‖ ^ 2 / 2 + (∫ r in {r : Time a b | r.val < t.val}, fLp r (z r) ∂μ) +
          ∫ y in {y : Space n × Time a b | y.2.val < t.val}, inner ℝ (q y) (ℓ y) ∂μQ := by
    let P := {r : Time a b | r.val < t.val}
    have hP : MeasurableSet P := measurableSet_lt measurable_subtype_coe measurable_const
    have hi₀ := integrable_dual_inner p (Lp.memLp q) (Lp.memLp g₀)
    have hiL := integrable_dual_inner p (Lp.memLp q) (Lp.memLp ℓ)
    have hiF := FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (Lp.memLp fLp) (Lp.memLp z)
    have hfib : (∫ r in P, d r (z r) ∂μ) = (∫ r in P, fLp r (z r) ∂μ) -
        ((∫ y in Prod.snd ⁻¹' P, inner ℝ (q y) (g₀ y) ∂μQ) -
          ∫ y in Prod.snd ⁻¹' P, inner ℝ (q y) (ℓ y) ∂μQ) := by
      have hI : IntegrableOn (fun τ => ∫ x,
          inner ℝ (q (x,τ)) (g₀ (x,τ)) - inner ℝ (q (x,τ)) (ℓ (x,τ)) ∂spatialMeasure D) P μ :=
        (hi₀.sub hiL).integral_prod_right.integrableOn
      rw [← integral_sub hi₀.integrableOn hiL.integrableOn,
        stopped_set_integral_snd hP (fun y => inner ℝ (q y) (g₀ y) - inner ℝ (q y) (ℓ y)) (hi₀.sub hiL),
        ← integral_sub hiF.integrableOn hI]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hrep₀] with r hr
      rw [hr]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => inner_sub_right _ _ _
    have hw := hWenergy (Time.toClosed t)
    have hsplit := Wiener.Replacement.setIntegral_time_prefix_split t t.val le_rfl
      (fun r => d r (z r)) (FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (Lp.memLp d) (Lp.memLp z))
    have hempty : {r : Time a b | t.val < r.val ∧ r.val ≤ t.val} = ∅ := by
      ext r
      exact iff_of_false (fun ⟨h₁,h₂⟩ => (not_lt_of_ge h₂) h₁) (notMem_empty r)
    rw [hempty, setIntegral_empty, add_zero] at hsplit
    have hs : timeSlice (initialTime hab) (Time.toClosed t) = {r : Time a b | r.val ≤ t.val} := by
      ext r
      exact and_iff_right r.property.1
    change _ = ∫ r in timeSlice (initialTime hab) (Time.toClosed t), d r (z r) ∂μ at hw
    rw [hs, hsplit, hfib] at hw
    change ‖W (Time.toClosed t)‖ ^ 2 / 2 + (∫ y in Prod.snd ⁻¹' P, inner ℝ (q y) (g₀ y) ∂μQ) =
      ‖w₀‖ ^ 2 / 2 + (∫ r in P, fLp r (z r) ∂μ) + ∫ y in Prod.snd ⁻¹' P, inner ℝ (q y) (ℓ y) ∂μQ
    linarith only [hw]
  have hfinite (m : ℕ) (t : Time a b) := by
    let k := uniformCellIndex hab (Nat.succ_pos (σ m)) t
    let b' := uniformTime hab (Nat.succ_pos (σ m)) k.succ
    have hpr := stopped_prefix_flux_energy j p hab (Nat.succ_pos (σ m)) (u (σ m))
      (R (Q m)) fLp (Lp.memLp _) (Lp.memLp _) (hcell m) k
    have hs : timeSlice (initialTime hab) b' = {r : Time a b | r.val ≤ b'.val} := by
      ext r
      exact and_iff_right r.property.1
    change ‖j (u (σ m) k.succ)‖ ^ 2 / 2 + (∫ r in timeSlice (initialTime hab) b',
      R (Q m) r (v (σ m) r) ∂μ) ≤ ‖j (u (σ m) 0)‖ ^ 2 / 2 +
        ∫ r in timeSlice (initialTime hab) b', fLp r (v (σ m) r) ∂μ at hpr
    rw [hs] at hpr
    exact stopped_shorten_physical_energy p t b'.val (uniformCellIndex_mem hab (Nat.succ_pos (σ m)) t).2
      (Q m) (g m) ℓ (fun r => fLp r (v (σ m) r)) (fun r => R (Q m) r (v (σ m) r))
      (FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (Lp.memLp fLp) (hv (σ m)))
      (hpos m) (hrep m) hpr
  have hgood' : ∀ᵐ t ∂μ, Tendsto (fun m => j (u (σ m)
      (uniformCellIndex hab (Nat.succ_pos (σ m)) t).succ)) atTop (𝓝 (W (Time.toClosed t))) := by
    filter_upwards [hpoint, hWz] with t ht hw
    rw [← hw]
    exact ht.comp hκ.tendsto_atTop
  let Good := {t : Time a b | Tendsto (fun m => j (u (σ m)
      (uniformCellIndex hab (Nat.succ_pos (σ m)) t).succ)) atTop (𝓝 (W (Time.toClosed t)))}
  obtain ⟨ts, _, hts, htsGood⟩ := Wiener.Replacement.exists_increasing_lifted_good_times hab Good hgood'
  let P (k : ℕ) : Set (Space n × Time a b) := {y | y.2.val < (ts k).val}
  have hshort (k : ℕ) : (q : Space n × Time a b → HilbertVec n) =ᵐ[μQ.restrict (P k)]
      fun y => A (y.1,y.2.val) (g₀ y) := by
    have hdiag := stopped_good_time_limsup hab p σ hσ (ts k) (fun m => j (u (σ m) 0))
      (fun m => j (u (σ m) (uniformCellIndex hab (Nat.succ_pos (σ m)) (ts k)).succ))
      w₀ (W (Time.toClosed (ts k))) (hinit.comp hσ.tendsto_atTop) (htsGood k)
      (fun m => Z (σ m)) z fLp g g₀ ℓ Q q (fun T => (hZweak T).comp hκ.tendsto_atTop) hQweak
    have hdiag' := hdiag (fun m => by
      have heq (s : Set (Time a b)) : (∫ τ in s, fLp τ (Z (σ m) τ) ∂μ) =
          ∫ τ in s, fLp τ (v (σ m) τ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (hv (σ m)).coeFn_toLp] with τ hτ
        rw [show Z (σ m) τ = v (σ m) τ from hτ]
      rw [heq, heq]
      exact hfinite m (ts k)) (htenergy (ts k))
    exact coefficient_flux_of_shortened_diagonal p (ν := ν) (Λ := Λ) A _ hpull hμ (P k) g g₀ Q q
      hQclass hGweak hQweak hdiag'
  have hUnion : ⋃ k, P k = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨k, hk⟩ := (hts.eventually (lt_mem_nhds y.2.property.2)).exists
    exact mem_iUnion.mpr ⟨k,hk⟩
  have hid : (q : Space n × Time a b → HilbertVec n) =ᵐ[μQ] fun y => A (y.1,y.2.val) (g₀ y) := by
    have hm : μQ.restrict (⋃ k, P k) = μQ := by rw [hUnion, Measure.restrict_univ]
    exact (congrArg (fun μ' => (q : Space n × Time a b → HilbertVec n) =ᵐ[μ']
      fun y => A (y.1,y.2.val) (g₀ y)) hm).mp ((ae_eq_restrict_iUnion_iff P _ _).mpr hshort)
  exact ⟨z, d, Lp.memLp z, Lp.memLp d, hzTop,
    stopped_literal_balance_of_identified_flux hn p A hD hDb he F z d fLp q g₀ R
      (hR q) (hgsec z) hid hforce' hbalance, hbottom⟩

end LiftedEuler

section LiftEnergy

open PParabolic.FunctionSpaces (DirichletSpace)
open PParabolic.Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testSpatialGradient testTimeDerivative)

/-- The weak bottom pairing gives the closed path, its distributional derivative
and the incoming value. -/
private theorem stopped_lift_path {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {a b : ℝ} (hab : a < b)
    {prof : Time a b → DirichletSpace hn p hD hDb} {d : Time a b → DirichletDual hn p hD hDb}
    (w₀ : ValueLp D)
    (hz : MemLp prof p.q (timeMeasure a b)) (hd : MemLp d p.dual.q (timeMeasure a b))
    (hH : MemLp (fun t => FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he (prof t)) ∞
      (timeMeasure a b))
    (hbottom : ∀ (v : DirichletSpace hn p hD hDb) (η : ℝ → ℝ), ContDiffOn ℝ 1 η (Icc a b) →
      (∃ c ∈ Ioo a b, EqOn η (fun _ => 0) (Icc c b)) →
      -(∫ t : Time a b, inner ℝ (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he (prof t))
          (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) * deriv η t.val
          ∂timeMeasure a b) =
        inner ℝ w₀ (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) * η a +
          ∫ t : Time a b, d t v * η t.val ∂timeMeasure a b) :
    ∃ w : HPath D a b, (∀ᵐ t ∂timeMeasure a b,
        FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he (prof t) = w.interior t) ∧
      FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb he w d ∧
      w (initialTime hab) = w₀ := by
  let j := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
    (hn := hn) (ho := hD) (hb := hDb) (p := p) he
  obtain ⟨U, hU₀, hU, _⟩ := exists_energy_path_from_weak_bottom j
    (DirichletSpace.toValueLp_injective he) (DirichletSpace.denseRange_toValueContinuousLinearMap he)
    p hab w₀ hz hd hH hbottom
  refine ⟨U, hU, ?_, hU₀⟩
  intro v η hη _hηc hηs
  have hb' : (tsupport η)ᶜ ∈ 𝓝 b := (isClosed_tsupport η).isOpen_compl.mem_nhds
    (fun ht => (lt_irrefl b) (hηs ht).2)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hb'
  let c := max ((a + b) / 2) (b - r / 2)
  have hcb : c < b := max_lt (by linarith only [hab]) (by linarith only [hr])
  have hac : a < c := (show a < (a + b) / 2 by linarith only [hab]).trans_le (le_max_left _ _)
  have hηzero : EqOn η (fun _ => 0) (Icc c b) := by
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    have ht' := (le_max_right ((a + b) / 2) (b - r / 2)).trans ht.1
    linarith only [ht', hr]
  have ha : η a = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (lt_irrefl a) (hηs ht).1)
  have hbot := hbottom v η (hη.contDiffOn.of_le (by simp)) ⟨c, ⟨hac, hcb⟩, hηzero⟩
  rw [ha, mul_zero, zero_add, neg_eq_iff_eq_neg] at hbot
  rw [← hbot]
  apply integral_congr_ae
  filter_upwards [hU] with t ht
  change inner ℝ (U (Time.toClosed t)) _ * _ = _
  rw [← ht]
  rfl

/-- The literal lifted flux of a Bochner Dirichlet profile has `L^{p'}` sections. -/
private theorem ae_memLp_lift_flux {n : ℕ} (hn : 2 ≤ n) (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    {F : Space n × ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hcF : HasCompactSupport F)
    {z : Time a b → DirichletSpace hn p hD hDb} (hz : MemLp z p.q (timeMeasure a b)) :
    ∀ᵐ t ∂timeMeasure a b, MemLp (fun x => A (x,t.val)
      (((z t).gradientLp : Space n → HilbertVec n) x + testSpatialGradient F (x,t.val)))
      p.dual.q (spatialMeasure D) := by
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let S := DirichletSpace.toSobolevContinuousLinearMap (hn := hn) (p := p) (ho := hD) (hb := hDb)
  let s := fun t => S (z t)
  have hs : MemLp s p.q (timeMeasure a b) := S.comp_memLp' hz
  obtain ⟨_, G, _, _, hrep, hmom⟩ :=
    FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives
      p hD a b s hs.aestronglyMeasurable
  have hG := ((hmom p.q p.q_lt_top.ne hs).2.2 rfl).2.1
  let Gr : Space n × ℝ → HilbertVec n := fun y =>
    if h : y.2 ∈ Ioo a b then G (y.1, ⟨y.2, h⟩) else 0
  have hGval (y : Space n × Time a b) : Gr (y.1, y.2.val) = G y := dif_pos y.2.property
  have hGr : MemLp Gr p.q (cylinderMeasure D a b) :=
    Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp (by simpa only [hGval] using hG)
  let : IsFiniteMeasureOnCompacts (cylinderMeasure D a b) :=
    (cylinder_measure_eq_restrict D a b).symm ▸ inferInstanceAs
      (IsFiniteMeasureOnCompacts (volume.restrict (spaceTimeCylinder D a b)))
  have hFG : MemLp (testSpatialGradient F) p.q (cylinderMeasure D a b) :=
    Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hF hcF _ _
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hflux := max_memLp_flux (ν := ν) (Λ := Λ) A (hGr.add hFG)
  have hsec : ∀ᵐ t ∂timeMeasure a b, MemLp (fun x => A (x,t.val) ((Gr + testSpatialGradient F) (x,t.val)))
      p.dual.q (spatialMeasure D) :=
    Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
      (Analysis.Internal.ae_memLp_sections p.dual hflux)
  filter_upwards [hsec, hrep] with t ht hrt
  refine ht.ae_eq ?_
  filter_upwards [hrt.2.1] with x hx
  simp only [Pi.add_apply]
  rw [hGval (x, t)]
  rw [← hx]
  rfl

/-- Monotonicity of the field and the closed energy identity give uniqueness of
the lifted path with a prescribed incoming value. -/
private theorem stopped_lift_unique {n : ℕ} (hn : 2 ≤ n) (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {a b : ℝ} (hab : a < b)
    {F : Space n × ℝ → ℝ}
    (hF : ∃ U : Set (Space n × ℝ), IsOpen U ∧ (closure D ×ˢ Icc a b) ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F U)
    {w₁ w₂ : HPath D a b} {z₁ z₂ : Time a b → DirichletSpace hn p hD hDb}
    {d₁ d₂ : Time a b → DirichletDual hn p hD hDb}
    (hz₁ : MemLp z₁ p.q (timeMeasure a b)) (hz₂ : MemLp z₂ p.q (timeMeasure a b))
    (hd₁ : MemLp d₁ p.dual.q (timeMeasure a b)) (hd₂ : MemLp d₂ p.dual.q (timeMeasure a b))
    (hs₁ : ∀ᵐ t ∂timeMeasure a b,
      FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he (z₁ t) = w₁.interior t)
    (hs₂ : ∀ᵐ t ∂timeMeasure a b,
      FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he (z₂ t) = w₂.interior t)
    (hder₁ : FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb he w₁ d₁)
    (hder₂ : FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb he w₂ d₂)
    (h0 : w₁ (initialTime hab) = w₂ (initialTime hab))
    (heq₁ : ∀ᵐ t ∂timeMeasure a b, ∀ v : DirichletSpace hn p hD hDb, d₁ t v +
      (∫ x in D, inner ℝ (A (x,t.val) (((z₁ t).gradientLp : Space n → HilbertVec n) x +
        testSpatialGradient F (x,t.val))) ((v.gradientLp : Space n → HilbertVec n) x)) =
      -(∫ x in D, testTimeDerivative F (x,t.val) *
        ((FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) : Space n → ℝ) x))
    (heq₂ : ∀ᵐ t ∂timeMeasure a b, ∀ v : DirichletSpace hn p hD hDb, d₂ t v +
      (∫ x in D, inner ℝ (A (x,t.val) (((z₂ t).gradientLp : Space n → HilbertVec n) x +
        testSpatialGradient F (x,t.val))) ((v.gradientLp : Space n → HilbertVec n) x)) =
      -(∫ x in D, testTimeDerivative F (x,t.val) *
        ((FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) : Space n → ℝ) x)) :
    w₁ = w₂ := by
  obtain ⟨U₀, hU₀, hfit, hFs⟩ := hF
  let L : PParabolic.Existence.Replacement.SmoothLifting D a b := ⟨F, U₀, hU₀, hfit, hFs⟩
  obtain ⟨F₀, hF₀, hcF₀, hloc⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb L
  have hgrad (t : Time a b) : ∀ᵐ x ∂spatialMeasure D,
      testSpatialGradient F₀ (x,t.val) = testSpatialGradient F (x,t.val) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hl : F₀ =ᶠ[𝓝 (x,t.val)] F :=
      hloc (x,t.val) ⟨subset_closure hx, Ioo_subset_Icc_self t.property⟩
    unfold testSpatialGradient
    rw [hl.fderiv_eq]
  let j := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
    (hn := hn) (ho := hD) (hb := hDb) (p := p) he
  have hder := hder₁.sub he hder₂ hd₁ hd₂
  have hjz : ∀ᵐ t ∂timeMeasure a b, j ((z₁ - z₂) t) = (w₁ - w₂).interior t := by
    filter_upwards [hs₁, hs₂] with t h₁ h₂
    change j (z₁ t - z₂ t) = w₁.interior t - w₂.interior t
    rw [map_sub]
    exact congrArg₂ (· - ·) h₁ h₂
  have hH : MemLp (fun t => j ((z₁ - z₂) t)) ∞ (timeMeasure a b) :=
    (memLp_congr_ae hjz).2 ((w₁ - w₂).memLp_interior ∞)
  have hweak : ∀ (v : DirichletSpace hn p hD hDb) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : Time a b, inner ℝ (j ((z₁ - z₂) t)) (j v) * deriv φ t.val ∂timeMeasure a b) =
        -(∫ t : Time a b, (d₁ - d₂) t v * φ t.val ∂timeMeasure a b) := by
    intro v φ hφ hc hs
    have h := hder v φ hφ hc hs
    refine Eq.trans ?_ h
    apply integral_congr_ae
    filter_upwards [hjz] with t ht
    rw [ht]
    rfl
  obtain ⟨U, ⟨hUae, _, _, henergy, _⟩, _⟩ :=
    FunctionSpaces.Internal.Evolution.AbstractEnergy.existsUnique_energy_path j
      (DirichletSpace.toValueLp_injective he) (DirichletSpace.denseRange_toValueContinuousLinearMap he)
      hab p (hz₁.sub hz₂) (hd₁.sub hd₂) hH hweak
  have hUe : U = w₁ - w₂ := FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hab U
    (w₁ - w₂) (by
      filter_upwards [hUae, hjz] with t h1 h2
      exact h1.symm.trans h2)
  have hmonoC : ∀ᵐ y ∂cylinderMeasure D a b, ∀ ξ η : HilbertVec n,
      0 ≤ inner ℝ (A y ξ - A y η) (ξ - η) := by
    rw [cylinder_measure_eq_restrict]
    filter_upwards [ae_mono Measure.restrict_le_self
      (IsPStructure.strictMono (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with y hy ξ η
    by_cases h : ξ = η
    · simp [h]
    · exact (hy ξ η h).le
  have hmonoT : ∀ᵐ t ∂timeMeasure a b, ∀ᵐ x ∂spatialMeasure D, ∀ ξ η : HilbertVec n,
      0 ≤ inner ℝ (A (x,t.val) ξ - A (x,t.val) η) (ξ - η) :=
    Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
      (FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections
        (P := fun y : Space n × ℝ => ∀ ξ η : HilbertVec n, 0 ≤ inner ℝ (A y ξ - A y η) (ξ - η))
        hmonoC)
  have hi₁ := ae_memLp_lift_flux hn p (ν := ν) (Λ := Λ) A hD hDb hF₀ hcF₀ hz₁
  have hi₂ := ae_memLp_lift_flux hn p (ν := ν) (Λ := Λ) A hD hDb hF₀ hcF₀ hz₂
  have hsign : ∀ᵐ τ ∂timeMeasure a b, (d₁ - d₂) τ ((z₁ - z₂) τ) ≤ 0 := by
    filter_upwards [heq₁, heq₂, hi₁, hi₂, hmonoT] with τ e₁ e₂ m₁ m₂ hm
    let X₁ : Space n → HilbertVec n := fun x =>
      ((z₁ τ).gradientLp : Space n → HilbertVec n) x + testSpatialGradient F (x,τ.val)
    let X₂ : Space n → HilbertVec n := fun x =>
      ((z₂ τ).gradientLp : Space n → HilbertVec n) x + testSpatialGradient F (x,τ.val)
    let g : Space n → HilbertVec n := ((z₁ τ - z₂ τ).gradientLp : Space n → HilbertVec n)
    have hgz : g =ᵐ[spatialMeasure D] fun x => ((z₁ τ).gradientLp : Space n → HilbertVec n) x -
        ((z₂ τ).gradientLp : Space n → HilbertVec n) x := by
      change ((z₁ τ - z₂ τ).gradientLp : Space n → HilbertVec n) =ᵐ[spatialMeasure D] _
      rw [DirichletSpace.gradientLp_sub]
      exact Lp.coeFn_sub _ _
    have hI₁ : Integrable (fun x => inner ℝ (A (x,τ.val) (X₁ x)) (g x)) (spatialMeasure D) :=
      (Analysis.Internal.integrable_dual_inner p m₁ (Lp.memLp (z₁ τ - z₂ τ).gradientLp)).congr (by
        filter_upwards [hgrad τ] with x hx
        simp only [X₁, g, hx])
    have hI₂ : Integrable (fun x => inner ℝ (A (x,τ.val) (X₂ x)) (g x)) (spatialMeasure D) :=
      (Analysis.Internal.integrable_dual_inner p m₂ (Lp.memLp (z₁ τ - z₂ τ).gradientLp)).congr (by
        filter_upwards [hgrad τ] with x hx
        simp only [X₂, g, hx])
    have k₁ := e₁ (z₁ τ - z₂ τ)
    have k₂ := e₂ (z₁ τ - z₂ τ)
    have hdiff : (d₁ - d₂) τ ((z₁ - z₂) τ) =
        -(∫ x, inner ℝ (A (x,τ.val) (X₁ x) - A (x,τ.val) (X₂ x)) (g x) ∂spatialMeasure D) := by
      simp only [inner_sub_left]
      rw [integral_sub hI₁ hI₂]
      change d₁ τ (z₁ τ - z₂ τ) - d₂ τ (z₁ τ - z₂ τ) = _
      change d₁ τ (z₁ τ - z₂ τ) + (∫ x, inner ℝ (A (x,τ.val) (X₁ x)) (g x) ∂spatialMeasure D) = _
        at k₁
      change d₂ τ (z₁ τ - z₂ τ) + (∫ x, inner ℝ (A (x,τ.val) (X₂ x)) (g x) ∂spatialMeasure D) = _
        at k₂
      linarith only [k₁, k₂]
    rw [hdiff, neg_nonpos]
    apply integral_nonneg_of_ae
    filter_upwards [hgz, hm] with x hx hmx
    rw [hx]
    have hX : ((z₁ τ).gradientLp : Space n → HilbertVec n) x -
        ((z₂ τ).gradientLp : Space n → HilbertVec n) x = X₁ x - X₂ x := by
      simp only [X₁, X₂]
      abel
    rw [hX]
    exact hmx _ _
  have hzero : ∀ t : ClosedTime a b, (w₁ - w₂) t = 0 := by
    intro t
    have hE := henergy (initialTime hab) t t.property.1
    rw [hUe] at hE
    have h00 : (w₁ - w₂) (initialTime hab) = 0 := by
      change w₁ (initialTime hab) - w₂ (initialTime hab) = 0
      rw [h0, sub_self]
    rw [h00, norm_zero] at hE
    have hint : (∫ τ, (d₁ - d₂) τ ((z₁ - z₂) τ) ∂timeSliceMeasure (initialTime hab) t) ≤ 0 :=
      integral_nonpos_of_ae (ae_restrict_of_ae hsign)
    have hsq : ‖(w₁ - w₂) t‖ ^ 2 ≤ 0 := by nlinarith only [hE, hint]
    exact norm_eq_zero.mp (le_antisymm (by nlinarith only [hsq, norm_nonneg ((w₁ - w₂) t)])
      (norm_nonneg _))
  ext1 t
  exact sub_eq_zero.mp (hzero t)

/-- The smooth lift has its own continuous pivot with the literal time-derivative load. -/
private theorem stopped_lift_pivot {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {a b : ℝ}
    (L : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ (P : HPath D a b) (g : Time a b → DirichletDual hn p hD hDb),
      (∀ t : ClosedTime a b, (P t : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => L.toFun (x,t.val)) ∧
      MemLp g p.dual.q (timeMeasure a b) ∧
      FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb he P g ∧
      ∀ᵐ t ∂timeMeasure a b, ∀ v : DirichletSpace hn p hD hDb,
        g t v = ∫ x in D, testTimeDerivative L.toFun (x,t.val) *
          ((FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) : Space n → ℝ) x := by
  obtain ⟨P, hP⟩ := PParabolic.Existence.Internal.Replacement.exists_lifting_HPath hD hDb L
  obtain ⟨_, _, f, _, _, hf, _, _, hfval⟩ := exists_stopped_lift_data hn p hD hDb he L
  obtain ⟨F₀, hF₀, hcF₀, hloc⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb L
  have hval : ∀ᵐ t ∂timeMeasure a b, ∀ v : DirichletSpace hn p hD hDb,
      (-(f t)) v = ∫ x in D, testTimeDerivative L.toFun (x,t.val) *
        ((FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) : Space n → ℝ) x := by
    filter_upwards [hfval] with t ht v
    rw [show (-(f t)) v = -(f t v) from rfl, ht v, neg_neg]
  refine ⟨P, fun t => -(f t), hP, hf.neg, ?_, hval⟩
  apply Wiener.Replacement.hasDistributionalTimeDerivative_smooth_lifting hn p hD hDb he L P hP
  filter_upwards [hval] with t ht v
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let V := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v
  have hpt (x : D) :
      PParabolic.Existence.Internal.Replacement.liftingTimeDerivative L x (Time.toClosed t) *
        (V : Space n → ℝ) x.val = testTimeDerivative F₀ (x.val, t.val) * (V : Space n → ℝ) x.val := by
    rw [(PParabolic.Existence.Internal.Replacement.lifting_derivatives_of_local_extension
      L F₀ hF₀ hloc x (Time.toClosed t)).2]
    rfl
  have hloc' : ∀ᵐ x ∂spatialMeasure D, testTimeDerivative F₀ (x,t.val) * (V : Space n → ℝ) x =
      testTimeDerivative L.toFun (x,t.val) * (V : Space n → ℝ) x := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hl : F₀ =ᶠ[𝓝 (x,t.val)] L.toFun :=
      hloc (x,t.val) ⟨subset_closure hx, Ioo_subset_Icc_self t.property⟩
    unfold testTimeDerivative
    rw [hl.fderiv_eq]
  have htime : Continuous (testTimeDerivative F₀) :=
    (hF₀.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨T, hT⟩ := (hDb.isCompact_closure.prod (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
    htime.continuousOn
  have hFs : MemLp (fun x => testTimeDerivative F₀ (x,t.val)) 2 (spatialMeasure D) :=
    MemLp.of_bound ((htime.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) T
      ((ae_restrict_mem hD.measurableSet).mono fun x hx =>
        hT (x,t.val) ⟨subset_closure hx, Ioo_subset_Icc_self t.property⟩)
  have hint : Integrable (fun x => testTimeDerivative F₀ (x,t.val) * (V : Space n → ℝ) x)
      (spatialMeasure D) := hFs.integrable_mul (Lp.memLp V)
  refine ⟨((PParabolic.Existence.Internal.Replacement.integrable_liftingDomain_iff hD _).mp hint).congr
    (ae_of_all _ fun x => (hpt x).symm), ?_⟩
  rw [ht v]
  calc
    _ = ∫ x, testTimeDerivative F₀ (x,t.val) * (V : Space n → ℝ) x ∂spatialMeasure D :=
      (integral_congr_ae hloc').symm
    _ = ∫ x : D, testTimeDerivative F₀ (x.val,t.val) * (V : Space n → ℝ) x.val
        ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D hD :=
      (PParabolic.Existence.Internal.Replacement.integral_liftingDomain hD
        (fun x => testTimeDerivative F₀ (x,t.val) * (V : Space n → ℝ) x)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun x => (hpt x).symm)

/-- The lifted path solves the literal space-time equation for the lift plus its increment. -/
private theorem stopped_lift_weak_solution {n : ℕ} (hn : 2 ≤ n) (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {a b : ℝ} (hab : a < b)
    {F : Space n × ℝ → ℝ}
    (hF : ∃ U : Set (Space n × ℝ), IsOpen U ∧ (closure D ×ˢ Icc a b) ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F U)
    {w : HPath D a b} {z : Time a b → DirichletSpace hn p hD hDb}
    {d : Time a b → DirichletDual hn p hD hDb}
    (hz : MemLp z p.q (timeMeasure a b)) (hd : MemLp d p.dual.q (timeMeasure a b))
    (hs : ∀ᵐ t ∂timeMeasure a b,
      FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he (z t) = w.interior t)
    (hder : FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb he w d)
    (heq : ∀ᵐ t ∂timeMeasure a b, ∀ v : DirichletSpace hn p hD hDb, d t v +
      (∫ x in D, inner ℝ (A (x,t.val) (((z t).gradientLp : Space n → HilbertVec n) x +
        testSpatialGradient F (x,t.val))) ((v.gradientLp : Space n → HilbertVec n) x)) =
      -(∫ x in D, testTimeDerivative F (x,t.val) *
        ((FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) : Space n → ℝ) x)) :
    ∃ (U : Space n × ℝ → ℝ) (GU : Space n × ℝ → HilbertVec n),
      (∀ᵐ t ∂timeMeasure a b,
        (fun x => U (x,t.val) - F (x,t.val)) =ᵐ[spatialMeasure D] (w.interior t : Space n → ℝ) ∧
        (fun x => GU (x,t.val) - testSpatialGradient F (x,t.val)) =ᵐ[spatialMeasure D]
          ((z t).gradientLp : Space n → HilbertVec n)) ∧
      HasZeroLateralProfileOn p hD (Ioo a b) (fun y => U y - F y)
        (fun y => GU y - testSpatialGradient F y) ∧
      (∀ τ : ClosedTime a b, PParabolic.Coefficient.IsIdentifiedSlice (fun y => U y - F y) w τ) ∧
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a b) U GU := by
  classical
  obtain ⟨U₀, hU₀, hfit, hFs⟩ := hF
  let L : PParabolic.Existence.Replacement.SmoothLifting D a b := ⟨F, U₀, hU₀, hfit, hFs⟩
  obtain ⟨F₀, hF₀, hcF₀, hloc⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb L
  have hloc3 (t : ℝ) (ht : t ∈ Icc a b) : ∀ᵐ x ∂spatialMeasure D, F₀ (x,t) = F (x,t) ∧
      testSpatialGradient F₀ (x,t) = testSpatialGradient F (x,t) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hl : F₀ =ᶠ[𝓝 (x,t)] F := hloc (x,t) ⟨subset_closure hx, ht⟩
    refine ⟨hl.eq_of_nhds, ?_⟩
    unfold testSpatialGradient
    rw [hl.fderiv_eq]
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo a b))))
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  obtain ⟨P, g, hP, hg, hgder, hgval⟩ := stopped_lift_pivot hn p hD hDb he L
  obtain ⟨l, hlc, hlv, hlg⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth
      p hD hDb F₀ hF₀ hcF₀
  let S := DirichletSpace.toSobolevContinuousLinearMap (hn := hn) (p := p) (ho := hD) (hb := hDb)
  let s : Time a b → Sobolev p hD := fun t => l t.val + S (z t)
  have hsm : MemLp s p.q (timeMeasure a b) :=
    (FunctionSpaces.Internal.Evolution.memLp_time_restriction hlc p.q).add (S.comp_memLp' hz)
  obtain ⟨Uj, Gj, _, _, hrep, hmom⟩ :=
    FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives
      p hD a b s hsm.aestronglyMeasurable
  have hmem := (hmom p.q p.q_lt_top.ne hsm).2.2 rfl
  let u₁ : Space n × ℝ → ℝ := fun y => if h : y.2 ∈ Ioo a b then Uj (y.1, ⟨y.2, h⟩) else 0
  let G₁ : Space n × ℝ → HilbertVec n := fun y =>
    if h : y.2 ∈ Ioo a b then Gj (y.1, ⟨y.2, h⟩) else 0
  have hu₁ (x : Space n) (t : Time a b) : u₁ (x, t.val) = Uj (x, t) := dif_pos t.property
  have hG₁ (x : Space n) (t : Time a b) : G₁ (x, t.val) = Gj (x, t) := dif_pos t.property
  have hE : HasEnergyOn p D a b u₁ G₁ := by
    refine ⟨Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp
        (by simpa only [hu₁] using hmem.1),
      Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp
        (by simpa only [hG₁] using hmem.2.1), ?_⟩
    apply Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hrep] with t ht
    simpa only [hu₁, hG₁] using ht.2.2
  have hslice : ∀ᵐ t ∂timeMeasure a b,
      (fun x => u₁ (x,t.val)) =ᵐ[spatialMeasure D]
        (fun x => F (x,t.val) + (w.interior t : Space n → ℝ) x) ∧
      (fun x => G₁ (x,t.val)) =ᵐ[spatialMeasure D]
        (fun x => testSpatialGradient F (x,t.val) + ((z t).gradientLp : Space n → HilbertVec n) x) := by
    filter_upwards [hrep, hs] with t ht hst
    have hfst : (((s t).val.fst : Lp ℝ p.q (spatialMeasure D)) : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => (((l t.val).val.fst : Lp ℝ p.q (spatialMeasure D)) : Space n → ℝ) x +
          ((z t).scalarLp : Space n → ℝ) x :=
      Lp.coeFn_add _ _
    have hsnd : (((s t).val.snd : Lp (HilbertVec n) p.q (spatialMeasure D)) :
        Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        fun x => (((l t.val).val.snd : Lp (HilbertVec n) p.q (spatialMeasure D)) :
          Space n → HilbertVec n) x + ((z t).gradientLp : Space n → HilbertVec n) x :=
      Lp.coeFn_add _ _
    constructor
    · filter_upwards [ht.1, hfst, hlv t.val, hloc3 t.val (Ioo_subset_Icc_self t.property),
        DirichletSpace.toValueLp_ae he (z t)] with x h1 h2 h3 h4 h5
      rw [hu₁, ← h1, h2, h3, h4.1, ← h5, hst]
    · filter_upwards [ht.2.1, hsnd, hlg t.val, hloc3 t.val (Ioo_subset_Icc_self t.property)]
        with x h1 h2 h3 h4
      rw [hG₁, ← h1, h2, h3, Equation.Internal.Evolution.smooth_joint_section_gradient hF₀ t.val x,
        h4.2]
  let good : ClosedTime a b → Prop := fun τ =>
    (fun x => u₁ (x,τ.val) - F (x,τ.val)) =ᵐ[spatialMeasure D] (w τ : Space n → ℝ)
  let V : Space n × ℝ → ℝ := fun y =>
    if h : y.2 ∈ Icc a b then
      (if good ⟨y.2, h⟩ then u₁ y - F y else (w ⟨y.2, h⟩ : Space n → ℝ) y.1)
    else u₁ y - F y
  let U : Space n × ℝ → ℝ := fun y => F y + V y
  have hUF (y : Space n × ℝ) : U y - F y = V y := by
    simp only [U]
    ring
  have hVτ (τ : ClosedTime a b) (x : Space n) : V (x,τ.val) =
      if good τ then u₁ (x,τ.val) - F (x,τ.val) else (w τ : Space n → ℝ) x := dif_pos τ.property
  have hVslice (τ : ClosedTime a b) :
      (fun x => V (x,τ.val)) =ᵐ[spatialMeasure D] (w τ : Space n → ℝ) := by
    by_cases hτ : good τ
    · filter_upwards [hτ] with x hx
      rw [hVτ, if_pos hτ]
      exact hx
    · exact Eventually.of_forall fun x => by
        change V (x,τ.val) = (w τ : Space n → ℝ) x
        rw [hVτ, if_neg hτ]
  have hgood : ∀ᵐ t ∂timeMeasure a b, good (Time.toClosed t) := by
    filter_upwards [hslice] with t ht
    filter_upwards [ht.1] with x hx
    change u₁ (x,t.val) - F (x,t.val) = (w.interior t : Space n → ℝ) x
    rw [hx]
    ring
  have hgoodR : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ h : t ∈ Icc a b, good ⟨t, h⟩ :=
    Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp (hgood.mono fun t ht _ => ht)
  have hUu : U =ᵐ[cylinderMeasure D a b] u₁ := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hgoodR] with y hy
    change F y + V y = u₁ y
    by_cases hy2 : y.2 ∈ Icc a b
    · simp only [V, dif_pos hy2, if_pos (hy hy2)]
      ring
    · simp only [V, dif_neg hy2]
      ring
  have hEU : HasEnergyOn p D a b U G₁ :=
    Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae hE hUu.symm (EventuallyEq.refl _ _)
  refine ⟨U, G₁, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hslice] with t ht
    refine ⟨?_, ?_⟩
    · filter_upwards [hVslice (Time.toClosed t)] with x hx
      rw [hUF]
      exact hx
    · filter_upwards [ht.2] with x hx
      rw [hx]
      abel
  · let E := DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := hD) (hb := hDb)
    let zz : ℝ → SobolevZero p hD := fun t => if h : t ∈ Ioo a b then E (z ⟨t, h⟩) else 0
    have hzz (t : Time a b) : zz t.val = E (z t) := dif_pos t.property
    refine ⟨zz, ?_, ?_⟩
    · apply Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp
      have hfun : (fun t : Time a b => zz t.val) = fun t => E (z t) := funext hzz
      rw [hfun]
      exact E.toContinuousLinearMap.comp_memLp' hz
    · apply Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
      filter_upwards [hslice, hs] with t ht hst
      rw [hzz]
      constructor
      · change ((z t).scalarLp : Space n → ℝ) =ᵐ[spatialMeasure D]
          fun x => U (x,t.val) - F (x,t.val)
        filter_upwards [DirichletSpace.toValueLp_ae he (z t), hVslice (Time.toClosed t)]
          with x h5 hV
        rw [hUF, ← h5, hst]
        exact hV.symm
      · change ((z t).gradientLp : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
          fun x => G₁ (x,t.val) - testSpatialGradient F (x,t.val)
        filter_upwards [ht.2] with x hx
        rw [hx]
        abel
  · intro τ
    filter_upwards [hVslice τ] with x hx
    rw [hUF]
    exact hx
  · have hraw : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
        (spaceTimeCylinder D a b) U G₁ :=
      Wiener.LocalEnergy.Weak.HasEnergyOn.toRawOpen (h := hEU)
    refine (PParabolic.Coefficient.isWeakSolutionWith_iff_raw (ν := ν) (Λ := Λ)
      (hD.prod isOpen_Ioo)).2 ⟨hraw, MemLp.zero, fun φ => ?_⟩
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    change (∫ y, PParabolic.Coefficient.weakIntegrand A U G₁ φ.val y
      ∂volume.restrict (spaceTimeCylinder D a b)) = 0
    rw [← cylinder_measure_eq_restrict]
    have hcongr : (fun y => PParabolic.Coefficient.weakIntegrand A U G₁ φ.val y) =ᵐ[cylinderMeasure D a b]
        fun y => PParabolic.Coefficient.weakIntegrand A u₁ G₁ φ.val y := by
      filter_upwards [hUu] with y hy
      simp only [PParabolic.Coefficient.weakIntegrand, hy]
    rw [integral_congr_ae hcongr]
    obtain ⟨ψ, hψ, hscalar⟩ :=
      Wiener.Evolution.exists_dirichlet_profile_of_compact_joint_test hn p hD hDb a b φ
    have hscalarAE : ∀ᵐ t ∂timeMeasure a b,
        (ψ t).scalarLp =ᵐ[spatialMeasure D] fun x => φ.val (x,t.val) :=
      ae_of_all _ hscalar
    have hderW := hgder.add he hder hg hd
    have hrepW : ∀ᵐ t ∂timeMeasure a b,
        (fun x => u₁ (x,t.val)) =ᵐ[spatialMeasure D] ((P + w).interior t : Space n → ℝ) := by
      filter_upwards [hslice] with t ht
      filter_upwards [ht.1, hP (Time.toClosed t),
        Lp.coeFn_add (P (Time.toClosed t)) (w (Time.toClosed t))] with x h1 h2 h3
      rw [h1]
      change _ = ((P (Time.toClosed t) + w (Time.toClosed t) : ValueLp D) : Space n → ℝ) x
      rw [h3, Pi.add_apply, h2]
      rfl
    have hgd : MemLp (fun t => g t + d t) p.dual.q (timeMeasure a b) := by
      exact hg.add hd
    let φ' : Analysis.smoothTestSubmodule (D ×ˢ Ioo a b) := φ
    have htime : (∫ t, (g t + d t) (ψ t) ∂timeMeasure a b) =
        -(∫ y, u₁ y * testTimeDerivative φ.val y ∂cylinderMeasure D a b) :=
      Wiener.Evolution.HasDistributionalTimeDerivative.compact_joint_test_pairing
        (U := P + w) (d := fun t => g t + d t)
        hab hderW hgd u₁ hE.value_memLp hrepW φ' ψ hψ hscalarAE
    let f' : Space n × ℝ → ℝ := fun y =>
      inner ℝ (A y (G₁ y)) (testSpatialGradient φ.val y)
    have hf' : Integrable f' (cylinderMeasure D a b) :=
      integrable_flux_pair (ν := ν) (Λ := Λ) A hE.gradient_memLp
        (Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1
          φ.property.2.1 p.q _)
    have hmap : MeasurePreserving
        (Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := a) (T := b))
        (spaceTimeMeasure D a b) (cylinderMeasure D a b) :=
      ⟨(Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime a b).measurable,
        Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D a b⟩
    have hft : Integrable (fun y : Space n × Time a b => f' (y.1,y.2.val))
        (spaceTimeMeasure D a b) := (hmap.integrable_comp hf'.1).mpr hf'
    have hdψ : Integrable (fun t => (g t + d t) (ψ t)) (timeMeasure a b) :=
      FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hgd hψ
    have hpoint : ∀ᵐ t ∂timeMeasure a b,
        (g t + d t) (ψ t) + (∫ x, f' (x,t.val) ∂spatialMeasure D) = 0 := by
      filter_upwards [heq, hslice, hgval] with t ht hsl hgv
      have hgψ := Equation.Internal.Evolution.dirichlet_gradient_eq_joint_test φ.property.1
        φ.property.2.1 φ.property.2.2 t.val (ψ t) (hscalar t)
      have hsp : (∫ x in D, inner ℝ (A (x,t.val) (((z t).gradientLp : Space n → HilbertVec n) x +
          testSpatialGradient F (x,t.val))) (((ψ t).gradientLp : Space n → HilbertVec n) x)) =
          ∫ x, f' (x,t.val) ∂spatialMeasure D := by
        apply integral_congr_ae
        filter_upwards [hsl.2, hgψ] with x hx hψx
        simp only [f', hx, hψx, add_comm]
      have h1 := ht (ψ t)
      have h2 := hgv (ψ t)
      rw [show (g t + d t) (ψ t) = g t (ψ t) + d t (ψ t) from rfl]
      linarith only [h1, h2, hsp]
    have hfub : (∫ y, f' y ∂cylinderMeasure D a b) =
        ∫ t, ∫ x, f' (x,t.val) ∂spatialMeasure D ∂timeMeasure a b := by
      rw [← Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D a b f']
      simpa only [spaceTimeMeasure] using
        (integral_prod_symm (fun y : Space n × Time a b => f' (y.1,y.2.val)) hft)
    have hflux : (∫ t, (g t + d t) (ψ t) ∂timeMeasure a b) +
        (∫ y, f' y ∂cylinderMeasure D a b) = 0 := by
      rw [hfub, ← integral_add hdψ hft.integral_prod_right]
      exact (integral_congr_ae hpoint).trans (integral_zero _ _)
    have hHolder : Real.HolderConjugate p.val p.conjugate :=
      Real.HolderConjugate.conjExponent p.one_lt
    let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) := hHolder.ennrealOfReal
    let fT : Space n × ℝ → ℝ := fun y => -u₁ y * testTimeDerivative φ.val y
    have hfT : Integrable fT (cylinderMeasure D a b) :=
      (hE.value_memLp.neg).integrable_mul
        (Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1
          (ENNReal.ofReal p.conjugate) (cylinderMeasure D a b))
    have hminus : (∫ y, fT y ∂cylinderMeasure D a b) =
        -(∫ y, u₁ y * testTimeDerivative φ.val y ∂cylinderMeasure D a b) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [fT]
      ring
    calc
      (∫ y, PParabolic.Coefficient.weakIntegrand A u₁ G₁ φ.val y ∂cylinderMeasure D a b) =
          ∫ y, fT y + f' y ∂cylinderMeasure D a b := rfl
      _ = (∫ y, fT y ∂cylinderMeasure D a b) + (∫ y, f' y ∂cylinderMeasure D a b) :=
        integral_add hfT hf'
      _ = 0 := by rw [hminus, ← htime]; exact hflux

/-- The smooth lift and an arbitrary incoming increment have a unique lifted
solve, which is homogeneous on the slab with the lateral trace of the lift. -/
theorem _root_.PParabolic.Coefficient.Internal.stopped_dirichlet_energy_lift {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDL : Analysis.HasLipschitzBoundary D) (a b : ℝ) (hab : a < b) (F : Space n × ℝ → ℝ) (hF : ∃ U : Set (Space n × ℝ), IsOpen U ∧ (closure D ×ˢ Icc a b) ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U) (w₀ : ValueLp D) : let he := (IsWienerExponent.singular_threshold_and_energy hn p hp).2; ∃! w : HPath D a b, ∃ (prof : Time a b → DirichletSpace hn p hD hDb) (d : Time a b → DirichletDual hn p hD hDb), MemLp prof p.q (timeMeasure a b) ∧ MemLp d p.dual.q (timeMeasure a b) ∧ (∀ᵐ t ∂timeMeasure a b, FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he (prof t) = w.interior t) ∧ FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb he w d ∧ w (initialTime hab) = w₀ ∧ (∀ᵐ t ∂timeMeasure a b, ∀ v : DirichletSpace hn p hD hDb, d t v + (∫ x in D, inner ℝ (A (x,t.val) (((prof t).gradientLp : Space n → HilbertVec n) x + testSpatialGradient F (x,t.val))) ((v.gradientLp : Space n → HilbertVec n) x)) = -(∫ x in D, testTimeDerivative F (x,t.val) * ((FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) : Space n → ℝ) x)) ∧ ∃ (U : Space n × ℝ → ℝ) (GU : Space n × ℝ → HilbertVec n), (∀ᵐ t ∂timeMeasure a b, (fun x => U (x,t.val) - F (x,t.val)) =ᵐ[spatialMeasure D] (w.interior t : Space n → ℝ) ∧ (fun x => GU (x,t.val) - testSpatialGradient F (x,t.val)) =ᵐ[spatialMeasure D] ((prof t).gradientLp : Space n → HilbertVec n)) ∧ HasZeroLateralProfileOn p hD (Ioo a b) (fun z => U z - F z) (fun z => GU z - testSpatialGradient F z) ∧ (∀ τ : ClosedTime a b, IsIdentifiedSlice (fun z => U z - F z) w τ) ∧ PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a b) U GU := by
  intro he
  obtain ⟨prof, d, hz, hd, hH, heq, hbottom⟩ :=
    stopped_dirichlet_discrete_limit hn p hp ν Λ ν₁ A D hD hDb hDL a b hab F hF w₀
  obtain ⟨w, hs, hder, hw0⟩ := stopped_lift_path hn p hD hDb he hab w₀ hz hd hH hbottom
  obtain ⟨U, GU, hsl, hzero, hid, hsol⟩ := stopped_lift_weak_solution hn p (ν := ν) (Λ := Λ) A
    hD hDb he hab hF hz hd hs hder heq
  refine ⟨w, ⟨prof, d, hz, hd, hs, hder, hw0, heq, U, GU, hsl, hzero, hid, hsol⟩, ?_⟩
  rintro w' ⟨prof', d', hz', hd', hs', hder', hw0', heq', -⟩
  exact stopped_lift_unique hn p (ν := ν) (Λ := Λ) A hD hDb he hab hF hz' hz hd' hd hs' hs
    hder' hder (hw0'.trans hw0.symm) heq' heq

end LiftEnergy



section DirichletBoundary

open PParabolic.Equation.LocalEnergy.Weak (cylinderMeasure testSpatialGradient testTimeDerivative)
open PParabolic.Equation.Internal.LocalEnergy.Weak.Trace
open PParabolic.FunctionSpaces (DirichletSpace)


/-- Order against the constant paths gives the solution height from the data height. -/
private theorem stopped_dirichlet_height_cap {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a c)
    (M : ℝ) (hF : ∀ z ∈ closure D ×ˢ Icc a c, |F.toFun z| ≤ M)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G)
    (hzero : HasZeroLateralProfileOn p hD (Ioo a c)
      (u - F.toFun) (G - testSpatialGradient F.toFun))
    (P : HPath D a c)
    (hP : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (u - F.toFun) P t)
    (hPa : P (initialTime hac) = 0) :
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a c), |u z| ≤ M := by
  have hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (spaceTimeCylinder D a c) 0 0 := by
    refine ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, ?_⟩
    intro E _ _ s t _ _
    exact ⟨MemLp.zero, MemLp.zero, Eventually.of_forall fun _ =>
      Equation.Internal.LocalEnergy.Weak.weakGradient_const E 0⟩
  have hsol : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) 0 0 := by
    refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) (hD.prod isOpen_Ioo) hraw MemLp.zero, ?_⟩
    intro φ
    have hflux : weakIntegrand A 0 0 φ =ᵐ[volume.restrict (spaceTimeCylinder D a c)] 0 := by
      filter_upwards [ae_mono Measure.restrict_le_self (ae_flux_zero p (ν := ν) (Λ := Λ) A)]
        with z hz
      simp [weakIntegrand, hz]
    rw [integral_congr_ae hflux]
    simp
  let K (k : ℝ) : PParabolic.Existence.Replacement.SmoothLifting D a c :=
    ⟨fun _ => k, univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hK (k : ℝ) : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c)
      (K k).toFun 0 := by
    simpa [K] using hsol.add_const k
  have hzK (k : ℝ) : HasZeroLateralProfileOn p hD (Ioo a c)
      ((K k).toFun - (K k).toFun) (0 - testSpatialGradient (K k).toFun) := by
    have hg : testSpatialGradient (K k).toFun = 0 := by
      funext z
      apply PiLp.ext
      intro i
      simp [K, testSpatialGradient, HilbertVec.ofVec]
    rw [sub_self, hg, sub_zero]
    refine ⟨0, MemLp.zero, Eventually.of_forall fun t => ?_⟩
    exact ⟨Lp.coeFn_zero ℝ p.q (spatialMeasure D), Lp.coeFn_zero (HilbertVec n) p.q (spatialMeasure D)⟩
  have hsK (k : ℝ) (t : ClosedTime a c) :
      PParabolic.Coefficient.IsIdentifiedSlice ((K k).toFun - (K k).toFun) (0 : HPath D a c) t := by
    rw [sub_self]
    exact (Lp.coeFn_zero ℝ 2 (spatialMeasure D)).symm
  have hupper := stopped_dirichlet_order hn p hp (ν := ν) (Λ := Λ) A hD hDb hac F (K M)
    (fun z hz => (abs_le.mp (hF z hz)).2) hu (hK M) hzero (hzK M) P 0 hP (hsK M) hPa rfl
  have hlower := stopped_dirichlet_order hn p hp (ν := ν) (Λ := Λ) A hD hDb hac (K (-M)) F
    (fun z hz => (abs_le.mp (hF z hz)).1) (hK (-M)) hu (hzK (-M)) hzero 0 P (hsK (-M)) hP rfl hPa
  filter_upwards [hlower, hupper] with z h₁ h₂
  exact abs_le.mpr ⟨h₁, h₂⟩

/-- The enlarged-cylinder solutions attain the lateral data with a common local radius. -/
theorem _root_.PParabolic.Coefficient.Internal.stopped_dirichlet_lateral_control {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDL : Analysis.HasLipschitzBoundary D) (a b : ℝ) (hab : a < b) (b' : ℝ) (hb' : b < b') (F u : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n) (P : ℕ → HPath D a b') (hF : ∀ j, ∃ U : Set (Space n × ℝ), IsOpen U ∧ (closure D ×ˢ Icc a b') ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (F j) U) (hbound : ∃ M : ℝ, ∀ j, ∀ z ∈ (closure D ×ˢ Icc a b'), |F j z| ≤ M) (hmod : ∀ (ε : ℝ), 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ j z z', z ∈ (closure D ×ˢ Icc a b') → z' ∈ (closure D ×ˢ Icc a b') → dist z z' < r → |F j z - F j z'| ≤ ε) (henergy : ∀ j, PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a b') (u j) (G j) ∧ HasZeroLateralProfileOn p hD (Ioo a b') (u j - F j) (G j - testSpatialGradient (F j)) ∧ (∀ τ : ClosedTime a b', IsIdentifiedSlice (u j - F j) (P j) τ) ∧ (P j) (initialTime (hab.trans hb')) = 0) : ∃ v : ℕ → Space n × ℝ → ℝ, (∀ j, v j =ᵐ[(volume.restrict (spaceTimeCylinder D a b'))] u j) ∧ (∀ j, ContinuousOn (v j) (D ×ˢ Ioo a b')) ∧ ∀ ζ ∈ (frontier D ×ˢ Ioo a b'), ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ j z, z ∈ (closure D ×ˢ Icc a b') → dist z ζ < r → |v j z - F j ζ| ≤ ε := by
  classical
  have hac := hab.trans hb'
  let Q := spaceTimeCylinder D a b'
  let C := closure D ×ˢ Icc a b'
  let S := frontier D ×ˢ Ioo a b'
  choose U hU hfit hsmooth using hF
  let L (j : ℕ) : PParabolic.Existence.Replacement.SmoothLifting D a b' :=
    ⟨F j, U j, hU j, hfit j, hsmooth j⟩
  obtain ⟨M, hM⟩ := hbound
  have hsingle (j : ℕ) :
      ∃ w : Space n × ℝ → ℝ, w =ᵐ[volume.restrict Q] u j ∧ ContinuousOn w Q ∧
        ∀ ζ ∈ S, Tendsto w (𝓝[Q] ζ) (𝓝 (F j ζ)) := by
    obtain ⟨hu, hz, hs, ha⟩ := henergy j
    have hcap := stopped_dirichlet_height_cap hn p hp (ν := ν) (Λ := Λ) A hD hDb hac
      (L j) M (hM j) hu hz (P j) hs ha
    exact structural_lipschitz_lateral_continuity hn p hp ν Λ A D hD hDb hDL a b' hac
      (F j) (u j) (G j) (P j) ⟨U j, hU j, hfit j, hsmooth j⟩ M hcap hu hz hs
  choose w hwu hw hlat using hsingle
  have hS : S ⊆ C := prod_mono frontier_subset_closure Ioo_subset_Icc_self
  refine stopped_dirichlet_control_of_individual hn p hp (ν := ν) (Λ := Λ) A hD hDb hac
    S hS L u w G P M hM hmod henergy hw hwu ?_
  intro j ζ hζ ε hε
  obtain ⟨r, hr, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hlat j ζ hζ) ε hε
  refine ⟨r, hr, ?_⟩
  have hrw := (hwu j).filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl :
    volume.restrict (Q ∩ Metric.ball ζ r) ≤ volume.restrict Q))
  filter_upwards [hrw, ae_restrict_mem ((hD.prod isOpen_Ioo).measurableSet.inter
    Metric.isOpen_ball.measurableSet)] with z hz hmem
  rw [← hz, ← Real.dist_eq]
  exact (hclose hmem.1 hmem.2).le


/-- A superlinear moment bound for all nonnegative levels gives extinction of
the upper tail when the total measure is sufficiently small. -/
private theorem stopped_initial_small_measure {X : Type*} [MeasurableSpace X]
    (q α K ε : ℝ) (hq : 0 < q) (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ), Measurable f →
      μ.real univ ≤ δ →
      (∀ k ≥ 0, (∫⁻ z, ‖max (f z - k) 0‖ₑ ^ q ∂μ) ≤
        ENNReal.ofReal K * (μ {z | k < f z}) ^ (1 + α)) →
      ∀ᵐ z ∂μ, f z ≤ ε := by
  let B : ℝ := 2 ^ q
  let K' : ℝ := K * (2 / ε) ^ q
  have hB : 1 < B := Real.one_lt_rpow (by norm_num) hq
  have hK' : 0 < K' := mul_pos hK (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨δ, hδ, hsmall⟩ :=
    PParabolic.Coefficient.Propagation.exists_small_clock (γ := 1 + α) hK' hB hα
  refine ⟨δ, hδ, fun μ _ f hf hseed hmom => ?_⟩
  let k (i : ℕ) := ε - ε * (1 / 2 : ℝ) ^ i
  let E (i : ℕ) := {z | k i < f z}
  let Y (i : ℕ) := μ.real (E i)
  have hk (i : ℕ) : 0 ≤ k i := by
    apply sub_nonneg.mpr
    exact mul_le_of_le_one_right hε.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hkε (i : ℕ) : k i ≤ ε := sub_le_self _ (by positivity)
  have hgap (i : ℕ) : k (i + 1) - k i = (ε / 2) * (1 / 2 : ℝ) ^ i := by
    simp only [k, pow_succ]
    ring
  have hstep (i : ℕ) : Y (i + 1) ≤ K' * B ^ i * (Y i) ^ (1 + α) := by
    let d := k (i + 1) - k i
    have hd : 0 < d := by dsimp [d]; rw [hgap]; positivity
    have hE (i : ℕ) : MeasurableSet (E i) := measurableSet_lt measurable_const hf
    have hmoment := hmom (k i) (hk i)
    have hμ : ENNReal.ofReal (d ^ q) * μ (E (i + 1)) ≤
        ENNReal.ofReal K * (μ (E i)) ^ (1 + α) := by
      refine le_trans ?_ hmoment
      rw [← lintegral_indicator_const (hE (i + 1))]
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ E (i + 1)
      · rw [indicator_of_mem hz, ← ENNReal.ofReal_rpow_of_pos hd]
        have hz' : k (i + 1) < f z := hz
        have hle : d ≤ max (f z - k i) 0 :=
          (sub_le_sub_right hz'.le (k i)).trans (le_max_left _ _)
        have h := ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal hle) hq.le
        simpa only [Real.enorm_eq_ofReal (show 0 ≤ max (f z - k i) 0 from le_max_right _ _)] using h
      · rw [indicator_of_notMem hz]
        exact bot_le
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ 1 + α) (measure_ne_top μ _))) hμ
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hd.le _),
      ENNReal.toReal_ofReal hK.le, ← ENNReal.toReal_rpow] at hreal
    have hp : 0 < d ^ q := Real.rpow_pos_of_pos hd q
    suffices h : Y (i + 1) * d ^ q ≤ (K' * B ^ i * Y i ^ (1 + α)) * d ^ q from
      le_of_mul_le_mul_right h hp
    have hinv : (d ^ q)⁻¹ = (2 / ε) ^ q * B ^ i := by
      change (d ^ q)⁻¹ = (2 / ε) ^ q * ((2 : ℝ) ^ q) ^ i
      have hinv' : d⁻¹ = (2 / ε) * (2 : ℝ) ^ i := by
        dsimp only [d]
        rw [hgap, mul_inv, ← inv_pow]
        norm_num [div_eq_mul_inv, mul_comm]
      rw [← Real.inv_rpow hd.le, hinv', Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm (i : ℝ) q]
    calc
      Y (i + 1) * d ^ q ≤ K * Y i ^ (1 + α) := by
        simpa only [Y, Measure.real, mul_comm (d ^ q)] using hreal
      _ = K' * B ^ i * Y i ^ (1 + α) * d ^ q := by
        rw [show K' * B ^ i = K * (d ^ q)⁻¹ by rw [hinv]; unfold K'; ring]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hd q)]
  let Z (i : ℕ) := Y i / δ
  have hZ (i : ℕ) : 0 ≤ Z i := div_nonneg ENNReal.toReal_nonneg hδ.le
  have hZ₀ : Z 0 ≤ 1 := (div_le_one hδ).2
    ((measureReal_mono (subset_univ (E 0))).trans hseed)
  have hscale (i : ℕ) : δ * Z i = Y i := mul_div_cancel₀ _ hδ.ne'
  have hnorm (i : ℕ) : Z (i + 1) ≤ (K' * δ ^ α) * B ^ i * Z i ^ (1 + α) := by
    change Y (i + 1) / δ ≤ _
    apply (div_le_iff₀ hδ).mpr
    calc
      _ ≤ K' * B ^ i * (Y i) ^ (1 + α) := hstep i
      _ = _ := by
        rw [← hscale i, Real.mul_rpow hδ.le (hZ i), Real.rpow_add hδ, Real.rpow_one]
        ring
  have hzlim := PParabolic.Coefficient.Propagation.tendsto_zero_of_power_recurrence hB
    (by linarith only [hα] : 1 < 1 + α) Z hZ hZ₀ (hsmall δ hδ.le le_rfl) hnorm
  have hylim : Tendsto Y atTop (𝓝 0) := by
    simpa only [hscale, mul_zero] using hzlim.const_mul δ
  have hzero : μ.real {z | ε < f z} = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hylim fun i =>
      measureReal_mono (fun z hz => (hkε i).trans_lt hz)) ENNReal.toReal_nonneg
  exact ae_iff.mpr (by simpa only [not_le, Measure.real,
    ENNReal.toReal_eq_zero_iff, measure_ne_top, or_false] using hzero)


/-- Integrating a positive moment of a zero extension recovers the original moment. -/
private theorem stopped_indicator_moment {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) {S T : Set X} (hS : MeasurableSet S) (hST : S ⊆ T)
    (f : X → E) {r : ℝ} (hr : 0 < r) :
    (∫⁻ x in T, ‖S.indicator f x‖ₑ ^ r ∂μ) = ∫⁻ x in S, ‖f x‖ₑ ^ r ∂μ := by
  have heq : (fun x => ‖S.indicator f x‖ₑ ^ r) =
      S.indicator (fun x => ‖f x‖ₑ ^ r) := by
    funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, ENNReal.zero_rpow_of_pos hr]
  rw [heq, lintegral_indicator hS, Measure.restrict_restrict_of_subset hST]

/-- Zero extension into an enclosing cube transfers the parabolic Sobolev
estimate to the actual Dirichlet base. -/
private theorem stopped_slab_sobolev {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    ∃ C > 0, ∀ {a s : ℝ}, a < s →
    ∀ (v : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n),
      AEStronglyMeasurable v (cylinderMeasure D a s) → MemLp J p.q (cylinderMeasure D a s) →
      (∀ᵐ t ∂volume.restrict (Ioo a s), ∃ w : FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)) =ᵐ[spatialMeasure D] w.toFun ∧
        (fun x => J (x,t)) =ᵐ[spatialMeasure D] fun x => HilbertVec.ofVec (w.grad x)) →
      ∀ S : ℝ≥0∞, S ≠ ⊤ →
      (∀ᵐ t ∂volume.restrict (Ioo a s), (∫⁻ x, ‖v (x,t)‖ₑ ^ (2 : ℝ) ∂spatialMeasure D) ≤ S) →
      (∫⁻ z, ‖v z‖ₑ ^ (p.val * ((n : ℝ) + 2) / n) ∂cylinderMeasure D a s) ≤
        ENNReal.ofReal C * S ^ (p.val / n) *
          (∫⁻ z, ‖J z‖ₑ ^ p.val ∂cylinderMeasure D a s) := by
  obtain ⟨C, hC, hSob⟩ :=
    Regularity.Internal.Resolutivity.Regularity.exists_dr2_parabolic_sobolev n hn p
  obtain ⟨R, hR, hball⟩ := hDb.subset_ball_lt 0 (0 : Space n)
  let K : Set (Space n) := {x | ∀ i, |x i - (0 : Space n) i| < R}
  have hDK : D ⊆ K := by
    intro x hx i
    have hh := hball hx
    rw [Metric.mem_ball, dist_eq_norm] at hh
    exact (norm_le_pi_norm (x - 0) i).trans_lt hh
  refine ⟨C, hC, fun {a s} has v J hv hJ hrep S hS hsq => ?_⟩
  let μt := volume.restrict (Ioo a s)
  let U := spaceTimeCylinder D a s
  let V := spaceTimeCylinder K a s
  let vK := U.indicator v
  let JK := U.indicator J
  have hU : MeasurableSet U := hD.measurableSet.prod measurableSet_Ioo
  have hUV : U ⊆ V := prod_mono hDK subset_rfl
  have hrestrict : (cylinderMeasure K a s).restrict U = cylinderMeasure D a s := by
    rw [cylinder_measure_eq_restrict, cylinder_measure_eq_restrict, Measure.restrict_restrict_of_subset hUV]
  have hvK : AEStronglyMeasurable vK (cylinderMeasure K a s) :=
    (aestronglyMeasurable_indicator_iff hU).mpr (hrestrict.symm ▸ hv)
  have hJK : MemLp JK p.q (cylinderMeasure K a s) :=
    (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr (hrestrict.symm ▸ hJ)
  have ht : ∀ᵐ t ∂μt, t ∈ Ioo a s := ae_restrict_mem measurableSet_Ioo
  have hsV : ∀ᵐ t ∂μt, (∫⁻ x, ‖vK (x,t)‖ₑ ^ (2 : ℝ) ∂spatialMeasure K) ≤ S := by
    filter_upwards [ht, hsq] with t ht hs
    have heq : (fun x => vK (x,t)) = D.indicator (fun x => v (x,t)) := by
      funext x
      by_cases hx : x ∈ D
      · simp only [vK, indicator_of_mem hx, indicator_of_mem (show (x,t) ∈ U from ⟨hx, ht⟩)]
      · simp only [vK, indicator_of_notMem hx, indicator_of_notMem (show (x,t) ∉ U from fun h => hx h.1)]
    simp only [congrFun heq, spatialMeasure]
    rwa [stopped_indicator_moment volume hD.measurableSet hDK _ (by norm_num : (0 : ℝ) < 2)]
  have hsSup : essSup (fun t => ∫⁻ x, ‖vK (x,t)‖ₑ ^ (2 : ℝ) ∂spatialMeasure K) μt ≤ S :=
    essSup_le_of_ae_le S hsV
  have hrepK : ∀ᵐ t ∂μt, ∃ w : FunctionSpaces.W10pFunction K p.q,
      (fun x => vK (x,t)) =ᵐ[spatialMeasure K] w.toFun ∧
      (fun x => JK (x,t)) =ᵐ[spatialMeasure K] (fun x => HilbertVec.ofVec (w.grad x)) ∧
      MemLp (fun x => vK (x,t)) 2 (spatialMeasure K) := by
    filter_upwards [ht, hrep, hvK.prodMk_right, hsV] with t ht hw hvm hs
    obtain ⟨w, hwv, hwJ⟩ := hw
    let wK := DirichletSpace.zeroExtensionWitness (hoU := hD) hDK w
    refine ⟨wK, ?_, ?_, (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ?_⟩
    · filter_upwards [DirichletSpace.zeroExtension_indicator_ae (D := K) (hoU := hD) hwv]
        with x hx
      by_cases hxD : x ∈ D
      · simpa only [vK, wK, DirichletSpace.zeroExtensionWitness, indicator_of_mem hxD,
          indicator_of_mem (show (x,t) ∈ U from ⟨hxD, ht⟩)] using hx
      · simp [vK, wK, DirichletSpace.zeroExtensionWitness, hxD,
          show (x,t) ∉ U from fun hz => hxD hz.1]
    · filter_upwards [DirichletSpace.zeroExtension_indicator_ae (D := K) (hoU := hD) hwJ]
        with x hx
      by_cases hxD : x ∈ D
      · simpa only [JK, wK, DirichletSpace.zeroExtensionWitness, indicator_of_mem hxD,
          indicator_of_mem (show (x,t) ∈ U from ⟨hxD, ht⟩)] using hx
      · simp only [JK, wK, DirichletSpace.zeroExtensionWitness, indicator_of_notMem hxD,
          indicator_of_notMem (show (x,t) ∉ U from fun hz => hxD hz.1)]
        exact (map_zero (HilbertVec.ofVecL n)).symm
    · apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hvm).mpr
      simpa only [ENNReal.toReal_ofNat] using hs.trans_lt hS.lt_top
  have H := hSob 0 R hR a s has vK JK hvK hJK hrepK (ne_top_of_le_ne_top hS hsSup)
  have H' := H.trans (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hsSup
    (div_nonneg p.pos.le (Nat.cast_nonneg n)))) le_rfl)
  change (∫⁻ z, ‖vK z‖ₑ ^ (p.val * ((n : ℝ) + 2) / n) ∂cylinderMeasure K a s) ≤
    ENNReal.ofReal C * S ^ (p.val / n) * (∫⁻ z, ‖JK z‖ₑ ^ p.val ∂cylinderMeasure K a s) at H'
  rw [cylinder_measure_eq_restrict] at H'
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [stopped_indicator_moment volume hU hUV v (div_pos (mul_pos p.pos (by positivity)) hnr),
    stopped_indicator_moment volume hU hUV J p.pos] at H'
  simpa only [cylinder_measure_eq_restrict] using H'


/-- The closed energy identity gives the squared-value and gradient budgets on
each short slab, in terms of its active-set measure. -/
private theorem stopped_initial_level_budgets {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    (P : HPath D a c) (κ : ValueLp D) (k : ℝ)
    (hκ : (κ : Space n → ℝ) =ᵐ[spatialMeasure D] fun _ => k)
    (f : Space n × ℝ → ℝ) (hf : Measurable f)
    (hP : ∀ᵐ t ∂volume.restrict (Ioo a c), ∀ ht : t ∈ Ioo a c,
      (fun x => f (x,t)) =ᵐ[spatialMeasure D] P.interior ⟨t, ht⟩)
    (J : Space n × ℝ → HilbertVec n) (hJ : MemLp J p.q (cylinderMeasure D a c))
    (d : Time a c → ℝ) (hd : Integrable d (timeMeasure a c))
    (γ C : ℝ) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hineq : ∀ᵐ t ∂timeMeasure a c,
      d t + γ * (∫ x, ‖J (x,t.val)‖ ^ p.val ∂spatialMeasure D) ≤
        C * (spatialMeasure D).real {x | k < f (x,t.val)})
    (henergy : ∀ t : ClosedTime a c, PParabolic.Analysis.Internal.Analysis.positivePartEnergy (P t) κ =
      ∫ τ, d τ ∂timeSliceMeasure (initialTime hac) t)
    {s : ℝ} (has : a < s) (hsc : s ≤ c) :
    let Y := cylinderMeasure D a s {z | k < f z}
    (∀ᵐ t ∂volume.restrict (Ioo a s),
      (∫⁻ x, ‖max (f (x,t) - k) 0‖ₑ ^ (2 : ℝ) ∂spatialMeasure D) ≤ ENNReal.ofReal (2*C) * Y) ∧
    (∫⁻ z, ‖J z‖ₑ ^ p.val ∂cylinderMeasure D a s) ≤ ENNReal.ofReal (C / γ) * Y := by
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo a c)
  let A := {z | k < f z}
  let g (z : Space n × ℝ) := ‖J z‖ ^ p.val
  let m (t : ℝ) := μx.real {x | k < f (x,t)}
  let j (t : ℝ) := ∫ x, g (x,t) ∂μx
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a c) := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  let : IsFiniteMeasure (volume.restrict (Ioo a s)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a s) :=
    inferInstanceAs (IsFiniteMeasure (μx.prod (volume.restrict (Ioo a s))))
  have hA : MeasurableSet A := measurableSet_lt measurable_const hf
  have hg : Integrable g (cylinderMeasure D a c) := by
    simpa only [p.q_toReal] using hJ.integrable_norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hj : Integrable j μt := hg.integral_prod_right
  have hmi : ∀ t, m t = ∫ x, A.indicator (fun _ => (1 : ℝ)) (x,t) ∂μx := by
    intro t
    let S := (fun x : Space n => (x,t)) ⁻¹' A
    have hs : MeasurableSet S := hA.preimage (measurable_id.prodMk measurable_const)
    have hcomp (x : Space n) : A.indicator (fun _ => (1 : ℝ)) (x,t) = S.indicator (fun _ => 1) x :=
      (Set.indicator_comp_right (s := A) (g := fun _ => (1 : ℝ)) (f := fun x => (x,t)) (x := x)).symm
    simp_rw [hcomp]
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hiA : Integrable (A.indicator (fun _ => (1 : ℝ))) (cylinderMeasure D a c) :=
    (integrable_const 1).indicator hA
  have hm : Integrable m μt := hiA.integral_prod_right.congr (Eventually.of_forall fun t => (hmi t).symm)
  have heval (t : ClosedTime a c) :
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (P t) κ +
        γ * (∫ z, g z ∂cylinderMeasure D a t.val) ≤
      C * (cylinderMeasure D a t.val).real A := by
    let μ := timeSliceMeasure (initialTime hac) t
    have hcomp (v : ℝ → ℝ) (hv : Integrable v μt) :
        Integrable (fun τ : Time a c => v τ.val) (timeMeasure a c) :=
      memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
        (memLp_one_iff_integrable.mpr hv))
    have hjc := (hcomp j hj).mono_measure
      (show μ ≤ timeMeasure a c from Measure.restrict_le_self)
    have hmc := (hcomp m hm).mono_measure
      (show μ ≤ timeMeasure a c from Measure.restrict_le_self)
    have hder := hd.mono_measure (show μ ≤ timeMeasure a c from Measure.restrict_le_self)
    have hini := integral_mono_ae (hder.add (hjc.const_mul γ)) (hmc.const_mul C)
      (ae_mono (show μ ≤ timeMeasure a c from Measure.restrict_le_self) hineq)
    change (∫ τ, d τ + γ * j τ.val ∂μ) ≤ ∫ τ, C * m τ.val ∂μ at hini
    rw [integral_add hder (hjc.const_mul γ), integral_const_mul, integral_const_mul, ← henergy t] at hini
    have htrans (v : ℝ → ℝ) : (∫ τ, v τ.val ∂μ) = ∫ τ in Ioo a t.val, v τ := by
      rw [FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp _ _ t.property.1]
      change (∫ τ in a..t.val, v τ) = _
      rw [intervalIntegral.integral_of_le t.property.1]
      apply setIntegral_congr_set
      exact Ioo_ae_eq_Ioc.symm
    rw [htrans j, htrans m] at hini
    have hle : cylinderMeasure D a t.val ≤ cylinderMeasure D a c :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right t.property.2) le_rfl)
    rw [← integral_prod_symm _ (hg.mono_measure hle)] at hini
    have hmv : (∫ τ in Ioo a t.val, m τ) = (cylinderMeasure D a t.val).real A := by
      simp only [hmi]
      rw [← integral_prod_symm _ (hiA.mono_measure hle),
        integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
      rfl
    rwa [hmv] at hini
  let Y := cylinderMeasure D a s A
  have hY : Y ≠ ⊤ := measure_ne_top _ _
  have hshort : cylinderMeasure D a s ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hsc) le_rfl)
  have hge (z : Space n × ℝ) : 0 ≤ g z := Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hsc) le_rfl) hP,
      ae_restrict_mem (measurableSet_Ioo (a := a) (b := s))] with t hp ht
    let T : Time a c := ⟨t, ht.1, ht.2.trans_le hsc⟩
    let t' := Time.toClosed T
    have hmon : cylinderMeasure D a t ≤ cylinderMeasure D a s :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl)
    have henergy_le : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (P t') κ ≤ C * Y.toReal := by
      have hh := heval t'
      exact (le_add_of_nonneg_right (mul_nonneg hγ.le
        (integral_nonneg hge))).trans (hh.trans (mul_le_mul_of_nonneg_left
          (ENNReal.toReal_mono hY (hmon A)) hC))
    have hrep : (fun x => f (x,t) - k) =ᵐ[μx] ⇑((P t') - κ) := by
      filter_upwards [hp T.property, hκ, Lp.coeFn_sub (P t') κ] with x hx hK hsub
      change f (x,t) = P t' x at hx
      rw [hsub, Pi.sub_apply, hx, hK]
    have hpos : (fun x => max (f (x,t) - k) 0) =ᵐ[μx] ⇑(Lp.posPart ((P t') - κ)) := by
      filter_upwards [hrep, Lp.coeFn_posPart ((P t') - κ)] with x hx hp
      rw [hp, ← hx]
    have hsq : Integrable (fun x => max (f (x,t) - k) 0 ^ (2 : ℕ)) μx := by
      have hsqLp := ((memLp_congr_ae hpos).mpr (Lp.memLp _)).integrable_norm_rpow
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      refine hsqLp.congr (Eventually.of_forall fun x => ?_)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (le_max_right _ _)]
    have hsq_eq : (∫ x, max (f (x,t) - k) 0 ^ (2 : ℕ) ∂μx) =
        2 * PParabolic.Analysis.Internal.Analysis.positivePartEnergy (P t') κ := by
      rw [PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_integral, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hpos] with x hx
      change max (f (x,t) - k) 0 = _ at hx
      rw [hx]
      ring
    change (∫⁻ x, ‖max (f (x,t) - k) 0‖ₑ ^ (2 : ℝ) ∂μx) ≤ ENNReal.ofReal (2*C) * Y
    simp_rw [Real.enorm_eq_ofReal (le_max_right _ _), ENNReal.rpow_ofNat,
      ← ENNReal.ofReal_pow (le_max_right _ _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ => sq_nonneg _), hsq_eq,
      ← ENNReal.ofReal_toReal hY, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [henergy_le])
  · have hh := heval (⟨s, has.le, hsc⟩ : ClosedTime a c)
    have hgrad : (∫ z, g z ∂cylinderMeasure D a s) ≤ (C/γ) * Y.toReal := by
      calc
        _ ≤ (C * Y.toReal) / γ := (le_div_iff₀ hγ).mpr (by
          rw [mul_comm]
          exact (le_add_of_nonneg_left
            (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _)).trans hh)
        _ = _ := by ring
    change (∫⁻ z, ‖J z‖ₑ ^ p.val ∂cylinderMeasure D a s) ≤ ENNReal.ofReal (C / γ) * Y
    have heq (z : Space n × ℝ) : ‖J z‖ₑ ^ p.val = ENNReal.ofReal (g z) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
    simp_rw [heq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hg.mono_measure hshort) (Eventually.of_forall hge),
      ← ENNReal.ofReal_toReal hY, ← ENNReal.ofReal_mul (div_nonneg hC hγ.le)]
    exact ENNReal.ofReal_le_ofReal hgrad


/-- For one smooth datum the positive increment is uniformly small on an
initial slab. Its length may depend on the derivatives of this datum. -/
private theorem stopped_dirichlet_initial_upper {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDL : Analysis.HasLipschitzBoundary D) {a c : ℝ} (hac : a < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G)
    (hzero : HasZeroLateralProfileOn p hD (Ioo a c)
      (u - F.toFun) (G - testSpatialGradient F.toFun))
    (P : HPath D a c)
    (hP : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (u - F.toFun) P t)
    (hPa : P (initialTime hac) = 0)
    (M : ℝ) (hM : 0 ≤ M) (hval : ∀ᵐ z ∂cylinderMeasure D a c, u z - F.toFun z ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s ∈ Ioc a c, ∀ᵐ z ∂cylinderMeasure D a s, u z - F.toFun z ≤ ε := by
  let μx := spatialMeasure D
  let μ := cylinderMeasure D a c
  let K := closure D ×ˢ Icc a c
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod (volume.restrict (Ioo a c))))
  obtain ⟨F₀, hF₀, hcF₀, hloc⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  have hK : IsCompact K := hDb.isCompact_closure.prod isCompact_Icc
  have hgrad : Continuous (testSpatialGradient F₀) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hF₀.of_le (by simp))
  have htime : Continuous (testTimeDerivative F₀) :=
    (hF₀.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hgrad.continuousOn
  obtain ⟨T, hT⟩ := hK.exists_bound_of_continuousOn htime.continuousOn
  have hmem : ∀ᵐ z ∂μ, z ∈ K := by
    change ∀ᵐ z ∂cylinderMeasure D a c, z ∈ K
    rw [cylinder_measure_eq_restrict]
    exact (ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet).mono fun _ hz =>
      ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩
  have heq : ∀ᵐ z ∂μ, F₀ z = F.toFun z ∧ testSpatialGradient F₀ z = testSpatialGradient F.toFun z ∧
      testTimeDerivative F₀ z = testTimeDerivative F.toFun z := by
    filter_upwards [hmem] with z hz
    refine ⟨(hloc z hz).eq_of_nhds, ?_⟩
    unfold testSpatialGradient testTimeDerivative
    rw [(hloc z hz).fderiv_eq]
    exact ⟨rfl, rfl⟩
  have hL' : ∀ᵐ z ∂μ, ‖testSpatialGradient F.toFun z‖ ≤ max L 0 := by
    filter_upwards [heq, hmem] with z he hz
    rw [← he.2.1]
    exact (hL z hz).trans (le_max_left _ _)
  have hT' : ∀ᵐ z ∂μ, |testTimeDerivative F.toFun z| ≤ max T 0 := by
    filter_upwards [heq, hmem] with z he hz
    rw [← he.2.2, ← Real.norm_eq_abs]
    exact (hT z hz).trans (le_max_left _ _)
  have htMem : MemLp (testTimeDerivative F.toFun) p.dual.q μ :=
    (Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hF₀ hcF₀ _ _).ae_eq
      (heq.mono fun _ he => he.2.2)
  obtain ⟨γ, C, hγ, hC, hlevel⟩ :=
    stopped_dirichlet_increment_level_estimate hn p hp (ν := ν) (Λ := Λ) A hD hDb hDL hac
      F hu hzero P hP hPa (max L 0) (max T 0) M (le_max_right _ _) (le_max_right _ _) hM
      hL' htMem hT' hval
  obtain ⟨hE, _⟩ := stopped_dirichlet_path_binding hn p hp (ν := ν) (Λ := Λ) A hD hDb hac
    ⟨F.neighborhood, F.isOpen, F.contains, F.smooth⟩ hu hzero P hP
  have hG₀ : MemLp (testSpatialGradient F.toFun) p.q μ :=
    (Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hF₀ hcF₀ _ _).ae_eq
      (heq.mono fun _ he => he.2.1)
  have hdiff : AEStronglyMeasurable (u - F.toFun) μ := hE.value_memLp.aestronglyMeasurable.sub
    (hF₀.continuous.aestronglyMeasurable.congr (heq.mono fun _ he => he.1))
  let f := hdiff.mk (u - F.toFun)
  have hf : Measurable f := hdiff.stronglyMeasurable_mk.measurable
  have hfu : u - F.toFun =ᵐ[μ] f := hdiff.ae_eq_mk
  have hfsec := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hfu)
  have hPf : ∀ᵐ t ∂volume.restrict (Ioo a c), ∀ ht : t ∈ Ioo a c,
      (fun x => f (x,t)) =ᵐ[μx] P.interior ⟨t, ht⟩ := by
    filter_upwards [FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hfu] with t ht ht'
    filter_upwards [ht, hP (Time.toClosed ⟨t, ht'⟩)] with x he hp
    exact he.symm.trans hp
  obtain ⟨CS, hCS, hSob⟩ := stopped_slab_sobolev (by omega : 1 ≤ n) p hD hDb
  let q := p.val * ((n : ℝ) + 2) / n
  let α := p.val / (n : ℝ)
  let B := C + 1
  let K' := CS * (2 * B) ^ α * (B / γ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < q := div_pos (mul_pos p.pos (by positivity)) hnR
  have hα : 0 < α := div_pos p.pos hnR
  have hB : 0 < B := by dsimp [B]; linarith only [hC]
  have hK' : 0 < K' := by dsimp [K']; positivity
  obtain ⟨δ, hδ, hsmall⟩ := stopped_initial_small_measure (X := Space n × ℝ) q α K' ε hq hα hK' hε
  let l := min ((c - a) / 2) (δ / (μx.real univ + 1))
  have hl : 0 < l := lt_min (by linarith only [hac]) (by positivity)
  let s := a + l
  have has : a < s := lt_add_of_pos_right _ hl
  have hsc : s ≤ c := by
    have hh := min_le_left ((c - a) / 2) (δ / (μx.real univ + 1))
    dsimp [s, l]; linarith only [hh, hac]
  let μs := cylinderMeasure D a s
  let : IsFiniteMeasure (volume.restrict (Ioo a s)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μs := inferInstanceAs (IsFiniteMeasure (μx.prod (volume.restrict (Ioo a s))))
  have hshort : μs ≤ μ :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hsc) le_rfl)
  have hseed : μs.real univ ≤ δ := by
    change (μx.prod (volume.restrict (Ioo a s))).real univ ≤ δ
    rw [← univ_prod_univ, measureReal_prod_prod]
    have ht : (volume.restrict (Ioo a s)).real univ = s - a := by
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr has.le)]
    rw [ht]
    have hb : (s - a) * (μx.real univ + 1) ≤ δ := by
      apply (le_div_iff₀ (by positivity : 0 < μx.real univ + 1)).mp
      simpa only [s, add_sub_cancel_left] using min_le_right ((c - a) / 2) (δ / (μx.real univ + 1))
    nlinarith only [hb, has]
  have hsmall' := hsmall μs f hf hseed
  have hmom (k : ℝ) (hk : 0 ≤ k) :
      (∫⁻ z, ‖max (f z - k) 0‖ₑ ^ q ∂μs) ≤ ENNReal.ofReal K' * (μs {z | k < f z}) ^ (1 + α) := by
    let Aₖ := {z | k < f z}
    let Y := μs Aₖ
    let J := Aₖ.indicator (G - testSpatialGradient F.toFun)
    have hJ : MemLp J p.q μ := (hE.gradient_memLp.sub hG₀).indicator
      (measurableSet_lt measurable_const hf).nullMeasurableSet
    obtain ⟨κ, w, d, hκ, _, hw, hd, hi, hiden⟩ := hlevel k hk
    have hrep : ∀ᵐ t ∂timeMeasure a c, ∀ᵐ x ∂μx,
        (w t).scalarLp x = max (f (x,t.val) - k) 0 ∧ (w t).gradientLp x = J (x,t.val) := by
      filter_upwards [hw, hfsec] with t hwt hft
      filter_upwards [hwt, hft] with x hx hfx
      have hh : u (x,t.val) - F.toFun (x,t.val) = f (x,t.val) := hfx
      rw [hh] at hx
      exact ⟨hx.1, hx.2⟩
    have hineq : ∀ᵐ t ∂timeMeasure a c,
        d t (w t) + γ * (∫ x, ‖J (x,t.val)‖ ^ p.val ∂μx) ≤ B * μx.real {x | k < f (x,t.val)} := by
      filter_upwards [hd, hrep] with t hd' hr
      have hgradEq : (fun x => ‖(w t).gradientLp x‖ ^ p.val) =ᵐ[μx]
          (fun x => ‖J (x,t.val)‖ ^ p.val) := hr.mono fun _ hx => congrArg (fun v => ‖v‖ ^ p.val) hx.2
      have hset : {x | 0 < (w t).scalarLp x} =ᵐ[μx] {x | k < f (x,t.val)} := by
        filter_upwards [hr] with x hx
        change 0 < (w t).scalarLp x ↔ k < f (x,t.val)
        simp [hx.1]
      rw [integral_congr_ae hgradEq, measure_congr hset] at hd'
      exact hd'.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) ENNReal.toReal_nonneg)
    obtain ⟨hsq, hg⟩ := stopped_initial_level_budgets p hDb hac P κ k hκ f hf hPf J hJ
      (fun t => d t (w t)) hi γ B hγ hB.le hineq hiden has hsc
    have hwslices : ∀ᵐ t ∂volume.restrict (Ioo a s), ∃ z : FunctionSpaces.W10pFunction D p.q,
        (fun x => max (f (x,t) - k) 0) =ᵐ[μx] z.toFun ∧
        (fun x => J (x,t)) =ᵐ[μx] fun x => HilbertVec.ofVec (z.grad x) := by
      have hen : ∀ᵐ t ∂timeMeasure a c, ∃ z : FunctionSpaces.W10pFunction D p.q,
          (fun x => max (f (x,t.val) - k) 0) =ᵐ[μx] z.toFun ∧
          (fun x => J (x,t.val)) =ᵐ[μx] fun x => HilbertVec.ofVec (z.grad x) := by
        filter_upwards [hrep] with t ht
        obtain ⟨z, hzv, hzg⟩ := (w t).toClass.property
        refine ⟨z, ?_, ?_⟩
        · filter_upwards [ht, hzv] with x hx hz
          exact hx.1.symm.trans hz
        · filter_upwards [ht, hzg] with x hx hz
          exact hx.2.symm.trans hz
      exact ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hsc) le_rfl)
        (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hen)
    have hv : AEStronglyMeasurable (fun z => max (f z - k) 0) μs :=
      ((hf.sub measurable_const).max measurable_const).aestronglyMeasurable
    refine (hSob has _ J hv (hJ.mono_measure hshort) hwslices (ENNReal.ofReal (2*B) * Y)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μs _)) hsq).trans ?_
    change ENNReal.ofReal CS * (ENNReal.ofReal (2 * B) * Y) ^ α *
      (∫⁻ z, ‖J z‖ₑ ^ p.val ∂μs) ≤ ENNReal.ofReal K' * Y ^ (1 + α)
    calc
      _ ≤ ENNReal.ofReal CS * (ENNReal.ofReal (2 * B) * Y) ^ α * (ENNReal.ofReal (B/γ) * Y) :=
        mul_le_mul' le_rfl hg
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hα.le, ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * B)]
        dsimp only [K']
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ CS * (2 * B) ^ α),
          ENNReal.ofReal_mul hCS.le, add_comm 1 α, ENNReal.rpow_add_of_nonneg _ _ hα.le zero_le_one,
          ENNReal.rpow_one]
        ac_rfl
  refine ⟨s, ⟨has, hsc⟩, ?_⟩
  filter_upwards [hsmall' hmom, ae_mono hshort hfu] with z hz he
  exact he.trans_le hz


/-- Initial control of both signed increments on one short slab. -/
private theorem stopped_dirichlet_initial_increment {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDL : Analysis.HasLipschitzBoundary D) {a c : ℝ} (hac : a < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G)
    (hzero : HasZeroLateralProfileOn p hD (Ioo a c)
      (u - F.toFun) (G - testSpatialGradient F.toFun))
    (P : HPath D a c)
    (hP : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (u - F.toFun) P t)
    (hPa : P (initialTime hac) = 0)
    (M : ℝ) (hM : 0 ≤ M) (hval : ∀ᵐ z ∂cylinderMeasure D a c, |u z - F.toFun z| ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s ∈ Ioc a c, ∀ᵐ z ∂cylinderMeasure D a s, |u z - F.toFun z| ≤ ε := by
  obtain ⟨s₁, hs₁, hu₁⟩ := stopped_dirichlet_initial_upper hn p hp (ν := ν) (Λ := Λ) A
    hD hDb hDL hac F hu hzero P hP hPa M hM (hval.mono fun _ hz => (abs_le.mp hz).2) ε hε
  let L : PParabolic.Existence.Replacement.SmoothLifting D a c :=
    ⟨-F.toFun, F.neighborhood, F.isOpen, F.contains, F.smooth.neg⟩
  have heq : -u - L.toFun = -(u - F.toFun) := by
    change -u - -F.toFun = -(u - F.toFun)
    abel
  have hg : testSpatialGradient L.toFun = -testSpatialGradient F.toFun := by
    funext z
    apply PiLp.ext
    intro i
    unfold testSpatialGradient
    change fderiv ℝ (-F.toFun) z (FunctionSpaces.Internal.basisVec i, 0) = _
    rw [fderiv_neg]
    rfl
  have hzero' : HasZeroLateralProfileOn p hD (Ioo a c)
      (-u - L.toFun) (-G - testSpatialGradient L.toFun) := by
    obtain ⟨w, hw, hwrep⟩ := hzero
    rw [heq, hg]
    refine ⟨-w, hw.neg, ?_⟩
    filter_upwards [hwrep] with t ht
    constructor
    · change (-(w t).val.fst : Lp ℝ p.q (spatialMeasure D)) =ᵐ[spatialMeasure D] _
      exact (Lp.coeFn_neg _).trans (ht.1.mono fun _ hx => congrArg Neg.neg hx)
    · change (-(w t).val.snd : Lp (HilbertVec n) p.q (spatialMeasure D)) =ᵐ[spatialMeasure D] _
      refine (Lp.coeFn_neg _).trans (ht.2.mono fun x hx => ?_)
      change -((w t).val.snd x) = -G (x,t) - -testSpatialGradient F.toFun (x,t)
      rw [hx]
      simp only [Pi.sub_apply]
      abel
  have hP' (t : ClosedTime a c) :
      PParabolic.Coefficient.IsIdentifiedSlice (-u - L.toFun) (-P) t := by
    rw [heq]
    exact (hP t).neg
  have hu' : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) (-u) (-G) := by
    simpa only [neg_zero] using hu.neg (ν := ν) (Λ := Λ)
  have hPa' : (-P) (initialTime hac) = 0 := by
    change -P (initialTime hac) = 0
    rw [hPa, neg_zero]
  have hval' : ∀ᵐ z ∂cylinderMeasure D a c, (-u) z - L.toFun z ≤ M := by
    filter_upwards [hval] with z hz
    change -u z - -F.toFun z ≤ M
    linarith only [(abs_le.mp hz).1]
  obtain ⟨s₂, hs₂, hu₂⟩ := stopped_dirichlet_initial_upper hn p hp (ν := ν) (Λ := Λ) A
    hD hDb hDL hac L hu' hzero' (-P) hP' hPa' M hM hval' ε hε
  let s := min s₁ s₂
  have hle (t : ℝ) (ht : s ≤ t) : cylinderMeasure D a s ≤ cylinderMeasure D a t :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right ht) le_rfl)
  refine ⟨s, ⟨lt_min hs₁.1 hs₂.1, (min_le_left s₁ s₂).trans hs₁.2⟩, ?_⟩
  filter_upwards [ae_mono (hle _ (min_le_left _ _)) hu₁,
    ae_mono (hle _ (min_le_right _ _)) hu₂] with z hz₁ hz₂
  change -u z - -F.toFun z ≤ ε at hz₂
  exact abs_le.mpr ⟨by linarith only [hz₂], hz₁⟩


/-- The enlarged-cylinder solutions attain the bottom data, including at the lateral corners. -/
theorem _root_.PParabolic.Coefficient.Internal.stopped_dirichlet_initial_control {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDL : Analysis.HasLipschitzBoundary D) (a b : ℝ) (hab : a < b) (b' : ℝ) (hb' : b < b') (F u : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n) (P : ℕ → HPath D a b') (hF : ∀ j, ∃ U : Set (Space n × ℝ), IsOpen U ∧ (closure D ×ˢ Icc a b') ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (F j) U) (hbound : ∃ M : ℝ, ∀ j, (∀ z ∈ (closure D ×ˢ Icc a b'), |F j z| ≤ M) ∧ ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D a b')), |u j z| ≤ M) (hmod : ∀ (ε : ℝ), 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ j z z', z ∈ (closure D ×ˢ Icc a b') → z' ∈ (closure D ×ˢ Icc a b') → dist z z' < r → |F j z - F j z'| ≤ ε) (henergy : ∀ j, PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a b') (u j) (G j) ∧ HasZeroLateralProfileOn p hD (Ioo a b') (u j - F j) (G j - testSpatialGradient (F j)) ∧ (∀ τ : ClosedTime a b', IsIdentifiedSlice (u j - F j) (P j) τ) ∧ (P j) (initialTime (hab.trans hb')) = 0) : ∃ v : ℕ → Space n × ℝ → ℝ, (∀ j, v j =ᵐ[(volume.restrict (spaceTimeCylinder D a b'))] u j) ∧ (∀ j, ContinuousOn (v j) (D ×ˢ Ioo a b')) ∧ ∀ ζ ∈ (closure D ×ˢ {a}), ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ j z, z ∈ (closure D ×ˢ Icc a b') → dist z ζ < r → |v j z - F j ζ| ≤ ε := by
  classical
  have hac := hab.trans hb'
  let Q := spaceTimeCylinder D a b'
  let C := closure D ×ˢ Icc a b'
  let S := closure D ×ˢ ({a} : Set ℝ)
  let μ := volume.restrict Q
  choose U hU hfit hsmooth using hF
  let L (j : ℕ) : PParabolic.Existence.Replacement.SmoothLifting D a b' :=
    ⟨F j, U j, hU j, hfit j, hsmooth j⟩
  obtain ⟨M, hM⟩ := hbound
  obtain ⟨_, _, _, _, _, hinterior⟩ := PParabolic.Coefficient.Internal.sourceFreeInteriorHolder hn p hp ν Λ
    Q ∅ (hD.prod isOpen_Ioo) isCompact_empty (empty_subset _) M
  have hsingle (j : ℕ) : ∃ w : Space n × ℝ → ℝ, w =ᵐ[μ] u j ∧ ContinuousOn w Q := by
    obtain ⟨w, hw, hwu, _⟩ := hinterior A (u j) ⟨G j, (henergy j).1⟩ (hM j).2
    exact ⟨w, hwu, hw⟩
  choose w hwu hw using hsingle
  have hS : S ⊆ C := prod_mono subset_rfl (singleton_subset_iff.mpr ⟨le_rfl, hac.le⟩)
  refine stopped_dirichlet_control_of_individual hn p hp (ν := ν) (Λ := Λ) A hD hDb hac S hS
    L u w G P M (fun j => (hM j).1) hmod henergy hw hwu ?_
  intro j ζ hζ ε hε
  obtain ⟨hu, hz, hs, ha⟩ := henergy j
  have hinc : ∀ᵐ z ∂cylinderMeasure D a b', |u j z - (L j).toFun z| ≤ 2 * max M 0 := by
    rw [cylinder_measure_eq_restrict]
    filter_upwards [(hM j).2, ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hu' hz'
    change |u j z - F j z| ≤ _
    have htriangle := abs_sub_le (u j z) 0 (F j z)
    simp only [sub_zero, zero_sub, abs_neg] at htriangle
    have hb := (hM j).1 z ⟨subset_closure hz'.1, Ioo_subset_Icc_self hz'.2⟩
    exact htriangle.trans (by linarith only [hb, hu', le_max_left M 0])
  obtain ⟨s, hs', hsmall⟩ := stopped_dirichlet_initial_increment hn p hp (ν := ν) (Λ := Λ) A
    hD hDb hDL hac (L j) hu hz (P j) hs ha (2 * max M 0) (by positivity) hinc
    (ε / 2) (half_pos hε)
  obtain ⟨d, hd, hdelta⟩ := hmod (ε / 2) (half_pos hε)
  let r := min d (s - a)
  have hr : 0 < r := lt_min hd (sub_pos.mpr hs'.1)
  have hζa : ζ.2 = a := hζ.2
  have hsub : Q ∩ Metric.ball ζ r ⊆ spaceTimeCylinder D a s := by
    intro z h
    have hdist : dist z ζ < r := h.2
    have ht : dist z.2 ζ.2 ≤ dist z ζ := by rw [Prod.dist_eq]; exact le_max_right _ _
    rw [hζa, Real.dist_eq] at ht
    have hts' : z.2 - a < s - a := (le_abs_self (z.2 - a)).trans_lt
      ((ht.trans_lt hdist).trans_le (min_le_right _ _))
    exact ⟨h.1.1, h.1.2.1, by linarith only [hts']⟩
  rw [cylinder_measure_eq_restrict] at hsmall
  refine ⟨r, hr, ?_⟩
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hsmall,
    ae_restrict_mem ((hD.prod isOpen_Ioo).measurableSet.inter Metric.isOpen_ball.measurableSet)]
    with z hsmall' hz'
  have hzC : z ∈ C := ⟨subset_closure hz'.1.1, Ioo_subset_Icc_self hz'.1.2⟩
  have hzF := hdelta j z ζ hzC (hS hζ) ((show dist z ζ < r from hz'.2).trans_le (min_le_left _ _))
  change |u j z - F j ζ| ≤ ε
  exact (abs_sub_le (u j z) (F j z) (F j ζ)).trans (by
    change |u j z - F j z| ≤ ε / 2 at hsmall'
    linarith only [hsmall', hzF])

set_option linter.unusedVariables false in
/-- The enlarged solutions have a common modulus up to the shortened parabolic boundary. -/
theorem _root_.PParabolic.Coefficient.Internal.stopped_dirichlet_boundary {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDL : Analysis.HasLipschitzBoundary D) (a b : ℝ) (hab : a < b) (b' : ℝ) (hb' : b < b') (F u : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n) (P : ℕ → HPath D a b') (hF : ∀ j, ∃ U : Set (Space n × ℝ), IsOpen U ∧ (closure D ×ˢ Icc a b') ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (F j) U) (hbound : ∃ M : ℝ, ∀ j, ∀ z ∈ (closure D ×ˢ Icc a b'), |F j z| ≤ M) (hmod : ∀ (ε : ℝ), 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ j z z', z ∈ (closure D ×ˢ Icc a b') → z' ∈ (closure D ×ˢ Icc a b') → dist z z' < r → |F j z - F j z'| ≤ ε) (henergy : ∀ j, PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a b') (u j) (G j) ∧ HasZeroLateralProfileOn p hD (Ioo a b') (u j - F j) (G j - testSpatialGradient (F j)) ∧ (∀ τ : ClosedTime a b', IsIdentifiedSlice (u j - F j) (P j) τ) ∧ (P j) (initialTime (hab.trans hb')) = 0) (f : Space n × ℝ → ℝ) (hf : ContinuousOn f (closure D ×ˢ Icc a b')) (huni : TendstoUniformlyOn F f atTop (closure D ×ˢ Icc a b')) : ∃ v : ℕ → Space n × ℝ → ℝ, (∀ j, v j =ᵐ[(volume.restrict (spaceTimeCylinder D a b'))] u j) ∧ (∀ j, ContinuousOn (v j) (closure D ×ˢ Icc a b) ∧ EqOn (v j) (F j) (parabolicBoundary D a b)) ∧ (∀ ζ ∈ (parabolicBoundary D a b), ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ j z, z ∈ (closure D ×ˢ Icc a b) → dist z ζ < r → |v j z - F j ζ| ≤ ε) ∧ (∀ (ε : ℝ), 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ j z z', z ∈ (closure D ×ˢ Icc a b) → z' ∈ (closure D ×ˢ Icc a b) → dist z z' < r → |v j z - v j z'| ≤ ε) ∧ (∀ ζ ∈ parabolicBoundary D a b, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ j z, z ∈ (closure D ×ˢ Icc a b) → dist z ζ < r → |v j z - f ζ| ≤ ε + sSup ((fun y => |F j y - f y|) '' (parabolicBoundary D a b'))) := by
  classical
  let Q := spaceTimeCylinder D a b'
  let C := closure D ×ˢ Icc a b
  let C' := closure D ×ˢ Icc a b'
  let B := parabolicBoundary D a b
  let B' := parabolicBoundary D a b'
  have hab' := hab.trans hb'
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hCC' : C ⊆ C' := prod_mono Subset.rfl (Icc_subset_Icc_right hb'.le)
  have hBC : B ⊆ C := union_subset
    (prod_mono Subset.rfl (singleton_subset_iff.mpr ⟨le_rfl, hab.le⟩))
    (prod_mono frontier_subset_closure Subset.rfl)
  have hBB' : B ⊆ B' := union_subset_union Subset.rfl
    (prod_mono Subset.rfl (Icc_subset_Icc_right hb'.le))
  have hB' : IsCompact B' := (hDb.isCompact_closure.prod isCompact_singleton).union
    ((hDb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure).prod
      isCompact_Icc)
  have hB'C' : B' ⊆ C' := union_subset
    (prod_mono Subset.rfl (singleton_subset_iff.mpr ⟨le_rfl, hab'.le⟩))
    (prod_mono frontier_subset_closure Subset.rfl)
  obtain ⟨M, hM⟩ := hbound
  have hheight (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, |u j z| ≤ M := by
    obtain ⟨W, hW, hfit, hsm⟩ := hF j
    let L : PParabolic.Existence.Replacement.SmoothLifting D a b' :=
      ⟨F j, W, hW, hfit, hsm⟩
    obtain ⟨hu, hz, hs, ha⟩ := henergy j
    exact stopped_dirichlet_height_cap hn p hp (ν := ν) (Λ := Λ) A hD hDb hab'
      L M (hM j) hu hz (P j) hs ha
  obtain ⟨vI, hIae, hIcont, hI⟩ :=
    stopped_dirichlet_initial_control hn p hp ν Λ ν₁ A D hD hDb hDL a b hab b' hb' F u G P hF
      ⟨M, fun j => ⟨hM j, hheight j⟩⟩ hmod henergy
  obtain ⟨vL, hLae, hLcont, hL⟩ :=
    stopped_dirichlet_lateral_control hn p hp ν Λ ν₁ A D hD hDb hDL a b hab b' hb' F u G P hF
      ⟨M, hM⟩ hmod henergy
  have hsame (j : ℕ) : EqOn (vI j) (vL j) Q :=
    Measure.eqOn_open_of_ae_eq ((hIae j).trans (hLae j).symm) hQ (hIcont j) (hLcont j)
  let v (j : ℕ) := Q.piecewise (vI j) (F j)
  have hvI (j : ℕ) : EqOn (v j) (vI j) Q := fun _ hz => if_pos hz
  have hvae (j : ℕ) : v j =ᵐ[volume.restrict Q] u j := by
    filter_upwards [ae_restrict_mem hQ.measurableSet, hIae j] with z hz he
    exact (hvI j hz).trans he
  have hBnotQ (z : Space n × ℝ) (hz : z ∈ B) : z ∉ Q := by
    intro hzQ
    rcases hz with h₀ | h₁
    · have hza : z.2 = a := h₀.2
      exact hzQ.2.1.ne hza.symm
    · exact (show z.1 ∉ interior D from h₁.1.2) (hD.interior_eq.symm ▸ hzQ.1)
  have htrace (j : ℕ) : EqOn (v j) (F j) B := fun z hz => if_neg (hBnotQ z hz)
  have hCBQ (z : Space n × ℝ) (hz : z ∈ C) (hzB : z ∉ B) : z ∈ Q := by
    have hzD : z.1 ∈ D := by
      by_contra hnD
      have hfD : z.1 ∈ frontier D := ⟨hz.1, by rwa [hD.interior_eq]⟩
      exact hzB (Or.inr ⟨hfD, hz.2⟩)
    have hza : a < z.2 := hz.2.1.lt_of_ne (fun he => hzB (Or.inl ⟨hz.1, he.symm⟩))
    exact ⟨hzD, hza, hz.2.2.trans_lt hb'⟩
  have hbd (ζ : Space n × ℝ) (hζ : ζ ∈ B) (ε : ℝ) (hε : 0 < ε) :
      ∃ r : ℝ, 0 < r ∧ ∀ j z, z ∈ C → dist z ζ < r → |v j z - F j ζ| ≤ ε := by
    have hζC' := hCC' (hBC hζ)
    have hbnd : ∃ r : ℝ, 0 < r ∧ ∀ j z, z ∈ Q → z ∈ C' → dist z ζ < r →
        |v j z - F j ζ| ≤ ε := by
      have hinitial (hζa : ζ.2 = a) : ∃ r : ℝ, 0 < r ∧ ∀ j z, z ∈ Q → z ∈ C' →
          dist z ζ < r → |v j z - F j ζ| ≤ ε := by
        obtain ⟨r, hr, h⟩ := hI ζ ⟨hζC'.1, hζa⟩ ε hε
        exact ⟨r, hr, fun j z hzQ hz hd => hvI j hzQ ▸ h j z hz hd⟩
      rcases hζ with h₀ | h₁
      · exact hinitial h₀.2
      rcases eq_or_lt_of_le h₁.2.1 with hza | hza
      · exact hinitial hza.symm
      obtain ⟨r, hr, h⟩ := hL ζ ⟨h₁.1, hza, h₁.2.2.trans_lt hb'⟩ ε hε
      refine ⟨r, hr, fun j z hzQ hz hd => ?_⟩
      rw [hvI j hzQ, hsame j hzQ]
      exact h j z hz hd
    obtain ⟨r, hr, h⟩ := hbnd
    obtain ⟨s, hs, hm⟩ := hmod ε hε
    refine ⟨min r s, lt_min hr hs, fun j z hz hd => ?_⟩
    by_cases hzQ : z ∈ Q
    · exact h j z hzQ (hCC' hz) (hd.trans_le (min_le_left _ _))
    · rw [show v j z = F j z from if_neg hzQ]
      exact hm j z ζ (hCC' hz) hζC' (hd.trans_le (min_le_right _ _))
  let : CompactSpace C := isCompact_iff_compactSpace.mp (hDb.isCompact_closure.prod isCompact_Icc)
  have heq : Equicontinuous (fun j (z : C) => v j z) := by
    intro ζ
    apply Metric.equicontinuousAt_iff.mpr
    intro e he
    by_cases hζB : ζ.val ∈ B
    · obtain ⟨r, hr, hb⟩ := hbd ζ hζB (e / 2) (half_pos he)
      refine ⟨r, hr, fun z hz j => ?_⟩
      rw [dist_comm, Real.dist_eq, htrace j hζB]
      exact (hb j z z.property hz).trans_lt (half_lt_self he)
    · have hζQ := hCBQ ζ ζ.property hζB
      obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.mp hQ ζ.val hζQ
      let K := Metric.closedBall ζ.val (s / 2)
      have hKQ : K ⊆ Q := (Metric.closedBall_subset_ball (half_lt_self hs)).trans hball
      obtain ⟨r, hr, hm⟩ := PParabolic.Coefficient.Internal.sourceFreeFamilyModulus hn p hp ν Λ ν₁
        (2 * max M 0) Q K hQ (isCompact_closedBall _ _) hKQ (e / 2) (half_pos he)
      refine ⟨min r (s / 2), lt_min hr (half_pos hs), fun z hz j => ?_⟩
      have hzK : z.val ∈ K := (hz.trans_le (min_le_right _ _)).le
      have hζK : ζ.val ∈ K := Metric.mem_closedBall_self (half_pos hs).le
      let c := max M 0
      have hsol := (henergy j).1.add_const c
      have hcap : ∀ᵐ y ∂volume.restrict Q, u j y + c ∈ Icc 0 (2 * c) :=
        (hheight j).mono (fun y hy => by
          obtain ⟨hlo, hhi⟩ := abs_le.mp hy
          have hMc : M ≤ c := le_max_left _ _
          exact ⟨by linarith only [hlo, hMc], by linarith only [hhi, hMc]⟩)
      obtain ⟨w, hw, hwae, hwmod⟩ := hm A (fun y => u j y + c) ⟨G j, hsol⟩ hcap
      have hweq : EqOn w (fun y => vI j y + c) Q :=
        Measure.eqOn_open_of_ae_eq (hwae.trans (((hIae j).fun_comp (fun t => t + c)).symm))
          hQ hw ((hIcont j).add continuousOn_const)
      have hdist : dist ζ.val z.val < r := by
        rw [dist_comm]
        exact hz.trans_le (min_le_left _ _)
      have hval := hwmod ζ hζK z hzK hdist
      rw [hweq (hKQ hζK), hweq (hKQ hzK), Real.dist_eq, add_sub_add_right_eq_sub] at hval
      rw [hvI j hζQ, hvI j (hKQ hzK), Real.dist_eq]
      exact hval.trans_lt (half_lt_self he)
  have huc : UniformEquicontinuous (fun j (z : C) => v j z) :=
    uniformEquicontinuous_iff_uniformContinuous.mpr
      (CompactSpace.uniformContinuous_of_continuous (equicontinuous_iff_continuous.mp heq))
  refine ⟨v, hvae, fun j => ⟨continuousOn_iff_continuous_domRestrict.mpr
    (huc.uniformContinuous j).continuous, htrace j⟩, hbd, ?_, ?_⟩
  · intro ε hε
    obtain ⟨r, hr, hh⟩ := Metric.uniformEquicontinuous_iff.mp huc ε hε
    refine ⟨r, hr, fun j z z' hz hz' hd => ?_⟩
    exact (Real.dist_eq _ _) ▸ (hh ⟨z, hz⟩ ⟨z', hz'⟩ hd j).le
  · intro ζ hζ ε hε
    obtain ⟨r, hr, h⟩ := hbd ζ hζ ε hε
    refine ⟨r, hr, fun j z hz hd => ?_⟩
    obtain ⟨W, _, hfit, hsm⟩ := hF j
    have hcont : ContinuousOn (fun y => |F j y - f y|) C' :=
      ((hsm.continuousOn.mono hfit).sub hf).abs
    have herror : |F j ζ - f ζ| ≤ sSup ((fun y => |F j y - f y|) '' B') :=
      le_csSup (hB'.image_of_continuousOn (hcont.mono hB'C')).bddAbove
        (mem_image_of_mem _ (hBB' hζ))
    exact (abs_sub_le (v j z) (F j ζ) (f ζ)).trans (add_le_add (h j z hz hd) herror)

/-- A nonnegative affine time penalty gives a subsolution with the same spatial gradient. -/
private theorem stopped_subtract_time_penalty {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {V : Set (Space n × ℝ)} {q : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hq : PParabolic.Coefficient.IsWeakSolutionWith p A V q G)
    (a L : ℝ) (hL : 0 ≤ L) :
    PParabolic.Coefficient.IsWeakSubsolutionWith p A V (fun z => q z - L * (z.2 - a)) G := by
  let χ (t : ℝ) := L * (t - a)
  let χV (z : Space n × ℝ) := χ z.2
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hc : Continuous χV := hχ.continuous.comp continuous_snd
  have hder (t : ℝ) : deriv χ t = L := by
    simp [χ]
  have hraw := hq.1.rawEnergy
  have hw : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V (fun z => q z - χV z) G := by
    refine ⟨hraw.1.sub hc.aestronglyMeasurable, hraw.2.1, ?_⟩
    intro E hE hcE s t hst hfit
    let μ := cylinderMeasure E s t
    let : IsFiniteMeasure (volume.restrict E) :=
      isFiniteMeasure_restrict.mpr (hcE.isBounded.subset subset_closure).measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo s t)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure μ := inferInstanceAs
      (IsFiniteMeasure ((volume.restrict E).prod (volume.restrict (Ioo s t))))
    have hχlp : MemLp χV p.q μ := by
      obtain ⟨R, _, hR⟩ := ((isCompact_Icc (a := s) (b := t)).image hχ.continuous).isBounded.exists_pos_norm_lt
      apply MemLp.of_bound hc.aestronglyMeasurable R
      rw [show μ = volume.restrict (spaceTimeCylinder E s t) from cylinder_measure_eq_restrict E s t]
      filter_upwards [ae_restrict_mem (hE.prod isOpen_Ioo).measurableSet] with z hz
      exact (hR _ (mem_image_of_mem χ (Ioo_subset_Icc_self hz.2))).le
    have hχE : Equation.LocalEnergy.Weak.HasEnergyOn p E s t χV 0 :=
      ⟨hχlp, MemLp.zero, Eventually.of_forall fun r =>
        Equation.Internal.LocalEnergy.Weak.weakGradient_const E (χ r)⟩
    simpa only [Pi.zero_apply, sub_zero] using
      Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient hE
        (hcE.isBounded.subset subset_closure) (hraw.2.2 E hE hcE s t hst hfit) hχE
  refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hq.1.isOpen hw MemLp.zero, ?_⟩
  intro φ hφ
  let ψ : Space n × ℝ → ℝ := fun z => χ z.2 * φ.val z
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := (hχ.comp contDiff_snd).mul φ.property.1
  have hψc : HasCompactSupport ψ := φ.property.2.1.mul_left
  have hψV : tsupport ψ ⊆ V := tsupport_mul_subset_right.trans φ.property.2.2
  have hts (z : Space n × ℝ) : testTimeDerivative ψ z =
      L * φ.val z + χV z * testTimeDerivative φ.val z := by
    rw [Equation.LocalEnergy.Weak.testTimeDerivative_mul_time χ φ.val hχ φ.property.1, hder]
  have hφint : Integrable (fun z => L * φ.val z) (volume.restrict V) :=
    ((φ.property.1.continuous.integrable_of_hasCompactSupport
      (μ := volume) φ.property.2.1).const_mul L).mono_measure Measure.restrict_le_self
  have hcorr : Integrable (fun z => χV z * testTimeDerivative φ.val z) (volume.restrict V) := by
    have ht : Continuous (testTimeDerivative φ.val) :=
      (φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hs : HasCompactSupport (testTimeDerivative φ.val) :=
      φ.property.2.1.fderiv_apply ℝ (0, 1)
    exact ((hc.mul ht).integrable_of_hasCompactSupport (μ := volume) hs.mul_left).mono_measure
      Measure.restrict_le_self
  have hzero : (∫ z in V, testTimeDerivative ψ z) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      simp [testTimeDerivative, fderiv_of_notMem_tsupport ℝ (fun h => hz (hψV h))])]
    exact Equation.Internal.LocalEnergy.Weak.Renormalized.integral_testTimeDerivative_eq_zero
      (hψ.of_le (by simp)) hψc
  simp only [hts] at hzero
  rw [integral_add hφint hcorr] at hzero
  have heq : weakIntegrand A (fun z => q z - χV z) G φ.val =
      fun z => weakIntegrand A q G φ.val z + χV z * testTimeDerivative φ.val z := by
    funext z
    unfold weakIntegrand
    ring
  change (∫ z in V, weakIntegrand A (fun z => q z - χV z) G φ.val z) ≤ _
  rw [heq, integral_add (hq.1.integrableTests φ) hcorr, hq.2 φ]
  simp only [Pi.zero_apply, zero_mul, integral_zero, zero_add]
  have hpos : 0 ≤ ∫ z in V, L * φ.val z :=
    integral_nonneg (fun z => mul_nonneg hL (hφ z))
  linarith only [hpos, hzero]

/-- Every bounded spatial set has its closure inside a Lipschitz coordinate box. -/
private theorem exists_stopped_ambient_box {n : ℕ} (hn : 2 ≤ n) {D : Set (Space n)}
    (hD : Bornology.IsBounded D) :
    ∃ E : Set (Space n), IsOpen E ∧ Bornology.IsBounded E ∧
      Analysis.HasLipschitzBoundary E ∧ closure D ⊆ E := by
  obtain ⟨R, hR, hsize⟩ := hD.closure.exists_pos_norm_lt
  let lo : Space n := fun _ => -R
  let hi : Space n := fun _ => R
  let E := Analysis.Comparison.spatialBox lo hi
  have hbox (i : Fin n) : lo i < hi i := by dsimp [lo, hi]; linarith only [hR]
  have hfaces (i : Fin n) : Function.Injective (fun js : Fin 1 × Bool =>
      if js.2 then hi i else lo i) := by
    intro ⟨j, c⟩ ⟨k, d⟩ he
    have hj : j = 0 := Fin.eq_zero j
    have hk : k = 0 := Fin.eq_zero k
    subst j
    subst k
    cases c <;> cases d <;> simp_all [ne_of_lt (hbox i), ne_of_gt (hbox i)]
  have hcharts := PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn
    (fun _ : Fin 1 => lo) (fun _ => hi) (fun _ i => hbox i) hfaces
  refine ⟨E, Equation.Internal.Comparison.spatialBox_isOpen lo hi,
    (Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure,
    by simpa only [iUnion_const] using hcharts, ?_⟩
  intro x hx i
  have hcoord := (norm_le_pi_norm x i).trans_lt (hsize x hx)
  change -R < x i ∧ x i < R
  exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using hcoord)

set_option linter.unusedVariables false in
/-- A same-field Dirichlet pulse gives a global lower barrier at an interior bottom point. -/
theorem _root_.PParabolic.Coefficient.Internal.seed_interior_bottom_barrier {n N : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (lo hi : Fin N → Space n) (hbox : ∀ j i, lo j i < hi j i) (hfaces : ∀ i, Function.Injective (fun js : Fin N × Bool => if js.2 then hi js.1 i else lo js.1 i)) (hconn : IsConnected (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j))) (a b : ℝ) (hab : a < b) (U : Set (Space n × ℝ)) (hU : IsOpen U) (hfit : closure (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b ⊆ U) (u : Space n × ℝ → EReal) (hu : PParabolic.Coefficient.IsSuperparabolic p A U u) (h : Space n × ℝ → ℝ) (δ m : ℝ) (hδ : 0 < δ) (ζ : Space n × ℝ) (r : ℝ) (hr : 0 < r) : let D := (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)); let K := spaceTimeCylinder D a b; let C := closure D ×ˢ Icc a b; let B := parabolicBoundary D a b; ContinuousOn h C → (∀ z ∈ B, (h z : EReal) ≤ u z) → (∀ z ∈ C, (m : EReal) < u z) → ζ ∈ D ×ˢ {a} → closure (Metric.ball ζ.1 r) ⊆ D → (∀ z ∈ C ∩ Metric.ball ζ r, ((h ζ - δ/2 : ℝ) : EReal) < u z) → ∃ v : Space n × ℝ → ℝ, ContinuousOn v C ∧ PParabolic.Coefficient.IsWeakSubsolution p A K v ∧ (∀ z ∈ C, (v z : EReal) ≤ u z) ∧ h ζ-δ < v ζ := by
  classical
  dsimp only
  intro _ _ hm hζ _ hnear
  let D := ⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)
  let K := spaceTimeCylinder D a b
  let C := closure D ×ˢ Icc a b
  have hD : IsOpen D := isOpen_iUnion (fun j => Equation.Internal.Comparison.spatialBox_isOpen _ _)
  have hDb : Bornology.IsBounded D := by
    apply Bornology.isBounded_iUnion.mpr
    intro j
    exact (Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset
      subset_closure
  have hK : IsOpen K := hD.prod isOpen_Ioo
  obtain ⟨Gm, hGm⟩ := (Internal.realConstants hn p hp ν Λ ν₁ A K hK m).1.2
  have hmSub := hGm.to_super_and_sub.2
  by_cases hmhigh : h ζ - δ < m
  · exact ⟨fun _ => m, continuousOn_const, ⟨Gm, hmSub⟩, fun z hz => (hm z hz).le, hmhigh⟩
  let k := h ζ - 3 * δ / 4
  have hmk : m < k := by dsimp [k]; linarith only [le_of_not_gt hmhigh, hδ]
  -- Center the data so the energy height cap gives the peak after adding the midpoint.
  let M := (k - (m - 1)) / 2
  let c := (k + (m - 1)) / 2
  have hM : 0 < M := by dsimp [M]; linarith only [hmk]
  have hMc : M + c = k := by dsimp [M, c]; ring
  have hcM : -M + c = m - 1 := by dsimp [M, c]; ring
  have hζa : ζ.2 = a := hζ.2
  obtain ⟨χ, hχ, _, hsχ, hχ01, hχone⟩ := Analysis.Internal.exists_smooth_compact_cutoff
    (isCompact_singleton (x := ζ.1)) Metric.isOpen_ball
    (singleton_subset_iff.mpr (Metric.mem_ball_self hr))
  have hχζ : χ ζ.1 = 1 :=
    hχone.self_of_nhdsSet ζ.1 (mem_singleton _)
  let F (z : Space n × ℝ) := M * (2 * χ z.1 - 1)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_const.mul ((contDiff_const.mul (hχ.comp contDiff_fst)).sub contDiff_const)
  have hFbound (z : Space n × ℝ) : |F z| ≤ M := by
    have hl := (hχ01 z.1).1
    have hu := (hχ01 z.1).2
    exact abs_le.mpr ⟨by dsimp [F]; nlinarith only [mul_nonneg hM.le hl],
      by dsimp [F]; nlinarith only [mul_nonneg hM.le (sub_nonneg.mpr hu)]⟩
  obtain ⟨E, hE, hEb, hEL, hDE⟩ := exists_stopped_ambient_box hn hDb
  let b' := b + 1
  have hb' : b < b' := lt_add_of_pos_right _ zero_lt_one
  have hab' := hab.trans hb'
  let Q := spaceTimeCylinder E a b'
  let C' := closure E ×ˢ Icc a b'
  have hQ : IsOpen Q := hE.prod isOpen_Ioo
  have hCC' : C ⊆ C' := prod_mono (hDE.trans subset_closure) (Icc_subset_Icc_right hb'.le)
  have hKQ : K ⊆ Q := prod_mono (subset_closure.trans hDE) (Ioo_subset_Ioo_right hb'.le)
  have hfitF : ∃ W : Set (Space n × ℝ), IsOpen W ∧ C' ⊆ W ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F W := ⟨univ, isOpen_univ, subset_univ _, hF.contDiffOn⟩
  obtain ⟨P, ⟨prof, d, _, _, _, _, hPa, _, w, G, _, hzero, hs, hw⟩, _⟩ :=
    stopped_dirichlet_energy_lift hn p hp ν Λ ν₁ A E hE hEb hEL a b' hab' F hfitF 0
  let J : PParabolic.Existence.Replacement.SmoothLifting E a b' :=
    ⟨F, univ, isOpen_univ, subset_univ _, hF.contDiffOn⟩
  have hwcap := stopped_dirichlet_height_cap hn p hp (ν := ν) (Λ := Λ) A hE hEb hab'
    J M (fun z _ => hFbound z) hw hzero P hs hPa
  have hFunif := (hEb.isCompact_closure.prod (isCompact_Icc (a := a) (b := b'))).uniformContinuousOn_of_continuous
    hF.continuous.continuousOn
  obtain ⟨qI, hqIae, hqIcont, hinit⟩ :=
    stopped_dirichlet_initial_control hn p hp ν Λ ν₁ A E hE hEb hEL a b hab b' hb'
      (fun _ => F) (fun _ => w) (fun _ => G) (fun _ => P) (fun _ => hfitF)
      ⟨M, fun _ => ⟨fun z _ => hFbound z, hwcap⟩⟩
      (fun ε hε => by
        obtain ⟨s, hs, hm⟩ := Metric.uniformContinuousOn_iff.mp hFunif ε hε
        exact ⟨s, hs, fun _ z z' hz hz' hd =>
          (Real.dist_eq _ _) ▸ (hm z hz z' hz' hd).le⟩)
      (fun _ => ⟨hw, hzero, hs, hPa⟩)
  -- The closed fitted cylinder meets the complement of the ambient open slab only at its bottom.
  let q := Q.piecewise (qI 0) F
  have hqI : EqOn q (qI 0) Q := fun _ hz => if_pos hz
  have hqQ : ContinuousOn q Q := (hqIcont 0).congr hqI
  have hqae : q =ᵐ[volume.restrict Q] w := by
    filter_upwards [ae_restrict_mem hQ.measurableSet, hqIae 0] with z hz he
    exact (hqI hz).trans he
  have hbottom (z : Space n × ℝ) (hz : z.2 = a) : q z = F z :=
    if_neg (fun hzQ => hzQ.2.1.ne hz.symm)
  have hCQ (z : Space n × ℝ) (hz : z ∈ C) (ht : a < z.2) : z ∈ Q :=
    ⟨hDE hz.1, ht, hz.2.2.trans_lt hb'⟩
  have hqC : ContinuousOn q C := by
    intro z hz
    rcases eq_or_lt_of_le hz.2.1 with hza | hza
    · have hza' : z.2 = a := hza.symm
      apply Metric.continuousWithinAt_iff.mpr
      intro ε hε
      obtain ⟨s, hs, hi⟩ := hinit z ⟨(hCC' hz).1, hza'⟩ (ε / 2) (half_pos hε)
      obtain ⟨d, hd, hf⟩ := Metric.uniformContinuousOn_iff.mp hFunif ε hε
      refine ⟨min s d, lt_min hs hd, fun y hy hyz => ?_⟩
      rw [hbottom z hza']
      by_cases hyQ : y ∈ Q
      · rw [hqI hyQ, Real.dist_eq]
        exact (hi 0 y (hCC' hy) (hyz.trans_le (min_le_left _ _))).trans_lt (half_lt_self hε)
      · rw [show q y = F y from if_neg hyQ]
        exact hf y (hCC' hy) z (hCC' hz) (hyz.trans_le (min_le_right _ _))
    · exact ((hqQ z (hCQ z hz hza)).continuousAt (hQ.mem_nhds (hCQ z hz hza))).continuousWithinAt
  have hqcap (z : Space n × ℝ) (hz : z ∈ C) : q z ≤ M := by
    rcases eq_or_lt_of_le hz.2.1 with hza | hza
    · rw [hbottom z hza.symm]
      exact (abs_le.mp (hFbound z)).2
    · have hqclip : (fun y => min (q y) M) =ᵐ[volume.restrict Q] q := by
        filter_upwards [hqae, hwcap] with y he hcap
        exact min_eq_left (he.trans_le (abs_le.mp hcap).2)
      exact (Measure.eqOn_open_of_ae_eq hqclip hQ (hqQ.inf continuousOn_const)
        hqQ (hCQ z hz hza)).symm.trans_le (min_le_right _ _)
  have hqUC := (hDb.isCompact_closure.prod isCompact_Icc).uniformContinuousOn_of_continuous hqC
  obtain ⟨s, hs, hshort⟩ := Metric.uniformContinuousOn_iff.mp hqUC (1 / 2) (by norm_num)
  let τ := min r s
  have hτ : 0 < τ := lt_min hr hs
  let L := (k - m) / τ
  have hL : 0 ≤ L := div_nonneg (sub_nonneg.mpr hmk.le) hτ.le
  let q₀ (z : Space n × ℝ) := q z + c - L * (z.2 - a)
  let v (z : Space n × ℝ) := max m (q₀ z)
  have hvC : ContinuousOn v C := continuousOn_const.sup'
    ((hqC.add continuousOn_const).sub
      (continuous_const.mul (continuous_snd.sub continuous_const)).continuousOn)
  have hsubw := (stopped_subtract_time_penalty
    (ν := ν) (Λ := Λ) ((hw.restrict hK hKQ).add_const c) a L hL)
  have hqae' : q₀ =ᵐ[volume.restrict K] (fun z => w z + c - L * (z.2 - a)) := by
    filter_upwards [ae_mono (Measure.restrict_mono hKQ le_rfl) hqae] with z hz
    simp only [q₀, hz]
  have hsubq : PParabolic.Coefficient.IsWeakSubsolutionWith p A K q₀ G := by
    refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hK
      (Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hsubw.1.rawEnergy hqae'.symm) MemLp.zero, ?_⟩
    intro φ hφ
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hsubw.2 φ hφ)
    filter_upwards [hqae'] with z hz
    simp only [weakIntegrand, hz]
  refine ⟨v, hvC, ⟨_, weak_subsolution_with_max (ν := ν) (Λ := Λ) hmSub hsubq⟩, ?_, ?_⟩
  · intro z hz
    have hpen : 0 ≤ L * (z.2 - a) := mul_nonneg hL (sub_nonneg.mpr hz.2.1)
    have hqk : q₀ z ≤ k := by
      dsimp [q₀]
      linarith only [hqcap z hz, hpen, hMc]
    suffices hqu : (q₀ z : EReal) ≤ u z by
      rcases le_total m (q₀ z) with hle | hle
      · simpa only [v, max_eq_right hle] using hqu
      · simpa only [v, max_eq_left hle] using (hm z hz).le
    by_cases hlate : τ ≤ z.2 - a
    · have hprod := mul_le_mul_of_nonneg_left hlate hL
      have hLτ : L * τ = k - m := div_mul_cancel₀ _ hτ.ne'
      have hqle : q₀ z ≤ m := by
        dsimp [q₀]
        linarith only [hqcap z hz, hprod, hLτ, hMc]
      exact (EReal.coe_le_coe_iff.mpr hqle).trans (hm z hz).le
    · have hearly : z.2 - a < τ := lt_of_not_ge hlate
      by_cases hx : z.1 ∈ Metric.ball ζ.1 r
      · have ht : dist z.2 ζ.2 = z.2 - a := by
          rw [hζa, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.2.1)]
        have hzball : z ∈ Metric.ball ζ r := by
          rw [Metric.mem_ball, Prod.dist_eq, ht, max_lt_iff]
          exact ⟨hx, hearly.trans_le (min_le_left _ _)⟩
        exact (EReal.coe_le_coe_iff.mpr (hqk.trans (by dsimp [k]; linarith only [hδ]))).trans
          (hnear z ⟨hz, hzball⟩).le
      · have hχzero : χ z.1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsχ h))
        have hd : dist z (z.1, a) < s := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.2.1),
            max_eq_right (sub_nonneg.mpr hz.2.1)]
          exact hearly.trans_le (min_le_right _ _)
        have hdat : q (z.1, a) = -M := by
          rw [hbottom (z.1, a) rfl]
          simp [F, hχzero]
        have hshort' := hshort z hz (z.1, a) ⟨hz.1, le_rfl, hab.le⟩ hd
        rw [Real.dist_eq, hdat] at hshort'
        have hqle : q₀ z ≤ m := by
          dsimp [q₀]
          linarith only [((abs_lt.mp hshort').2).le, hcM, hpen]
        exact (EReal.coe_le_coe_iff.mpr hqle).trans (hm z hz).le
  · have hval : q ζ = M := by
      rw [hbottom ζ hζa]
      norm_num [F, hχζ]
    have hvζ : q₀ ζ = k := by
      simp only [q₀, hval, hζa, sub_self, mul_zero, sub_zero, hMc]
    exact (show h ζ - δ < k by dsimp [k]; linarith only [hδ]).trans_le
      (hvζ ▸ le_max_right m (q₀ ζ))

end DirichletBoundary

section DirichletLimit

open scoped InnerProductSpace
open PParabolic.Equation.LocalEnergy.Weak (testSpatialGradient)

open PParabolic.Equation.LocalEnergy.Weak (cylinderMeasure)

private theorem stopped_smooth_approximation {n : ℕ} {C : Set (Space n × ℝ)}
    (hC : IsCompact C) (e : Space n × ℝ → ℝ) (he : Continuous e)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) :
    ∃ F : ℕ → Space n × ℝ → ℝ,
      ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j) ∧ ∀ z ∈ C, |F j z - e z| < δ j := by
  have happ (j : ℕ) : ∃ g : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ z ∈ C, |g z - e z| < δ j := by
    obtain ⟨g, _, hg, _, _, _, herr⟩ :=
      PParabolic.Analysis.Internal.exists_contDiff_compactSupport_uniform_approx_on_compact
        isOpen_univ hC (subset_univ C) e he.continuousOn (hδ j)
    exact ⟨g, hg, fun z hz => (herr z hz).trans (half_lt_self (hδ j))⟩
  choose F hF using happ
  exact ⟨F, hF⟩

private theorem stopped_smooth_trace_approximation {n : ℕ} {D : Set (Space n)}
    (hDb : Bornology.IsBounded D) {a b c : ℝ} (hab : a < b)
    (f : C(parabolicBoundary D a b, ℝ)) :
    ∃ (e : Space n × ℝ → ℝ) (F : ℕ → Space n × ℝ → ℝ),
      Continuous e ∧ (∀ z : parabolicBoundary D a b, e z = f z) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) ∧
      TendstoUniformlyOn F e atTop (closure D ×ˢ Icc a c) := by
  let B := parabolicBoundary D a b
  let C := closure D ×ˢ Icc a c
  have hB : IsClosed B :=
    (isClosed_closure.prod isClosed_singleton).union (isClosed_frontier.prod isClosed_Icc)
  have hC : IsCompact C := hDb.isCompact_closure.prod isCompact_Icc
  obtain ⟨E, hE⟩ := ContinuousMap.exists_extension hB.isClosedEmbedding_subtypeVal f
  let clamp : Space n × ℝ → Space n × ℝ := fun z => (z.1, min z.2 b)
  let e : Space n × ℝ → ℝ := fun z => E (clamp z)
  have he : Continuous e := E.continuous.comp
    (continuous_fst.prodMk (continuous_snd.min continuous_const))
  have hef (z : B) : e z = f z := by
    have hz : z.val.2 ≤ b := by
      rcases z.property with hbottom | hside
      · exact (mem_singleton_iff.mp hbottom.2).trans_le hab.le
      · exact hside.2.2
    have hclamp : clamp z = z.val := Prod.ext rfl (min_eq_left hz)
    change E (clamp z) = f z
    rw [hclamp]
    exact congrArg (fun (g : C(B, ℝ)) => g z) hE
  let δ (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  obtain ⟨F, hF⟩ := stopped_smooth_approximation hC e he δ hδ
  refine ⟨e, F, he, hef, fun j => (hF j).1, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hδlim.eventually (gt_mem_nhds hε)] with j hj z hz
  rw [dist_comm, Real.dist_eq]
  exact ((hF j).2 z hz).trans hj

/-- Uniform convergence of continuous data on a compact set supplies both a common
height and a common modulus, including for the finitely many early terms. -/
private theorem stopped_uniform_data_control {X : Type*} [MetricSpace X]
    {C : Set X} (hC : IsCompact C) (F : ℕ → X → ℝ) (e : X → ℝ)
    (hF : ∀ j, ContinuousOn (F j) C) (he : ContinuousOn e C)
    (hlim : TendstoUniformlyOn F e atTop C) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ j z, z ∈ C → |F j z| ≤ M) ∧
      (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ j z z', z ∈ C → z' ∈ C →
        dist z z' < r → |F j z - F j z'| ≤ ε) := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let g (j : ℕ) : C(C, ℝ) := ⟨C.domRestrict (F j), continuousOn_iff_continuous_domRestrict.mp (hF j)⟩
  let g₀ : C(C, ℝ) := ⟨C.domRestrict e, continuousOn_iff_continuous_domRestrict.mp he⟩
  have hg : Tendsto g atTop (𝓝 g₀) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hlim)
  let L := insert g₀ (range g) ×ˢ (univ : Set C)
  have hL : IsCompact L := hg.isCompact_insert_range.prod isCompact_univ
  let eval : C(C, ℝ) × C → ℝ := fun q => q.1 q.2
  have hEval : Continuous eval := continuous_eval
  have hmem (j : ℕ) (z : C) : (g j, z) ∈ L := ⟨mem_insert_of_mem _ (mem_range_self j), trivial⟩
  obtain ⟨M, hM⟩ := (hL.image hEval.abs).bddAbove
  refine ⟨⟨max M 0, le_max_right _ _, ?_⟩, ?_⟩
  · intro j z hz
    exact (hM (mem_image_of_mem _ (hmem j ⟨z, hz⟩))).trans (le_max_left _ _)
  · intro ε hε
    obtain ⟨r, hr, h⟩ := Metric.uniformContinuousOn_iff.mp
      (hL.uniformContinuousOn_of_continuous hEval.continuousOn) ε hε
    refine ⟨r, hr, fun j z z' hz hz' hd => ?_⟩
    have hdist : dist (g j, (⟨z, hz⟩ : C)) (g j, (⟨z', hz'⟩ : C)) < r := by
      simpa only [Prod.dist_eq, dist_self, Subtype.dist_eq, max_eq_right dist_nonneg] using hd
    have hlt : dist (F j z) (F j z') < ε :=
      h _ (hmem j ⟨z, hz⟩) _ (hmem j ⟨z', hz'⟩) hdist
    rw [Real.dist_eq] at hlt
    exact hlt.le

private theorem stopped_dirichlet_closed_order {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (h g : Space n × ℝ → ℝ)
    (hh : ContinuousOn h (closure D ×ˢ Icc a b))
    (hg : ContinuousOn g (closure D ×ˢ Icc a b))
    (hs : PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder D a b) h)
    (gs : PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder D a b) g)
    (hb : ∀ z ∈ parabolicBoundary D a b, h z ≤ g z) :
    ∀ z ∈ closure D ×ˢ Icc a b, h z ≤ g z := by
  obtain ⟨H, hH⟩ := hs
  obtain ⟨G, hG⟩ := gs
  have hC : closure (spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
  have hsub : spaceTimeCylinder D a b ⊆ closure D ×ˢ Icc a b := hC ▸ subset_closure
  have horder := compactWeakOrder hn p hp ν Λ ν₁ A D hD hDb a b hab h g H G
    (Or.inr hH) hG (hh.mono hsub) (hg.mono hsub) (Or.inl ⟨hh, hg, hb⟩)
  intro z hz
  exact le_on_closure horder (hC.symm ▸ hh) (hC.symm ▸ hg) (hC.symm ▸ hz)

/-- Solve smooth lifts on the longer slab and take representatives continuous through the old top. -/
private theorem stopped_smooth_lift_family {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDL : Analysis.HasLipschitzBoundary D) (a b : ℝ) (hab : a < b) (c : ℝ) (hbc : b < c)
    (F : ℕ → Space n × ℝ → ℝ) (e : Space n × ℝ → ℝ)
    (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j))
    (he : ContinuousOn e (closure D ×ˢ Icc a c))
    (hlim : TendstoUniformlyOn F e atTop (closure D ×ˢ Icc a c)) :
    let Q := spaceTimeCylinder D a c
    let C := closure D ×ˢ Icc a b
    ∃ (P : ℕ → HPath D a c) (u v : ℕ → Space n × ℝ → ℝ)
      (G : ℕ → Space n × ℝ → HilbertVec n) (M : ℝ),
      (∀ j, PParabolic.Coefficient.IsWeakSolutionWith p A Q (u j) (G j) ∧
        HasZeroLateralProfileOn p hD (Ioo a c) (u j - F j) (G j - testSpatialGradient (F j)) ∧
        (∀ τ : ClosedTime a c, IsIdentifiedSlice (u j - F j) (P j) τ) ∧
        (P j) (initialTime (hab.trans hbc)) = 0) ∧
      (∀ j, v j =ᵐ[volume.restrict Q] u j) ∧
      (∀ j, ContinuousOn (v j) C ∧ EqOn (v j) (F j) (parabolicBoundary D a b)) ∧
      (∀ j, ∀ᵐ z ∂volume.restrict Q, |u j z| ≤ M) := by
  intro Q C
  let C' := closure D ×ˢ Icc a c
  have hac := hab.trans hbc
  have hC' : IsCompact C' := hDb.isCompact_closure.prod isCompact_Icc
  have hFs (j : ℕ) : ∃ U : Set (Space n × ℝ), IsOpen U ∧ C' ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (F j) U :=
    ⟨univ, isOpen_univ, subset_univ _, (hF j).contDiffOn⟩
  let L (j : ℕ) : PParabolic.Existence.Replacement.SmoothLifting D a c :=
    ⟨F j, univ, isOpen_univ, subset_univ _, (hF j).contDiffOn⟩
  obtain ⟨⟨M, _, hM⟩, hmod⟩ := stopped_uniform_data_control hC' F e
    (fun j => (hF j).continuous.continuousOn) he hlim
  have hpath (j : ℕ) : ∃ (P : HPath D a c) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n),
      PParabolic.Coefficient.IsWeakSolutionWith p A Q u G ∧
      HasZeroLateralProfileOn p hD (Ioo a c) (u - F j) (G - testSpatialGradient (F j)) ∧
      (∀ τ : ClosedTime a c, IsIdentifiedSlice (u - F j) P τ) ∧
      P (initialTime hac) = 0 := by
    obtain ⟨P, ⟨prof, d, hprof, hd, hs, hder, hP, hbal, u, G, hslice, hzero, hid, hu⟩, _⟩ :=
      stopped_dirichlet_energy_lift hn p hp ν Λ ν₁ A D hD hDb hDL a c hac (F j) (hFs j) 0
    exact ⟨P, u, G, hu, hzero, hid, hP⟩
  choose P u G henergy using hpath
  obtain ⟨v, hvae, hv, _⟩ :=
    stopped_dirichlet_boundary hn p hp ν Λ ν₁ A D hD hDb hDL a b hab c hbc
      F u G P hFs ⟨M, hM⟩ hmod henergy e he hlim
  have hcap (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, |u j z| ≤ M :=
    stopped_dirichlet_height_cap hn p hp (ν := ν) (Λ := Λ) A hD hDb
      hac (L j) M (hM j) (henergy j).1 (henergy j).2.1 (P j) (henergy j).2.2.1 (henergy j).2.2.2
  exact ⟨P, u, v, G, M, henergy, hvae, hv, hcap⟩

private theorem stopped_dirichlet_uniform_family {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDL : Analysis.HasLipschitzBoundary D) (a b : ℝ) (hab : a < b)
    (f : C(parabolicBoundary D a b, ℝ)) :
    ∃ (u v : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n)
      (w : Space n × ℝ → ℝ) (M : ℝ),
      (∀ j, PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a b) (u j) (G j)) ∧
      (∀ j, v j =ᵐ[volume.restrict (spaceTimeCylinder D a b)] u j) ∧
      (∀ j, ContinuousOn (v j) (closure D ×ˢ Icc a b)) ∧
      (∀ j, ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a b), |u j z| ≤ M) ∧
      ContinuousOn w (closure D ×ˢ Icc a b) ∧
      TendstoUniformlyOn v w atTop (closure D ×ˢ Icc a b) ∧
      (∀ z : parabolicBoundary D a b, w z.val = f z) := by
  let c := b + 1
  let C := closure D ×ˢ Icc a b
  let C' := closure D ×ˢ Icc a c
  let B := parabolicBoundary D a b
  let K := spaceTimeCylinder D a b
  let Q := spaceTimeCylinder D a c
  have hbc : b < c := lt_add_one b
  have hac := hab.trans hbc
  have hC : IsCompact C := hDb.isCompact_closure.prod isCompact_Icc
  have hCl : closure K = C := by
    change closure (D ×ˢ Ioo a b) = C
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hK : IsOpen K := hD.prod isOpen_Ioo
  have hKC : K ⊆ C := hCl ▸ subset_closure
  have hKQ : K ⊆ Q := prod_mono Subset.rfl (Ioo_subset_Ioo_right hbc.le)
  have hCC' : C ⊆ C' := prod_mono Subset.rfl (Icc_subset_Icc_right hbc.le)
  have hBC : B ⊆ C := union_subset
    (prod_mono Subset.rfl (singleton_subset_iff.mpr ⟨le_rfl, hab.le⟩))
    (prod_mono frontier_subset_closure Subset.rfl)
  have hmeasure : volume.restrict K ≤ volume.restrict Q := Measure.restrict_mono_set _ hKQ
  obtain ⟨e, F, he, hef, hF, hlim⟩ := stopped_smooth_trace_approximation (c := c) hDb hab f
  let L (j : ℕ) : PParabolic.Existence.Replacement.SmoothLifting D a c :=
    ⟨F j, univ, isOpen_univ, subset_univ _, (hF j).contDiffOn⟩
  obtain ⟨P, u, v, G, M, henergy, hvae, hv, hcapQ⟩ :=
    stopped_smooth_lift_family hn p hp ν Λ ν₁ A D hD hDb hDL a b hab c hbc
      F e hF he.continuousOn hlim
  have hcap (j : ℕ) : ∀ᵐ z ∂volume.restrict K, |u j z| ≤ M :=
    ae_mono hmeasure (hcapQ j)
  have hshift (i j : ℕ) (k : ℝ) (hk : ∀ z ∈ C', |F i z - F j z| ≤ k) :
      ∀ᵐ z ∂volume.restrict Q, u i z - u j z ≤ k := by
    obtain ⟨hui, hzi, hPi, hPia⟩ := henergy i
    obtain ⟨huj, hzj, hPj, hPja⟩ := henergy j
    exact stopped_dirichlet_one_sided_shift hn p hp (ν := ν) (Λ := Λ) A hD hDb hac
      (L i) (L j) k (fun z hz => (abs_le.mp (hk z hz)).2) hui huj hzi hzj (P i) (P j)
      hPi hPj hPia hPja
  have hcontract (i j : ℕ) (k : ℝ) (hk : ∀ z ∈ C', |F i z - F j z| ≤ k) :
      ∀ z ∈ C, |v i z - v j z| ≤ k := by
    let Δ (z : Space n × ℝ) := |v i z - v j z|
    have hΔ : ContinuousOn Δ C := ((hv i).1.sub (hv j).1).abs
    have hjk : ∀ z ∈ C', |F j z - F i z| ≤ k := fun z hz => (abs_sub_comm _ _).trans_le (hk z hz)
    have hae : ∀ᵐ z ∂volume.restrict K, Δ z ≤ k := by
      filter_upwards [ae_mono hmeasure (hshift i j k hk), ae_mono hmeasure (hshift j i k hjk),
        ae_mono hmeasure (hvae i), ae_mono hmeasure (hvae j)] with z hi hj hvi hvj
      change |v i z - v j z| ≤ k
      rw [hvi, hvj, abs_le]
      exact ⟨by linarith only [hj], hi⟩
    have hclip : (fun z => min (Δ z) k) =ᵐ[volume.restrict K] Δ :=
      hae.mono fun z hz => min_eq_left hz
    have hle (z : Space n × ℝ) (hz : z ∈ K) : Δ z ≤ k :=
      (Measure.eqOn_open_of_ae_eq hclip hK ((hΔ.mono hKC).inf continuousOn_const)
        (hΔ.mono hKC) hz).symm.trans_le (min_le_right _ _)
    intro z hz
    exact le_on_closure hle (hCl.symm ▸ hΔ) continuousOn_const (hCl.symm ▸ hz)
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let seq (j : ℕ) : C(C, ℝ) := ⟨C.domRestrict (v j),
    continuousOn_iff_continuous_domRestrict.mp (hv j).1⟩
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hlim
      (ε / 4) (by positivity))
    refine ⟨N, fun i hi j hj => (ContinuousMap.dist_lt_iff hε).mpr ?_⟩
    intro z
    change dist (v i z) (v j z) < ε
    rw [Real.dist_eq]
    refine (hcontract i j (ε / 2) (fun y hy => ?_) z z.property).trans_lt (half_lt_self hε)
    have hdist := (dist_triangle (F i y) (e y) (F j y)).trans_lt
      (add_lt_add ((dist_comm _ _).trans_lt (hN i hi y hy)) (hN j hj y hy))
    rw [Real.dist_eq] at hdist
    exact hdist.le.trans_eq (by ring)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨w, hw⟩ := ContinuousMap.exists_extension hC.isClosed.isClosedEmbedding_subtypeVal g
  have hwg (z : C) : w z = g z := congrArg (fun (q : C(C, ℝ)) => q z) hw
  have hwlim : TendstoUniformlyOn v w atTop C := by
    have h := ContinuousMap.tendsto_iff_tendstoUniformly.mp hg
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with j hj z hz
    rw [hwg ⟨z, hz⟩]
    exact hj ⟨z, hz⟩
  refine ⟨u, v, G, w, M, fun j => (henergy j).1.restrict hK hKQ,
    fun j => ae_mono hmeasure (hvae j), fun j => (hv j).1, hcap,
    w.continuous.continuousOn, hwlim, ?_⟩
  intro z
  have hz := hBC z.property
  have hdata : Tendsto (fun j => v j z) atTop (𝓝 (f z)) := by
    rw [← hef z]
    exact (hlim.tendsto_at (hCC' hz)).congr (fun j => ((hv j).2 z.property).symm)
  exact tendsto_nhds_unique (hwlim.tendsto_at hz) hdata

/-- Solve the continuous-data Dirichlet problem and compare continuous weak solutions
on the entire closed cylinder. -/
theorem _root_.PParabolic.Coefficient.Internal.stopped_dirichlet_limit {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDL : Analysis.HasLipschitzBoundary D) (a b : ℝ) (hab : a < b) : let K := spaceTimeCylinder D a b; let C := (closure D ×ˢ Icc a b); let B := parabolicBoundary D a b; (∀ f : C(B, ℝ), ∃ h : Space n × ℝ → ℝ, ContinuousOn h C ∧ PParabolic.Coefficient.IsWeakSolution p A K h ∧ (∀ z : B, h z.val = f z) ∧ (∀ g : Space n × ℝ → ℝ, ContinuousOn g C → PParabolic.Coefficient.IsWeakSolution p A K g → (∀ z : B, g z.val = f z) → EqOn g h C)) ∧ ∀ (h g : Space n × ℝ → ℝ), ContinuousOn h C → ContinuousOn g C → PParabolic.Coefficient.IsWeakSolution p A K h → PParabolic.Coefficient.IsWeakSolution p A K g → (∀ z ∈ B, h z ≤ g z) → ∀ z ∈ C, h z ≤ g z := by
  intro K C B
  have hK : IsOpen K := hD.prod isOpen_Ioo
  have hKC : K ⊆ C := prod_mono subset_closure Ioo_subset_Icc_self
  have horder := stopped_dirichlet_closed_order hn p hp ν Λ ν₁ A hD hDb hab
  refine ⟨?_, horder⟩
  intro f
  obtain ⟨u, v, G, w, M, hu, hae, hv, hcap, hw, hlim, htrace⟩ :=
    stopped_dirichlet_uniform_family hn p hp ν Λ ν₁ A D hD hDb hDL a b hab f
  have hpointwise : ∀ᵐ z ∂volume.restrict K, Tendsto (fun j => u j z) atTop (𝓝 (w z)) := by
    filter_upwards [ae_restrict_mem hK.measurableSet, ae_all_iff.mpr hae] with z hz he
    exact (hlim.tendsto_at (hKC hz)).congr he
  have hbound (L : Set (Space n × ℝ)) (hLK : L ⊆ K) :
      ∃ M : ℝ, ∀ j, ∀ᵐ z ∂volume.restrict L, |u j z| ≤ M :=
    ⟨M, fun j => ae_mono (Measure.restrict_mono_set _ hLK) (hcap j)⟩
  have hn' : 1 ≤ n := by omega
  have hsuper := bounded_weak_supersolution_limit hn' p ν Λ A K hK u w
    (fun j => ⟨G j, (hu j).to_super_and_sub.1⟩) (fun L hLK _ => hbound L hLK) hpointwise
  have hneg : PParabolic.Coefficient.IsWeakSupersolution p A K (-w) := by
    refine bounded_weak_supersolution_limit hn' p ν Λ A K hK (fun j => -u j) (-w)
      (fun j => ⟨-G j, ?_⟩) ?_ (hpointwise.mono fun _ hz => hz.neg)
    · simpa only [neg_zero] using (hu j).to_super_and_sub.2.neg (ν := ν) (Λ := Λ)
    · intro L hLK _
      simpa only [Pi.neg_apply, abs_neg] using hbound L hLK
  have hsub : PParabolic.Coefficient.IsWeakSubsolution p A K w := by
    simpa only [neg_neg, neg_zero] using hneg.neg (ν := ν) (Λ := Λ)
  have hsol := PParabolic.Coefficient.isWeakSolution_iff_super_and_sub.mpr ⟨hsuper, hsub⟩
  refine ⟨w, hw, hsol, htrace, ?_⟩
  intro g hg hgs hdata z hz
  have hgw (y : Space n × ℝ) (hy : y ∈ B) : g y = w y :=
    (hdata ⟨y, hy⟩).trans (htrace ⟨y, hy⟩).symm
  exact le_antisymm (horder g w hg hw hgs hsol (fun y hy => (hgw y hy).le) z hz)
    (horder w g hw hg hsol hgs (fun y hy => (hgw y hy).ge) z hz)

set_option linter.unusedVariables false in
/-- The fitted finite box union has the geometry required for the continuous Dirichlet solve. -/
theorem _root_.PParabolic.Coefficient.Internal.fitted_dirichlet {n N : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (lo hi : Fin N → Space n) (hbox : ∀ j i, lo j i < hi j i) (hfaces : ∀ i, Function.Injective (fun js : Fin N × Bool => if js.2 then hi js.1 i else lo js.1 i)) (a b : ℝ) (hab : a < b) (U : Set (Space n × ℝ)) (hU : IsOpen U) (hfit : closure (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b ⊆ U) : let D := (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)); let K := spaceTimeCylinder D a b; let C := closure D ×ˢ Icc a b; let B := parabolicBoundary D a b; (∀ f : C(B, ℝ), ∃ h : Space n × ℝ → ℝ, ContinuousOn h C ∧ PParabolic.Coefficient.IsWeakSolution p A K h ∧ (∀ z : B, h z.val = f z) ∧ (∀ g : Space n × ℝ → ℝ, ContinuousOn g C → PParabolic.Coefficient.IsWeakSolution p A K g → (∀ z : B, g z.val = f z) → EqOn g h C)) ∧ ∀ (h g : Space n × ℝ → ℝ), ContinuousOn h C → ContinuousOn g C → PParabolic.Coefficient.IsWeakSolution p A K h → PParabolic.Coefficient.IsWeakSolution p A K g → (∀ z ∈ B, h z ≤ g z) → ∀ z ∈ C, h z ≤ g z := by
  intro D K C B
  have hD : IsOpen D := isOpen_iUnion (fun j => Equation.Internal.Comparison.spatialBox_isOpen _ _)
  have hDb : Bornology.IsBounded D := Bornology.isBounded_iUnion.mpr fun j =>
    (Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset
      subset_closure
  have hDL : Analysis.HasLipschitzBoundary D :=
    Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn lo hi hbox hfaces
  exact stopped_dirichlet_limit hn p hp ν Λ ν₁ A D hD hDb hDL a b hab

set_option linter.unusedVariables false in
/-- Ordered smooth lifts approximate the Poisson solution with its global energy data. -/
theorem _root_.PParabolic.Coefficient.Internal.poisson_ordered_approximants {n N : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (lo hi : Fin N → Space n) (hbox : ∀ j i, lo j i < hi j i) (hfaces : ∀ i, Function.Injective (fun js : Fin N × Bool => if js.2 then hi js.1 i else lo js.1 i)) (a b : ℝ) (hab : a < b) (i : Fin N) (v q : Space n × ℝ → ℝ) : let E := Analysis.Comparison.spatialBox (lo i) (hi i); let L := spaceTimeCylinder E a b; let CL := closure E ×ˢ Icc a b; let BL := parabolicBoundary E a b; ContinuousOn v CL → ContinuousOn q CL → PParabolic.Coefficient.IsWeakSolution p A L q → EqOn q v BL → ∃ (F qj : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n), TendstoUniformlyOn F v atTop CL ∧ TendstoUniformlyOn qj q atTop CL ∧ ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j) ∧ (∀ z ∈ BL, F j z ≤ v z) ∧ ContinuousOn (qj j) CL ∧ PParabolic.Coefficient.IsWeakSolutionWith p A L (qj j) (G j) ∧ EqOn (qj j) (F j) BL ∧ HasZeroLateralProfileOn p (Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)) (Ioo a b) (qj j - F j) (G j - testSpatialGradient (F j)) ∧ MemLp (qj j) p.q (volume.restrict L) ∧ MemLp (G j) p.q (volume.restrict L) ∧ MemLp (qj j) 2 (volume.restrict L) := by
  intro E L CL BL hv hq hsol hqv
  let c := b + 1
  let CX := closure E ×ˢ Icc a c
  let Q := spaceTimeCylinder E a c
  have hbc : b < c := lt_add_one b
  have hI : Ioo a b ⊆ Ioo a c := Ioo_subset_Ioo_right hbc.le
  let hE : IsOpen E := Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)
  have hEb : Bornology.IsBounded E :=
    (Equation.Internal.Comparison.spatialBox_closure_isCompact (lo i) (hi i)).isBounded.subset
      subset_closure
  have hEfaces (k : Fin n) : Function.Injective (fun js : Fin 1 × Bool =>
      if js.2 then hi i k else lo i k) := by
    intro x y heq
    have hs : (i, x.2) = (i, y.2) := hfaces k heq
    exact Prod.ext (Subsingleton.elim _ _) (congrArg (fun z : Fin N × Bool => z.2) hs)
  have hEL : Analysis.HasLipschitzBoundary E := by
    simpa only [iUnion_const] using
      (Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn
        (fun _ : Fin 1 => lo i) (fun _ : Fin 1 => hi i) (fun _ => hbox i) hEfaces)
  have hL : IsOpen L := hE.prod isOpen_Ioo
  have hLQ : L ⊆ Q := prod_mono Subset.rfl hI
  have hmeasure : volume.restrict L ≤ volume.restrict Q := Measure.restrict_mono_set _ hLQ
  have hCL : IsCompact CL := hEb.isCompact_closure.prod isCompact_Icc
  have hCX : IsCompact CX := hEb.isCompact_closure.prod isCompact_Icc
  have hLC : L ⊆ CL := prod_mono subset_closure Ioo_subset_Icc_self
  have hCCX : CL ⊆ CX := prod_mono Subset.rfl (Icc_subset_Icc_right hbc.le)
  have hBC : BL ⊆ CL := union_subset
    (prod_mono Subset.rfl (singleton_subset_iff.mpr ⟨le_rfl, hab.le⟩))
    (prod_mono frontier_subset_closure Subset.rfl)
  let vC : C(CL, ℝ) := ⟨CL.domRestrict v, continuousOn_iff_continuous_domRestrict.mp hv⟩
  obtain ⟨e, he⟩ := ContinuousMap.exists_extension hCL.isClosed.isClosedEmbedding_subtypeVal vC
  have hev (z : Space n × ℝ) (hz : z ∈ CL) : e z = v z :=
    congrArg (fun (g : C(CL, ℝ)) => g ⟨z, hz⟩) he
  let δ (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  obtain ⟨S, hS⟩ := stopped_smooth_approximation hCX e e.continuous δ hδ
  let F (j : ℕ) (z : Space n × ℝ) := S j z - δ j
  have hF (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (F j) := (hS j).1.sub contDiff_const
  have hFbound (j : ℕ) (z : Space n × ℝ) (hz : z ∈ CX) :
      e z - 2 * δ j ≤ F j z ∧ F j z ≤ e z := by
    have h := abs_lt.mp ((hS j).2 z hz)
    change e z - 2 * δ j ≤ S j z - δ j ∧ S j z - δ j ≤ e z
    constructor <;> linarith only [h.1, h.2]
  have hlim : TendstoUniformlyOn F e atTop CX := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hδlim.eventually (gt_mem_nhds (half_pos hε))] with j hj z hz
    obtain ⟨hl, hr⟩ := hFbound j z hz
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hl, hr, hj, hε]
  obtain ⟨P, u, qj, G, M, henergy, hae, hqj, hcap⟩ :=
    stopped_smooth_lift_family hn p hp ν Λ ν₁ A E hE hEb hEL a b hab c hbc
      F e hF e.continuous.continuousOn hlim
  have hqae (j : ℕ) : qj j =ᵐ[volume.restrict L] u j := ae_mono hmeasure (hae j)
  have hweak (j : ℕ) : PParabolic.Coefficient.IsWeakSolutionWith p A L (qj j) (G j) := by
    have hs := (henergy j).1.restrict hL hLQ
    have hraw := Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hs.1.rawEnergy (hqae j).symm
    refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hL hraw MemLp.zero, fun φ => ?_⟩
    refine (integral_congr_ae ?_).trans (hs.2 φ)
    filter_upwards [hqae j] with z hz
    simp only [weakIntegrand, hz]
  have hvalues (j : ℕ) (r : ℝ≥0∞) : MemLp (qj j) r (volume.restrict L) := by
    let : IsFiniteMeasure (volume.restrict L) :=
      isFiniteMeasure_restrict.mpr ((measure_mono hLC).trans_lt hCL.measure_lt_top).ne
    refine MemLp.of_bound (hweak j).1.rawEnergy.1 M ?_
    filter_upwards [hqae j, ae_mono hmeasure (hcap j)] with z hz hM
    simpa only [Real.norm_eq_abs, hz] using hM
  have horder := stopped_dirichlet_closed_order hn p hp ν Λ ν₁ A hE hEb hab
  have happrox (j : ℕ) (z : Space n × ℝ) (hz : z ∈ CL) :
      q z + -(2 * δ j) ≤ qj j z ∧ qj j z ≤ q z := by
    have hbd (y : Space n × ℝ) (hy : y ∈ BL) :
        q y - 2 * δ j ≤ qj j y ∧ qj j y ≤ q y := by
      rw [(hqj j).2 hy, hqv hy, ← hev y (hBC hy)]
      exact hFbound j y (hCCX (hBC hy))
    refine ⟨horder (fun y => q y + -(2 * δ j)) (qj j)
      (hq.add continuousOn_const) (hqj j).1 (hsol.add_const _)
      ⟨G j, hweak j⟩ (fun y hy => by simpa only [← sub_eq_add_neg] using (hbd y hy).1) z hz,
      horder (qj j) q (hqj j).1 hq ⟨G j, hweak j⟩ hsol (fun y hy => (hbd y hy).2) z hz⟩
  refine ⟨F, qj, G, (hlim.mono hCCX).congr_right (fun z hz => hev z hz), ?_, ?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hδlim.eventually (gt_mem_nhds (half_pos hε))] with j hj z hz
    obtain ⟨hl, hr⟩ := happrox j z hz
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hl, hr, hj, hε]
  · intro j
    refine ⟨hF j, fun z hz => ((hFbound j z (hCCX (hBC hz))).2).trans_eq (hev z (hBC hz)),
      (hqj j).1, hweak j, (hqj j).2, ?_, hvalues j p.q, ?_, hvalues j 2⟩
    · obtain ⟨w, hw, hrep⟩ := (henergy j).2.1
      have ht := Measure.restrict_mono_set (volume : Measure ℝ) hI
      have hA : qj j =ᵐ[cylinderMeasure E a b] u j := cylinder_measure_eq_restrict E a b ▸ hqae j
      have hsec := FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hA
      refine ⟨w, hw.mono_measure ht, ?_⟩
      filter_upwards [ae_mono ht hrep, hsec] with t hp' ht'
      exact ⟨hp'.1.trans (ht'.mono fun x hx => congrArg (fun y => y - F j (x,t)) hx.symm), hp'.2⟩
    · have henergyFull := (stopped_dirichlet_path_binding hn p hp (ν := ν) (Λ := Λ) A hE hEb
        (hab.trans hbc) ⟨univ, isOpen_univ, subset_univ _, (hF j).contDiffOn⟩
        (henergy j).1 (henergy j).2.1 (P j) (henergy j).2.2.1).1
      exact (cylinder_measure_eq_restrict E a c ▸ henergyFull.gradient_memLp).mono_measure hmeasure

end DirichletLimit

open scoped Classical in
set_option linter.unusedVariables false in
/-- The box lift replaces a subsolution through its terminal slice. -/
theorem _root_.PParabolic.Coefficient.Internal.fitted_poisson_modification {n N : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (lo hi : Fin N → Space n) (hbox : ∀ j i, lo j i < hi j i) (hfaces : ∀ i, Function.Injective (fun js : Fin N × Bool => if js.2 then hi js.1 i else lo js.1 i)) (a b : ℝ) (hab : a < b) (i : Fin N) (v q : Space n × ℝ → ℝ) : let D := (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)); let K := spaceTimeCylinder D a b; let C := closure D ×ˢ Icc a b; let B := parabolicBoundary D a b; let E := Analysis.Comparison.spatialBox (lo i) (hi i); let L := spaceTimeCylinder E a b; let CL := closure E ×ˢ Icc a b; let BL := parabolicBoundary E a b; ContinuousOn v C → PParabolic.Coefficient.IsWeakSubsolution p A K v → ContinuousOn q CL → PParabolic.Coefficient.IsWeakSolution p A L q → EqOn q v BL → let w := (fun z => if z ∈ CL then q z else v z); ContinuousOn w C ∧ PParabolic.Coefficient.IsWeakSubsolution p A K w ∧ EqOn w v B ∧ (∀ z ∈ C, v z ≤ w z) ∧ EqOn w q (closure E ×ˢ {b}) := by
  classical
  intro D K C B E L CL BL hvC hv hqC hq hqv w
  have hD : IsOpen D := isOpen_iUnion fun j =>
    Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j)
  have hE : IsOpen E := Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)
  have hK : IsOpen K := hD.prod isOpen_Ioo
  have hL : IsOpen L := hE.prod isOpen_Ioo
  have hcE : IsCompact (closure E) :=
    Equation.Internal.Comparison.spatialBox_closure_isCompact (lo i) (hi i)
  have hEb : Bornology.IsBounded E := hcE.isBounded.subset subset_closure
  have hED : E ⊆ D := Set.subset_iUnion (fun j => Analysis.Comparison.spatialBox (lo j) (hi j)) i
  have hCLC : CL ⊆ C := Set.prod_mono (closure_mono hED) subset_rfl
  have hLK : L ⊆ K := Set.prod_mono hED subset_rfl
  have hclL : closure L = CL := by
    change closure (E ×ˢ Ioo a b) = closure E ×ˢ Icc a b
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hKsub : K ⊆ C := Set.prod_mono subset_closure Ioo_subset_Icc_self
  have hLsub : L ⊆ CL := Set.prod_mono subset_closure Ioo_subset_Icc_self
  have hvCL := hvC.mono hCLC
  have hvq : ∀ z ∈ CL, v z ≤ q z := by
    obtain ⟨Gv, hvL⟩ := hv.restrict hL hLK
    obtain ⟨Gq, hqL⟩ := hq
    have hord := compactWeakOrder hn p hp ν Λ ν₁ A E hE hEb a b hab v q Gv Gq (Or.inl hvL)
      hqL (hvCL.mono hLsub) (hqC.mono hLsub)
      (Or.inl ⟨hvCL, hqC, fun z hz => (hqv hz).ge⟩)
    intro z hz
    exact le_on_closure hord (hclL.symm ▸ hvCL) (hclL.symm ▸ hqC) (hclL.symm ▸ hz)
  obtain ⟨F, qj, G, _, huq, hj⟩ :=
    poisson_ordered_approximants hn p hp ν Λ ν₁ A lo hi hbox hfaces a b hab i v q hvCL hqC hq hqv
  let wj (j : ℕ) (z : Space n × ℝ) :=
    if z ∈ CL then max (v z) (qj j z) else v z
  have hpaste (j : ℕ) : ContinuousOn (wj j) C ∧
      PParabolic.Coefficient.IsWeakSubsolution p A K (wj j) := by
    obtain ⟨_, hF, hc, hs, hd, _, hqj, hGj, hq₂⟩ := hj j
    exact fitted_ordered_weak_paste hn p hp ν Λ ν₁ A lo hi hbox hfaces a b hab i v (qj j) (G j)
      hvC hv hc hs hqj hGj hq₂ (fun z hz => (hd hz).le.trans (hF z hz))
  have huni : TendstoUniformlyOn wj w atTop C := by
    rw [Metric.tendstoUniformlyOn_iff] at huq ⊢
    intro ε hε
    filter_upwards [huq ε hε] with j hj z hz
    by_cases hzL : z ∈ CL
    · have hdist : dist (max (v z) (q z)) (max (v z) (qj j z)) ≤ dist (q z) (qj j z) := by
        simpa only [Prod.dist_eq, dist_self, NNReal.coe_one, one_mul,
          max_eq_right (dist_nonneg : 0 ≤ dist (q z) (qj j z))]
          using (lipschitzWith_max.dist_le_mul ( (v z, q z) : ℝ × ℝ) (v z, qj j z))
      simpa only [wj, w, if_pos hzL, max_eq_right (hvq z hzL)] using
        hdist.trans_lt (hj z hzL)
    · simpa only [wj, w, if_neg hzL, dist_self] using hε
  have hsol : PParabolic.Coefficient.IsWeakSubsolution p A K w := by
    have hcomp (j : ℕ) : ∀ z ∈ CL, qj j z ≤ q z := by
      obtain ⟨_, hF, hc, hs, hd, _, _, _, _⟩ := hj j
      exact stopped_dirichlet_closed_order hn p hp ν Λ ν₁ A hE hEb hab (qj j) q hc hqC
        ⟨G j, hs⟩ hq (fun z hz => (hd hz).le.trans ((hF z hz).trans (hqv hz).ge))
    have hcD : IsCompact (closure D) := by
      change IsCompact (closure (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)))
      rw [closure_iUnion_of_finite]
      exact isCompact_iUnion fun j =>
        Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)
    obtain ⟨R, hR, hcap⟩ := (((hcD.prod isCompact_Icc).image_of_continuousOn hvC).union
      ((hcE.prod isCompact_Icc).image_of_continuousOn hqC)).isBounded.exists_pos_norm_lt
    choose J hJ using fun j => (hpaste j).2
    let Wj (j : ℕ) (z : Space n × ℝ) := R - wj j z
    let W (z : Space n × ℝ) := R - w z
    have hsuper (j : ℕ) : PParabolic.Coefficient.IsWeakSupersolutionWith p A K (Wj j) (-J j) :=
      by simpa only [neg_zero] using (hJ j).const_sub (ν := ν) (Λ := Λ) R
    have hbound (j : ℕ) : ∀ᵐ z ∂volume.restrict K, Wj j z ∈ Icc 0 (2 * R) := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      have hvb := abs_lt.mp (Real.norm_eq_abs (v z) ▸ hcap _
        (Or.inl (mem_image_of_mem v (hKsub hz))))
      have hb : -R ≤ wj j z ∧ wj j z ≤ R := by
        by_cases hzL : z ∈ CL
        · have hqb := abs_lt.mp (Real.norm_eq_abs (q z) ▸ hcap _
            (Or.inr (mem_image_of_mem q hzL)))
          simp only [wj, if_pos hzL]
          exact ⟨hvb.1.le.trans (le_max_left _ _),
            max_le hvb.2.le ((hcomp j z hzL).trans hqb.2.le)⟩
        · simpa only [wj, if_neg hzL] using ⟨hvb.1.le, hvb.2.le⟩
      exact ⟨sub_nonneg.mpr hb.2, by dsimp [Wj]; linarith only [hb.1]⟩
    have hlim : ∀ᵐ z ∂volume.restrict K, Tendsto (fun j => Wj j z) atTop (𝓝 (W z)) := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      exact tendsto_const_nhds.sub (huni.tendsto_at (hKsub hz))
    obtain ⟨H, hH, _, _⟩ := Coefficient.Internal.boundedSupersolutionFluxCompactness
      hn p hp ν Λ ν₁ A K hK (2 * R) (by positivity) Wj (fun j => -J j) W hsuper hbound hlim
    refine ⟨-H, ?_⟩
    simpa only [W, sub_sub_cancel, neg_zero] using hH.const_sub (ν := ν) (Λ := Λ) R
  refine ⟨huni.continuousOn (Frequently.of_forall fun j => (hpaste j).1), hsol, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hzL : z ∈ CL
    · have hzBL : z ∈ BL := by
        rcases hz with hbot | hlat
        · exact Or.inl ⟨hzL.1, hbot.2⟩
        · exact Or.inr ⟨by
            rw [hE.frontier_eq]
            exact ⟨hzL.1, fun h => ((hD.frontier_eq ▸ hlat.1).2) (hED h)⟩, hzL.2⟩
      simpa only [w, if_pos hzL] using hqv hzBL
    · simp only [w, if_neg hzL]
  · intro z hz
    by_cases hzL : z ∈ CL
    · simpa only [w, if_pos hzL] using hvq z hzL
    · simp only [w, if_neg hzL, le_refl]
  · intro z hz
    have hzL : z ∈ CL := ⟨hz.1, by
      have hbz : z.2 = b := hz.2
      rw [hbz]
      exact ⟨hab.le, le_rfl⟩⟩
    simp only [w, if_pos hzL]

/-- Clip each incident box with distinct faces, keeping its part near the selected point. -/
private theorem stopped_fitted_neighborhood {n N : ℕ} (hn : 2 ≤ n)
    (lo hi : Fin N → Space n)
    (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun js : Fin N × Bool =>
      if js.2 then hi js.1 i else lo js.1 i))
    {x : Space n} {r : ℝ} (hr : 0 < r) :
    let D := ⋃ j, Analysis.Comparison.spatialBox (lo j) (hi j)
    ∃ (E : Set (Space n)) (ρ : ℝ), IsOpen E ∧ Bornology.IsBounded E ∧
      Analysis.HasLipschitzBoundary E ∧ E ⊆ D ∧ closure E ⊆ Metric.ball x r ∧
      0 < ρ ∧ D ∩ Metric.ball x ρ ⊆ E := by
  classical
  intro D
  let Q (j : Fin N) := Analysis.Comparison.spatialBox (lo j) (hi j)
  let J := {j : Fin N // x ∈ closure (Q j)}
  have hnear : ∀ᶠ y in 𝓝 x, ∀ j : Fin N, x ∉ closure (Q j) → y ∉ closure (Q j) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : x ∈ closure (Q j)
    · exact Eventually.of_forall fun _ h => (h hj).elim
    · exact (show ∀ᶠ y in 𝓝 x, y ∉ closure (Q j) from
        isClosed_closure.isOpen_compl.mem_nhds hj).mono fun _ hy _ => hy
  obtain ⟨s, hs, hsep⟩ := Metric.mem_nhds_iff.mp hnear
  have hfacesNear : ∀ᶠ t : ℝ in 𝓝 0, ∀ j : Fin N, ∀ i : Fin n,
      (lo j i < x i → lo j i < x i - t) ∧ (x i < hi j i → x i + t < hi j i) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    apply Eventually.and
    · by_cases h : lo j i < x i
      · have ho : IsOpen {t : ℝ | lo j i < x i - t} :=
          isOpen_lt continuous_const (continuous_const.sub continuous_id)
        have hmem : (0 : ℝ) ∈ {t : ℝ | lo j i < x i - t} := by
          simpa only [mem_ofPred_eq, sub_zero] using h
        exact (show ∀ᶠ t in 𝓝 (0 : ℝ), lo j i < x i - t from ho.mem_nhds hmem).mono
          fun _ hy _ => hy
      · exact Eventually.of_forall fun _ hy => (h hy).elim
    · by_cases h : x i < hi j i
      · have ho : IsOpen {t : ℝ | x i + t < hi j i} :=
          isOpen_lt (continuous_const.add continuous_id) continuous_const
        have hmem : (0 : ℝ) ∈ {t : ℝ | x i + t < hi j i} := by
          simpa only [mem_ofPred_eq, add_zero] using h
        exact (show ∀ᶠ t in 𝓝 (0 : ℝ), x i + t < hi j i from ho.mem_nhds hmem).mono
          fun _ hy _ => hy
      · exact Eventually.of_forall fun _ hy => (h hy).elim
  obtain ⟨t, ht, hnear'⟩ := Metric.mem_nhds_iff.mp hfacesNear
  let d := min (r / 2) (min s t / 2)
  have hd : 0 < d := lt_min (half_pos hr) (half_pos (lt_min hs ht))
  have hdr : d < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hds : d < s := (min_le_right _ _).trans_lt
    ((half_lt_self (lt_min hs ht)).trans_le (min_le_left _ _))
  have hdt : d < t := (min_le_right _ _).trans_lt
    ((half_lt_self (lt_min hs ht)).trans_le (min_le_right _ _))
  have hnearD := hnear' (show d ∈ Metric.ball (0 : ℝ) t by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd] using hdt)
  let e := Fintype.equivFin J
  let I (j : Fin (Fintype.card J)) : Fin N := (e.symm j).val
  have hI : Function.Injective I := Subtype.val_injective.comp e.symm.injective
  let ρj (j : Fin N) := d / 2 + (d / 4) * ((j.val : ℝ) / (N : ℝ))
  have hρlo (j : Fin N) : d / 2 ≤ ρj j :=
    le_add_of_nonneg_right (show 0 ≤ (d / 4) * ((j.val : ℝ) / (N : ℝ)) by positivity)
  have hρhi (j : Fin N) : ρj j < d := by
    have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
    have hj : (j.val : ℝ) / (N : ℝ) < 1 := (div_lt_one hN).mpr (by exact_mod_cast j.isLt)
    have hmul := mul_lt_mul_of_pos_left hj (show 0 < d / 4 by positivity)
    dsimp [ρj]
    linarith only [hmul, hd]
  have hρinj : Function.Injective ρj := by
    intro j k h
    have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
    apply Fin.ext
    have heq : (j.val : ℝ) / (N : ℝ) = (k.val : ℝ) / (N : ℝ) :=
      (mul_right_inj' (show d / 4 ≠ 0 by positivity)).mp (add_left_cancel h)
    exact_mod_cast (div_left_inj' hN.ne' |>.mp heq)
  let l (j : Fin (Fintype.card J)) (i : Fin n) :=
    if lo (I j) i = x i then x i else x i - ρj (I j)
  let k (j : Fin (Fintype.card J)) (i : Fin n) :=
    if x i = hi (I j) i then x i else x i + ρj (I j)
  have hcoord (j : Fin (Fintype.card J)) (i : Fin n) :=
    Analysis.Comparison.coordinate_bounds_of_mem_closure_spatialBox (lo (I j)) (hi (I j)) i (e.symm j).property
  have hl (j : Fin (Fintype.card J)) (i : Fin n) :
      lo (I j) i ≤ l j i ∧ x i - d < l j i ∧ l j i ≤ x i := by
    by_cases hj : lo (I j) i = x i
    · simp only [l, if_pos hj, hj, le_refl, true_and, and_true]
      linarith only [hd]
    · have hlt := (hnearD (I j) i).1 (lt_of_le_of_ne (hcoord j i).1 hj)
      simp only [l, if_neg hj]
      have h₁ := hρlo (I j)
      have h₂ := hρhi (I j)
      exact ⟨by linarith only [hlt, h₂], by linarith only [h₂], by linarith only [h₁, hd]⟩
  have hk (j : Fin (Fintype.card J)) (i : Fin n) :
      k j i ≤ hi (I j) i ∧ k j i < x i + d ∧ x i ≤ k j i := by
    by_cases hj : x i = hi (I j) i
    · exact ⟨by simp only [k, if_pos hj, hj, le_refl], by
        simp only [k, if_pos hj]; linarith only [hd], by simp only [k, if_pos hj, le_refl]⟩
    · have hlt := (hnearD (I j) i).2 (lt_of_le_of_ne (hcoord j i).2 hj)
      simp only [k, if_neg hj]
      have h₁ := hρlo (I j)
      have h₂ := hρhi (I j)
      exact ⟨by linarith only [hlt, h₂], by linarith only [h₂], by linarith only [h₁, hd]⟩
  have hbox' (j : Fin (Fintype.card J)) (i : Fin n) : l j i < k j i := by
    by_cases h₁ : lo (I j) i = x i
    · have h₂ : x i ≠ hi (I j) i := h₁ ▸ (hbox (I j) i).ne
      simp only [l, k, if_pos h₁, if_neg h₂]
      linarith only [hρlo (I j), hd]
    · exact lt_of_lt_of_le (by
        simp only [l, if_neg h₁]
        linarith only [hρlo (I j), hd]) (hk j i).2.2
  have hface (i : Fin n) : Function.Injective (fun js : Fin (Fintype.card J) × Bool =>
      if js.2 then k js.1 i else l js.1 i) := by
    let old (js : Fin (Fintype.card J) × Bool) :=
      if js.2 then hi (I js.1) i else lo (I js.1) i
    let new (js : Fin (Fintype.card J) × Bool) :=
      if js.2 then k js.1 i else l js.1 i
    have hnew (js : Fin (Fintype.card J) × Bool) :
        new js = if old js = x i then x i
          else if js.2 then x i + ρj (I js.1) else x i - ρj (I js.1) := by
      rcases js with ⟨j, c⟩
      cases c
      · simp only [new, old, Bool.false_eq_true, if_false, l]
      · simp only [new, old, if_true, k, eq_comm]
    have hρpos (j : Fin N) : 0 < ρj j := (half_pos hd).trans_le (hρlo j)
    intro f g heq
    change new f = new g at heq
    rw [hnew, hnew] at heq
    by_cases hf : old f = x i <;> by_cases hg : old g = x i
    · have hfg : (I f.1, f.2) = (I g.1, g.2) :=
        hfaces i (hf.trans hg.symm)
      exact Prod.ext (hI (congrArg Prod.fst hfg)) (congrArg (fun w : Fin N × Bool => w.2) hfg)
    · simp only [if_pos hf, if_neg hg] at heq
      split at heq <;> linarith only [heq, hρpos (I g.1)]
    · simp only [if_neg hf, if_pos hg] at heq
      split at heq <;> linarith only [heq, hρpos (I f.1)]
    · simp only [if_neg hf, if_neg hg] at heq
      rcases f with ⟨f, c⟩
      rcases g with ⟨g, c'⟩
      cases c <;> cases c' <;> simp only [Bool.false_eq_true, if_false, if_true] at heq
      · exact Prod.ext (hI (hρinj (by linarith only [heq]))) rfl
      · linarith only [heq, hρpos (I f), hρpos (I g)]
      · linarith only [heq, hρpos (I f), hρpos (I g)]
      · exact Prod.ext (hI (hρinj (by linarith only [heq]))) rfl
  let E := ⋃ j, Analysis.Comparison.spatialBox (l j) (k j)
  have hE : IsOpen E := isOpen_iUnion fun j =>
    Equation.Internal.Comparison.spatialBox_isOpen (l j) (k j)
  have hED : E ⊆ D := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨I j, fun i => ⟨(hl j i).1.trans_lt (hj i).1,
      (hj i).2.trans_le (hk j i).1⟩⟩
  have hEball : E ⊆ Metric.closedBall x d := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    refine (dist_pi_le_iff hd.le).mpr fun i => ?_
    rw [Real.dist_eq, abs_le]
    constructor
    · linarith only [(hl j i).2.1, (hj i).1]
    · linarith only [(hk j i).2.1, (hj i).2]
  refine ⟨E, d / 2, hE, Metric.isBounded_closedBall.subset hEball,
    Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn l k hbox' hface,
    hED, (closure_minimal hEball Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball hdr), half_pos hd, ?_⟩
  rintro y ⟨hyD, hyx⟩
  obtain ⟨j, hyj⟩ := mem_iUnion.mp hyD
  have hys : y ∈ Metric.ball x s := hyx.trans ((half_lt_self hd).trans hds)
  have hj : x ∈ closure (Q j) := by
    by_contra h
    exact hsep hys j h (subset_closure hyj)
  let f := e ⟨j, hj⟩
  have hfj : I f = j := congrArg Subtype.val (e.symm_apply_apply ⟨j, hj⟩)
  have hycoord := (dist_pi_lt_iff (half_pos hd)).mp hyx
  refine mem_iUnion.mpr ⟨f, fun i => ?_⟩
  have hdist := abs_lt.mp (show |y i - x i| < d / 2 from hycoord i)
  have hyj' : lo j i < y i ∧ y i < hi j i := hyj i
  change l f i < y i ∧ y i < k f i
  simp only [l, k, hfj]
  constructor
  · split
    · rename_i h
      rw [← h]
      exact hyj'.1
    · linarith only [hdist.1, hρlo j]
  · split
    · rename_i h
      rw [h]
      exact hyj'.2
    · linarith only [hdist.2, hρlo j]

section LateralSeed

open _root_.PParabolic.Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure)
open _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)

/-- The zero function solves the equation with its literal zero gradient. -/
private theorem stopped_zero_solution {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {V : Set (Space n × ℝ)} (hV : IsOpen V) :
    PParabolic.Coefficient.IsWeakSolutionWith p A V 0 0 := by
  apply (isWeakSolutionWith_iff_raw (ν := ν) (Λ := Λ) hV).mpr
  refine ⟨⟨aestronglyMeasurable_const, aestronglyMeasurable_const, ?_⟩, MemLp.zero, ?_⟩
  · intro E _ hE a t _ _
    exact Equation.Internal.Comparison.constant_energy p
      (hE.isBounded.subset subset_closure) a t 0
  · intro φ
    have hzero : weakIntegrand A 0 0 φ =ᵐ[volume.restrict V] 0 := by
      filter_upwards [ae_mono (Measure.restrict_le_self (s := V)) (ae_flux_zero p (ν := ν) (Λ := Λ) A)] with z hz
      simp [weakIntegrand, hz]
    change (∫ z in V, weakIntegrand A 0 0 φ z) = ∫ z in V, 0 * φ.val z
    simp only [integral_congr_ae hzero, Pi.zero_apply, integral_zero, zero_mul]

/-- Paste a positive part at the artificial sides of an open patch. -/
private theorem stopped_relative_positive_paste {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D E : Set (Space n)} (hD : IsOpen D) (hE : IsOpen E)
    (hEb : Bornology.IsBounded E) (hED : E ⊆ D)
    {a b : ℝ} {q : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hq : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder E a b) q G)
    (hEq : HasEnergyOn p E a b q G)
    (hqC : ContinuousOn q (closure E ×ˢ Icc a b))
    (hside : ∀ z ∈ (frontier E ∩ D) ×ˢ Icc a b, q z < 0) :
    PParabolic.Coefficient.IsWeakSubsolution p A (spaceTimeCylinder D a b)
      (fun z => (closure E ×ˢ Icc a b).indicator (fun z => max (q z) 0) z) := by
  classical
  let K := spaceTimeCylinder D a b
  let L := spaceTimeCylinder E a b
  let CL := closure E ×ˢ Icc a b
  let P (z : Space n × ℝ) := CL.indicator (fun z => max (q z) 0) z
  let H (z : Space n × ℝ) := E.indicator (fun x => if 0 < q (x,z.2) then G (x,z.2) else 0) z.1
  have hK : IsOpen K := hD.prod isOpen_Ioo
  have hL : IsOpen L := hE.prod isOpen_Ioo
  have hLK : L ⊆ K := prod_mono hED subset_rfl
  have hCL : IsClosed CL := isClosed_closure.prod isClosed_Icc
  have hPK : ∀ z ∈ K, P z = E.indicator (fun x => max (q (x,z.2)) 0) z.1 := by
    intro z hz
    by_cases hzE : z.1 ∈ E
    · simp only [P, indicator_of_mem hzE,
        indicator_of_mem (show z ∈ CL from ⟨subset_closure hzE, Ioo_subset_Icc_self hz.2⟩)]
    · rw [indicator_of_notMem hzE]
      by_cases hzCL : z ∈ CL
      · have hb : z.1 ∈ frontier E := hE.frontier_eq.symm ▸ ⟨hzCL.1, hzE⟩
        simp only [P, indicator_of_mem hzCL, max_eq_right (hside z ⟨⟨hb, hz.1⟩, hzCL.2⟩).le]
      · simp only [P, indicator_of_notMem hzCL]
  have hqplus : MemLp (fun z => max (q z) 0) p.q (cylinderMeasure E a b) :=
    (LipschitzWith.id.max_const (0 : ℝ)).comp_memLp (max_self 0) hEq.value_memLp
  have hgplus := FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient
    hEq.value_memLp.aestronglyMeasurable hEq.gradient_memLp 0
  have hmP := Wiener.LocalEnergy.Weak.memLp_spatial_zeroExtension hE.measurableSet hED hqplus
  have hmH := Wiener.LocalEnergy.Weak.memLp_spatial_zeroExtension hE.measurableSet hED hgplus
  rw [cylinder_measure_eq_restrict] at hmP hmH
  have hraw : HasEnergyOnOpen p K P H := by
    refine ⟨hmP.aestronglyMeasurable.congr
      ((ae_restrict_mem hK.measurableSet).mono fun z hz => (hPK z hz).symm),
      hmH.aestronglyMeasurable, ?_⟩
    intro V hV hcV α β hαβ hfit
    rcases (closure V).eq_empty_or_nonempty with hVempty | ⟨x, hx⟩
    · have he : V = ∅ := (closure_empty_iff V).mp hVempty
      subst V
      exact Equation.Internal.LocalEnergy.Weak.hasEnergyOn_empty p α β P H
    have hVD : closure V ⊆ D := fun y hy =>
      (hfit (show (y,α) ∈ closure V ×ˢ Icc α β from ⟨hy, le_rfl, hαβ.le⟩)).1
    obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχone⟩ :=
      Analysis.Internal.exists_smooth_compact_cutoff hcV hD hVD
    have hI : Icc α β ⊆ Ioo a b := fun t ht =>
      (hfit (show (x,t) ∈ closure V ×ˢ Icc α β from ⟨hx,ht⟩)).2
    have hcut := Wiener.LocalEnergy.Weak.HasEnergyOn.spatial_mul hE hEb
      (Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEq)
        subset_rfl (Ioo_subset_Icc_self.trans hI)) χ hχ hcχ
    have hcutC : ContinuousOn (fun z : Space n × ℝ => χ z.1 * q z) (closure E ×ˢ Icc α β) :=
      (hχ.continuous.comp continuous_fst).continuousOn.mul
        (hqC.mono (prod_mono subset_rfl (hI.trans Ioo_subset_Icc_self)))
    have hcutSide : ∀ z ∈ frontier E ×ˢ Icc α β, χ z.1 * q z ≤ 0 := by
      intro z hz
      by_cases hzD : z.1 ∈ D
      · exact mul_nonpos_of_nonneg_of_nonpos (hχ01 z.1).1
          (hside z ⟨⟨hz.1,hzD⟩, Ioo_subset_Icc_self (hI hz.2)⟩).le
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hzD (hsχ h)), zero_mul]
    have hExt := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
      (h := Wiener.LocalEnergy.Weak.HasEnergyOn.positivePart_zeroExtension hE hEb
        (subset_univ E) hcut hcutC hcutSide) (subset_univ V) (Subset.rfl : Ioo α β ⊆ Ioo α β)
    have hχV (x : Space n) (hx : x ∈ V) : χ x = 1 :=
      subset_of_mem_nhdsSet hχone (subset_closure hx)
    have hχGV (x : Space n) (hx : x ∈ V) : FunctionSpaces.smoothSpatialGradient χ x = 0 := by
      have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
        eventually_nhdsSet_iff_forall.1 hχone x (subset_closure hx)
      apply PiLp.ext
      intro i
      change fderiv ℝ χ x (FunctionSpaces.Internal.basisVec i) = 0
      rw [he.fderiv_eq, fderiv_const_apply]
      rfl
    have hVM : ∀ᵐ z ∂cylinderMeasure V α β, z ∈ spaceTimeCylinder V α β := by
      rw [cylinder_measure_eq_restrict]
      exact ae_restrict_mem (hV.prod isOpen_Ioo).measurableSet
    refine Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae hExt ?_ ?_
    · filter_upwards [hVM] with z hz
      rw [hPK z (hfit ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩)]
      by_cases he : z.1 ∈ E
      · simp only [indicator_of_mem he, hχV _ hz.1, one_mul]
      · simp only [indicator_of_notMem he]
    · filter_upwards [hVM] with z hz
      by_cases he : z.1 ∈ E
      · simp only [H, indicator_of_mem he, hχV _ hz.1, hχGV _ hz.1, one_mul,
          one_smul, smul_zero, add_zero]
      · simp only [H, indicator_of_notMem he]
  let S := CL ∩ q ⁻¹' Ici 0
  have hS : IsClosed S := hqC.preimage_isClosed_of_isClosed hCL isClosed_Ici
  let V : Bool → Set (Space n × ℝ) := fun j => if j then L else K \ S
  have hVo (j : Bool) : IsOpen (V j) := by cases j; exact hK.sdiff hS; exact hL
  have hVK (j : Bool) : V j ⊆ K := by cases j; exact sdiff_subset; exact hLK
  refine ⟨H, weak_sign_of_open_cover (WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hK hraw MemLp.zero)
    V hVo hVK ?_ ?_⟩
  · intro z hz
    by_cases hzL : z ∈ L
    · exact mem_iUnion.mpr ⟨true, hzL⟩
    · refine mem_iUnion.mpr ⟨false,hz,fun hzS => ?_⟩
      have hfr : z.1 ∈ frontier E := hE.frontier_eq.symm ▸ ⟨hzS.1.1, fun h => hzL ⟨h,hz.2⟩⟩
      exact (not_le_of_gt (hside z ⟨⟨hfr,hz.1⟩,hzS.1.2⟩)) hzS.2
  · intro j φ hφ
    cases j
    · have htest := (stopped_zero_solution p (ν := ν) (Λ := Λ) A (hVo false)).to_super_and_sub.2.2 φ hφ
      simp only [Pi.zero_apply, zero_mul, integral_zero] at htest
      refine (le_of_eq (integral_congr_ae ?_)).trans htest
      filter_upwards [ae_restrict_mem (hVo false).measurableSet] with z hz
      change z ∈ K \ S at hz
      change weakIntegrand A P H φ.val z = weakIntegrand A 0 0 φ.val z
      by_cases hzE : z.1 ∈ E
      · have hzCL : z ∈ CL := ⟨subset_closure hzE, Ioo_subset_Icc_self hz.1.2⟩
        have hqz : q z < 0 := lt_of_not_ge (fun h => hz.2 ⟨hzCL,h⟩)
        simp only [weakIntegrand, P, H, indicator_of_mem hzCL, indicator_of_mem hzE,
          max_eq_right hqz.le, if_neg (not_lt_of_ge hqz.le), Pi.zero_apply]
      · simp only [weakIntegrand, hPK z hz.1, H, indicator_of_notMem hzE, Pi.zero_apply]
    · have htest := (weak_subsolution_with_max (ν := ν) (Λ := Λ) hq
          (stopped_zero_solution p (ν := ν) (Λ := Λ) A hL).to_super_and_sub.2).2 φ hφ
      simp only [Pi.zero_apply, zero_mul, integral_zero] at htest
      refine (le_of_eq (integral_congr_ae ?_)).trans htest
      filter_upwards [ae_restrict_mem (hVo true).measurableSet] with z hz
      change z ∈ L at hz
      change weakIntegrand A P H φ.val z =
        weakIntegrand A (fun y => max (q y) 0) (fun y => if 0 < q y then G y else 0) φ.val z
      simp only [weakIntegrand, P, H, indicator_of_mem hz.1,
        indicator_of_mem (show z ∈ CL from ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩)]

/-- A spatially constant affine function has full energy with zero gradient. -/
private theorem stopped_affine_time_energy {n : ℕ} (p : Exponent)
    {E : Set (Space n)} (hE : IsOpen E) (hEb : Bornology.IsBounded E) (a b s M : ℝ) :
    HasEnergyOn p E a b (fun z => M * (z.2 - s)) 0 := by
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure E a b) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict E).prod (volume.restrict (Ioo a b))))
  let f : ℝ → ℝ := fun t => M * (t - s)
  have hc : Continuous f := continuous_const.mul (continuous_id.sub continuous_const)
  obtain ⟨R, _, hR⟩ := ((isCompact_Icc (a := a) (b := b)).image hc).isBounded.exists_pos_norm_lt
  refine ⟨MemLp.of_bound (hc.comp continuous_snd).aestronglyMeasurable R ?_, MemLp.zero,
    Eventually.of_forall fun t => Equation.Internal.LocalEnergy.Weak.weakGradient_const E (f t)⟩
  rw [cylinder_measure_eq_restrict]
  filter_upwards [ae_restrict_mem (by exact hE.measurableSet.prod measurableSet_Ioo)] with z hz
  exact (hR _ (mem_image_of_mem f (Ioo_subset_Icc_self hz.2))).le

set_option linter.unusedVariables false in
/-- A same-field Dirichlet pulse seeds the lateral trace of the fitted cylinder. -/
theorem _root_.PParabolic.Coefficient.Internal.seed_lateral_barrier {n N : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (lo hi : Fin N → Space n) (hbox : ∀ j i, lo j i < hi j i) (hfaces : ∀ i, Function.Injective (fun js : Fin N × Bool => if js.2 then hi js.1 i else lo js.1 i)) (hconn : IsConnected (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j))) (a b : ℝ) (hab : a < b) (U : Set (Space n × ℝ)) (hU : IsOpen U) (hfit : closure (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b ⊆ U) (u : Space n × ℝ → EReal) (hu : PParabolic.Coefficient.IsSuperparabolic p A U u) (h : Space n × ℝ → ℝ) (δ m : ℝ) (hδ : 0 < δ) (ζ : Space n × ℝ) (r : ℝ) (hr : 0 < r) : let D := (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)); let K := spaceTimeCylinder D a b; let C := closure D ×ˢ Icc a b; let B := parabolicBoundary D a b; ContinuousOn h C → (∀ z ∈ B, (h z : EReal) ≤ u z) → (∀ z ∈ C, (m : EReal) < u z) → ζ ∈ frontier D ×ˢ Icc a b → (∀ z ∈ C ∩ Metric.ball ζ r, ((h ζ - δ/2 : ℝ) : EReal) < u z) → ∃ v : Space n × ℝ → ℝ, ContinuousOn v C ∧ PParabolic.Coefficient.IsWeakSubsolution p A K v ∧ (∀ z ∈ C, (v z : EReal) ≤ u z) ∧ h ζ-δ < v ζ := by
  classical
  intro D K C B _ _ hm hζ hmargin
  have hD : IsOpen D := isOpen_iUnion fun j =>
    Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j)
  have hK : IsOpen K := hD.prod isOpen_Ioo
  by_cases hmhigh : h ζ - δ < m
  · exact ⟨fun _ => m, continuousOn_const,
      ⟨0, (by
        simpa only [Pi.zero_apply, zero_add] using
          ((stopped_zero_solution p (ν := ν) (Λ := Λ) A hK).add_const m).to_super_and_sub.2)⟩,
      fun z hz => (hm z hz).le, hmhigh⟩
  let k := h ζ - 3 * δ / 4 - m
  have hk : 0 < k := by dsimp [k]; linarith only [le_of_not_gt hmhigh, hδ]
  let M := 2 * k / r
  have hM : 0 < M := by dsimp [M]; positivity
  have hMr : M * (r / 2) = k := by
    dsimp [M]
    field_simp
  let κ := min (r / 4) (δ / (8 * (M + 1)))
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκr : κ < r := (min_le_left _ _).trans_lt (by linarith only [hr])
  have hκδ : M * κ ≤ δ / 8 := by
    have hh := (le_div_iff₀ (show 0 < 8 * (M + 1) by positivity)).mp
      (min_le_right (r / 4) (δ / (8 * (M + 1))))
    change κ * (8 * (M + 1)) ≤ δ at hh
    nlinarith only [hh, hκ]
  let s := ζ.2 - κ
  let c₀ := -1 - M * (b - a)
  have hsζ : s < ζ.2 := sub_lt_self _ hκ
  have hsb : s < b := hsζ.trans_le hζ.2.2
  have hc₀ : c₀ < 0 := by
    dsimp [c₀]
    linarith only [mul_nonneg hM.le (sub_nonneg.mpr hab.le)]
  obtain ⟨E, ρ, hE, hEb, hEL, hED, hEr, hρ, hnear⟩ :=
    stopped_fitted_neighborhood hn lo hi hbox hfaces (x := ζ.1) (half_pos hr)
  let L := spaceTimeCylinder E a b
  let CL := closure E ×ˢ Icc a b
  let BL := parabolicBoundary E a b
  have hL : IsOpen L := hE.prod isOpen_Ioo
  have hCL : IsClosed CL := isClosed_closure.prod isClosed_Icc
  have hnearC : closure D ∩ Metric.ball ζ.1 ρ ⊆ closure E := by
    rintro x ⟨hxD,hxρ⟩
    rw [Metric.mem_closure_iff] at hxD ⊢
    intro ε hε
    have hgap : 0 < ρ - dist x ζ.1 := sub_pos.mpr hxρ
    obtain ⟨y, hyD, hyd⟩ := hxD (min ε (ρ - dist x ζ.1)) (lt_min hε hgap)
    refine ⟨y,hnear ⟨hyD,?_⟩, hyd.trans_le (min_le_left _ _)⟩
    have hyd' := hyd.trans_le (min_le_right _ _)
    change dist y ζ.1 < ρ
    calc
      dist y ζ.1 ≤ dist y x + dist x ζ.1 := dist_triangle _ _ _
      _ < ρ := by rw [dist_comm y x]; linarith only [hyd']
  have hζE : ζ.1 ∈ frontier E := by
    rw [hE.frontier_eq]
    refine ⟨hnearC ⟨frontier_subset_closure hζ.1, Metric.mem_ball_self hρ⟩, ?_⟩
    intro hz
    exact (hD.frontier_eq ▸ hζ.1).2 (hED hz)
  have hζBL : ζ ∈ BL := Or.inr ⟨hζE, hζ.2⟩
  have hζCL : ζ ∈ CL := ⟨frontier_subset_closure hζE, hζ.2⟩
  obtain ⟨χ, hχ, _, hsχ, hχ01, hχone⟩ := Analysis.Internal.exists_smooth_compact_cutoff
    (isCompact_singleton (x := ζ)) Metric.isOpen_ball
    (singleton_subset_iff.mpr (Metric.mem_ball_self (lt_min hρ hκ)))
  let F (z : Space n × ℝ) := c₀ + (k - c₀) * χ z
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_const.add (contDiff_const.mul hχ)
  have hFζ : F ζ = k := by
    dsimp only [F]
    rw [hχone.self_of_nhdsSet ζ (mem_singleton _), mul_one, add_sub_cancel]
  have hFcap (z : Space n × ℝ) : F z ≤ k := by
    have hc := mul_le_mul_of_nonneg_left (hχ01 z).2 (sub_nonneg.mpr (hc₀.le.trans hk.le))
    dsimp only [F]
    linarith only [hc]
  have hFside (z : Space n × ℝ) (hz : z.1 ∉ Metric.ball ζ.1 ρ) : F z = c₀ := by
    have hχz : χ z = 0 := image_eq_zero_of_notMem_tsupport fun hx =>
      hz ((show dist z.1 ζ.1 ≤ dist z ζ by rw [Prod.dist_eq]; exact le_max_left _ _).trans_lt ((hsχ hx).trans_le (min_le_left _ _)))
    simp only [F, hχz, mul_zero, add_zero]
  have hFearly (z : Space n × ℝ) (hz : z.2 ≤ s) : F z = c₀ := by
    have hχz : χ z = 0 := image_eq_zero_of_notMem_tsupport fun hx => by
      have hd := (show dist z.2 ζ.2 ≤ dist z ζ by rw [Prod.dist_eq]; exact le_max_right _ _).trans_lt ((hsχ hx).trans_le (min_le_right _ _))
      rw [Real.dist_eq, abs_lt] at hd
      dsimp only [s] at hz
      linarith only [hd.1,hz]
    simp only [F, hχz, mul_zero, add_zero]
  let b' := b + 1
  have hbb' : b < b' := lt_add_one b
  have hab' := hab.trans hbb'
  obtain ⟨P, Uq, Q, G, _, henergy, hae, htrace, _⟩ :=
    stopped_smooth_lift_family hn p hp ν Λ ν₁ A E hE hEb hEL a b hab b' hbb'
      (fun _ => F) F (fun _ => hF) hF.continuous.continuousOn (by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        exact Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε)
  let q := Q 0
  let J := G 0
  have hqC : ContinuousOn q CL := (htrace 0).1
  have hqBd : EqOn q F BL := (htrace 0).2
  have hLL' : L ⊆ spaceTimeCylinder E a b' :=
    prod_mono subset_rfl (Ioo_subset_Ioo_right hbb'.le)
  have hleμ := Measure.restrict_mono_set (volume : Measure (Space n × ℝ)) hLL'
  have hqae : q =ᵐ[volume.restrict L] Uq 0 := ae_mono hleμ (hae 0)
  have hq : PParabolic.Coefficient.IsWeakSolutionWith p A L q J := by
    have hsol := (henergy 0).1.restrict hL hLL'
    refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hL
      (Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hsol.1.rawEnergy hqae.symm) MemLp.zero,
      fun φ => ?_⟩
    refine (integral_congr_ae ?_).trans (hsol.2 φ)
    filter_upwards [hqae] with z hz
    simp only [weakIntegrand, hz, J]
  have hEq : HasEnergyOn p E a b q J := by
    have hfull := (stopped_dirichlet_path_binding hn p hp (ν := ν) (Λ := Λ) A hE hEb
      hab' ⟨univ, isOpen_univ, subset_univ _, hF.contDiffOn⟩ (henergy 0).1 (henergy 0).2.1
      (P 0) (henergy 0).2.2.1).1
    have hshort := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
      (h := hfull) (Subset.rfl : E ⊆ E) (Ioo_subset_Ioo_right hbb'.le)
    exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae hshort
      (cylinder_measure_eq_restrict E a b ▸ hqae.symm) EventuallyEq.rfl
  have hqUpper (z : Space n × ℝ) (hz : z ∈ CL) : q z ≤ k :=
    stopped_dirichlet_closed_order hn p hp ν Λ ν₁ A hE hEb hab q (fun _ => k)
      hqC continuousOn_const ⟨J,hq⟩
      ⟨0, by simpa only [Pi.zero_apply, zero_add] using
        (stopped_zero_solution p (ν := ν) (Λ := Λ) A hL).add_const k⟩
      (fun y hy => (hqBd hy).le.trans (hFcap y)) z hz
  have hqEarly (z : Space n × ℝ) (hz : z ∈ CL) (ht : z.2 < s) : q z ≤ c₀ := by
    have has : a < s := hz.2.1.trans_lt ht
    have hLs : IsOpen (spaceTimeCylinder E a s) := hE.prod isOpen_Ioo
    have hss : spaceTimeCylinder E a s ⊆ L := prod_mono subset_rfl (Ioo_subset_Ioo_right hsb.le)
    have hCs : closure E ×ˢ Icc a s ⊆ CL := prod_mono subset_rfl (Icc_subset_Icc_right hsb.le)
    have hBs : parabolicBoundary E a s ⊆ BL :=
      union_subset_union Subset.rfl (prod_mono subset_rfl (Icc_subset_Icc_right hsb.le))
    refine stopped_dirichlet_closed_order hn p hp ν Λ ν₁ A hE hEb has q (fun _ => c₀)
      (hqC.mono hCs) continuousOn_const ⟨J,hq.restrict hLs hss⟩
      ⟨0, by simpa only [Pi.zero_apply, zero_add] using
        (stopped_zero_solution p (ν := ν) (Λ := Λ) A hLs).add_const c₀⟩ ?_
      z ⟨hz.1,hz.2.1,ht.le⟩
    intro y hy
    have hys : y.2 ≤ s := hy.elim
      (fun h => (show y.2 = a from h.2).trans_le has.le) (fun h => h.2.2)
    exact ((hqBd (hBs hy)).trans (hFearly y hys)).le
  let qShift (z : Space n × ℝ) := q z - M * (z.2 - s)
  have hqShiftC : ContinuousOn qShift CL := hqC.sub
    (continuous_const.mul (continuous_snd.sub continuous_const)).continuousOn
  have hqShift : PParabolic.Coefficient.IsWeakSubsolutionWith p A L qShift J :=
    stopped_subtract_time_penalty (ν := ν) (Λ := Λ) hq s M hM.le
  have hEqShift : HasEnergyOn p E a b qShift J := by
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub
      hE hEb hEq (stopped_affine_time_energy p hE hEb a b s M)
  have hlow (z : Space n × ℝ) (ha : a ≤ z.2) (hqz : q z ≤ c₀) : qShift z < 0 := by
    have hbnd := mul_nonneg hM.le (show 0 ≤ (b - a) + (z.2 - s) by
      linarith only [ha, hsb])
    dsimp only [qShift, c₀] at hqz ⊢
    linarith only [hbnd,hqz]
  have hside (z : Space n × ℝ) (hz : z ∈ frontier E ×ˢ Icc a b)
      (hzρ : z.1 ∉ Metric.ball ζ.1 ρ) : qShift z < 0 :=
    hlow z hz.2.1 ((hqBd (Or.inr hz)).trans (hFside z hzρ)).le
  have hpaste := stopped_relative_positive_paste (ν := ν) (Λ := Λ) hD hE hEb hED
    hqShift hEqShift hqShiftC (fun z hz => hside z ⟨hz.1.1,hz.2⟩ (fun h =>
      (hE.frontier_eq ▸ hz.1.1).2 (hnear ⟨hz.1.2,h⟩)))
  let v (z : Space n × ℝ) := CL.indicator (fun z => max (qShift z) 0) z + m
  refine ⟨v, ?_, hpaste.add_const m, ?_, ?_⟩
  · have hmax : ContinuousOn (fun z => max (qShift z) 0) CL :=
      continuous_max.comp_continuousOn (hqShiftC.prodMk continuousOn_const)
    have hshift : ContinuousOn (fun z => max (qShift z) 0 + m) CL :=
      hmax.add (continuousOn_const : ContinuousOn (fun _ : Space n × ℝ => m) CL)
    have hcontL : ContinuousOn v CL :=
      hshift.congr fun z hz => by simp only [v, indicator_of_mem hz]
    have hcomp : ContinuousOn v (closure (C \ CL)) := by
      apply (continuousOn_const : ContinuousOn (fun _ : Space n × ℝ => m) _).congr
      intro z hz
      by_cases hzL : z ∈ CL
      · have ho (W : Set (Space n)) (hW : IsOpen W) (hzW : z.1 ∈ W)
            (hWsub : C ∩ (W ×ˢ (univ : Set ℝ)) ⊆ CL) : False := by
          have hd : Disjoint (W ×ˢ (univ : Set ℝ)) (C \ CL) :=
            Set.disjoint_left.mpr fun y hy hy' => hy'.2 (hWsub ⟨hy'.1,hy⟩)
          exact (Set.disjoint_left.mp (hd.closure_right (hW.prod isOpen_univ)))
            ⟨hzW, mem_univ _⟩ hz
        have hzE : z.1 ∉ E := fun he => ho E hE he (fun y hy =>
          ⟨subset_closure hy.2.1,hy.1.2⟩)
        have hzρ : z.1 ∉ Metric.ball ζ.1 ρ := fun he => ho _ Metric.isOpen_ball he (fun y hy =>
          ⟨hnearC ⟨hy.1.1,hy.2.1⟩,hy.1.2⟩)
        have hzfr : z.1 ∈ frontier E := hE.frontier_eq.symm ▸ ⟨hzL.1,hzE⟩
        simp only [v, indicator_of_mem hzL, max_eq_right (hside z ⟨hzfr,hzL.2⟩ hzρ).le, zero_add]
      · simp only [v, indicator_of_notMem hzL, zero_add]
    refine (hcontL.union_of_isClosed hcomp hCL isClosed_closure).mono ?_
    intro z hz
    by_cases hzL : z ∈ CL
    · exact Or.inl hzL
    · exact Or.inr (subset_closure ⟨hz,hzL⟩)
  · intro z hz
    by_cases hzL : z ∈ CL
    · by_cases hpre : z.2 < s
      · have hn := hlow z hzL.2.1 (hqEarly z hzL hpre)
        simpa only [v, indicator_of_mem hzL, max_eq_right hn.le, zero_add] using (hm z hz).le
      · by_cases hlate : ζ.2 + r / 2 ≤ z.2
        · have hbnd := mul_le_mul_of_nonneg_left (show r / 2 ≤ z.2 - s by
            linarith only [hsζ,hlate]) hM.le
          rw [hMr] at hbnd
          have hn : qShift z ≤ 0 := sub_nonpos.mpr ((hqUpper z hzL).trans hbnd)
          simpa only [v, indicator_of_mem hzL, max_eq_right hn, zero_add] using (hm z hz).le
        · have hzb : z ∈ Metric.ball ζ r := by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
            have hsp : dist z.1 ζ.1 < r / 2 := hEr hzL.1
            dsimp only [s] at hpre
            exact ⟨hsp.trans (half_lt_self hr),
              by linarith only [le_of_not_gt hpre,hκr],
              by linarith only [lt_of_not_ge hlate,hr]⟩
          have hqcap : qShift z ≤ k :=
            (sub_le_self _ (mul_nonneg hM.le (sub_nonneg.mpr (le_of_not_gt hpre)))).trans
              (hqUpper z hzL)
          have hv : v z ≤ h ζ - δ / 2 := by
            simp only [v, indicator_of_mem hzL]
            have hbnd := max_le hqcap hk.le
            dsimp only [k] at hbnd
            linarith only [hbnd, hδ]
          exact (EReal.coe_le_coe_iff.mpr hv).trans (hmargin z ⟨hz,hzb⟩).le
    · simpa only [v, indicator_of_notMem hzL, zero_add] using (hm z hz).le
  · have hval : qShift ζ = k - M * κ := by
      simp only [qShift, (hqBd hζBL).trans hFζ, s]
      congr 1
      ring
    simp only [v, indicator_of_mem hζCL]
    calc
      h ζ - δ < qShift ζ + m := by
        rw [hval]
        dsimp only [k]
        linarith only [hκδ, hδ]
      _ ≤ max (qShift ζ) 0 + m := by
        linarith only [le_max_left (qShift ζ) 0]

end LateralSeed

set_option linter.unusedVariables false in
/-- Assemble the fitted lower seed from a finite cover of the parabolic boundary. -/
theorem _root_.PParabolic.Coefficient.Internal.fitted_finite_union_seed {n N : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (lo hi : Fin N → Space n) (hbox : ∀ j i, lo j i < hi j i) (hfaces : ∀ i, Function.Injective (fun js : Fin N × Bool => if js.2 then hi js.1 i else lo js.1 i)) (hconn : IsConnected (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j))) (a b : ℝ) (hab : a < b) (U : Set (Space n × ℝ)) (hU : IsOpen U) (hfit : closure (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b ⊆ U) (u : Space n × ℝ → EReal) (hu : PParabolic.Coefficient.IsSuperparabolic p A U u) (h : Space n × ℝ → ℝ) : let D := (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)); let K := spaceTimeCylinder D a b; let C := closure D ×ˢ Icc a b; let B := parabolicBoundary D a b; (∀ z ∈ C, (⊥ : EReal) < u z) → ContinuousOn h C → (∀ z ∈ B, (h z : EReal) ≤ u z) → ∀ δ : ℝ, 0 < δ → ∃ v : Space n × ℝ → ℝ, ContinuousOn v C ∧ PParabolic.Coefficient.IsWeakSubsolution p A K v ∧ (∀ z ∈ C, (v z : EReal) ≤ u z) ∧ ∀ z ∈ B, h z - δ ≤ v z := by
  classical
  intro D K C B hbot hh hb δ hδ
  have hD : IsOpen D := isOpen_iUnion fun j =>
    Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j)
  have hDb : Bornology.IsBounded D := Bornology.isBounded_iUnion.mpr fun j =>
    (Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset
      subset_closure
  have hC : IsCompact C := hDb.isCompact_closure.prod isCompact_Icc
  have hBC : B ⊆ C := union_subset
    (prod_mono subset_rfl (singleton_subset_iff.mpr ⟨le_rfl, hab.le⟩))
    (prod_mono frontier_subset_closure subset_rfl)
  have hB : IsCompact B := hC.of_isClosed_subset
    ((isClosed_closure.prod isClosed_singleton).union (isClosed_frontier.prod isClosed_Icc)) hBC
  have hls : LowerSemicontinuousOn u C := hu.2.1.mono hfit
  have hfloor : ∃ m : ℝ, ∀ z ∈ C, (m : EReal) < u z := by
    rcases C.eq_empty_or_nonempty with hc | hc
    · exact ⟨0, by simp only [hc, mem_empty_iff_false, false_implies, implies_true]⟩
    · obtain ⟨z, hz, hzmin⟩ := hls.exists_isMinOn hc hC
      obtain ⟨m, _, hm⟩ := EReal.exists_between_coe_real (hbot z hz)
      exact ⟨m, fun y hy => hm.trans_le (hzmin hy)⟩
  obtain ⟨m, hm⟩ := hfloor
  have hbarrier (ζ : B) : ∃ v : Space n × ℝ → ℝ,
      ContinuousOn v C ∧ PParabolic.Coefficient.IsWeakSubsolution p A K v ∧
        (∀ z ∈ C, (v z : EReal) ≤ u z) ∧ h ζ - δ < v ζ := by
    have hstrict : ((h ζ - δ / 2 : ℝ) : EReal) < u ζ :=
      (EReal.coe_lt_coe (sub_lt_self _ (half_pos hδ))).trans_le (hb ζ ζ.2)
    obtain ⟨O, hO, hOeq⟩ := (lowerSemicontinuousOn_iff_preimage_Ioi.mp hls) _
    have hζO : ζ.val ∈ O := (show ζ.val ∈ C ∩ O from
      hOeq ▸ ⟨hBC ζ.2, hstrict⟩).2
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO ζ hζO
    have hmargin (s : ℝ) (hs : s ≤ r) :
        ∀ z ∈ C ∩ Metric.ball ζ.val s, ((h ζ - δ / 2 : ℝ) : EReal) < u z :=
      fun z hz => (show z ∈ C ∩ u ⁻¹' Ioi _ from
        hOeq.symm ▸ ⟨hz.1, hrO (Metric.ball_subset_ball hs hz.2)⟩).2
    by_cases hζside : ζ.val ∈ frontier D ×ˢ Icc a b
    · exact seed_lateral_barrier hn p hp ν Λ ν₁ A lo hi hbox hfaces hconn
        a b hab U hU hfit u hu h δ m hδ ζ r hr hh hb hm hζside (hmargin r le_rfl)
    · have hζbottom : ζ.val ∈ closure D ×ˢ {a} := ζ.2.resolve_right hζside
      have hζD : ζ.val.1 ∈ D := by
        by_contra hout
        exact hζside ⟨hD.frontier_eq.symm ▸ ⟨hζbottom.1, hout⟩, (hBC ζ.2).2⟩
      obtain ⟨s, hs, hsD⟩ := Metric.isOpen_iff.mp hD ζ.val.1 hζD
      let q := min r (s / 2)
      have hq : 0 < q := lt_min hr (half_pos hs)
      have hqD : closure (Metric.ball ζ.val.1 q) ⊆ D :=
        Metric.closure_ball_subset_closedBall.trans
          ((Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hs))).trans hsD)
      exact seed_interior_bottom_barrier hn p hp ν Λ ν₁ A lo hi hbox hfaces hconn
        a b hab U hU hfit u hu h δ m hδ ζ q hq hh hb hm ⟨hζD, hζbottom.2⟩ hqD
        (hmargin q (min_le_left _ _))
  choose f hf using hbarrier
  have hrel (ζ : B) : IsOpen {z : B | h z - δ < f ζ z} :=
    isOpen_lt ((hh.mono hBC).domRestrict.sub continuous_const) ((hf ζ).1.mono hBC).domRestrict
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun ζ : B => {z : B | h z - δ < f ζ z}) hrel (by
      intro z _
      exact mem_iUnion.mpr ⟨z, (hf z).2.2.2⟩)
  let g (j : ℕ) : Space n × ℝ → ℝ :=
    if hj : j < s.card then f (s.equivFin.symm ⟨j, hj⟩).val else fun _ => m
  have hg (j : ℕ) : ContinuousOn (g j) C ∧
      PParabolic.Coefficient.IsWeakSubsolution p A K (g j) ∧
      ∀ z ∈ C, (g j z : EReal) ≤ u z := by
    by_cases hj : j < s.card
    · simp only [g, dif_pos hj]
      exact ⟨(hf _).1, (hf _).2.1, (hf _).2.2.1⟩
    · simp only [g, dif_neg hj]
      refine ⟨continuousOn_const, ⟨0, ?_⟩, fun z hz => (hm z hz).le⟩
      have hK : IsOpen K := hD.prod isOpen_Ioo
      simpa only [Pi.zero_apply, zero_add] using
        ((stopped_zero_solution p (ν := ν) (Λ := Λ) A hK).add_const m).to_super_and_sub.2
  let I := Finset.range (s.card + 1)
  have hI : I.Nonempty := ⟨s.card, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  let v (z : Space n × ℝ) := I.sup' hI (fun j => g j z)
  have hvC : ContinuousOn v C := by
    have hc : ContinuousOn (I.sup' hI g) C := by
      exact Finset.sup'_induction hI g (p := fun w => ContinuousOn w C)
        (fun _ h₁ _ h₂ => h₁.sup' h₂) (fun j _ => (hg j).1)
    convert hc using 1
    exact funext fun z => (Finset.sup'_apply hI g z).symm
  have hKC : K ⊆ C := prod_mono subset_closure Ioo_subset_Icc_self
  have hvK : PParabolic.Coefficient.IsWeakSubsolution p A K v :=
    (finite_weak_subsolution_maxima hn p hp ν Λ ν₁ A K g I hI
      (fun j _ => ⟨(hg j).1.mono hKC, (hg j).2.1⟩)).2
  refine ⟨v, hvC, hvK, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hI (fun j => g j z)
    change ((I.sup' hI (fun j => g j z) : ℝ) : EReal) ≤ u z
    rw [hj]
    exact (hg j).2.2 z hz
  · intro z hz
    obtain ⟨ζ, hζ, hcover⟩ := mem_iUnion₂.mp (hs (mem_univ (⟨z, hz⟩ : B)))
    let j := s.equivFin ⟨ζ, hζ⟩
    have hj : j.val ∈ I := Finset.mem_range.mpr (j.isLt.trans (Nat.lt_succ_self _))
    have hgval : g j.val z = f ζ z := by
      simp only [g, dif_pos j.isLt]
      exact congrArg (fun x : s => f x.val z) (s.equivFin.symm_apply_apply ⟨ζ, hζ⟩)
    refine (show h z - δ < f ζ z from hcover).le.trans ?_
    simpa only [hgval] using Finset.le_sup' (fun k => g k z) hj

section SchwarzLimit

open PParabolic.Coefficient (WeakData weakIntegrand)

private theorem stopped_box_dirichlet {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (lo hi : Space n) (hbox : ∀ i, lo i < hi i) {a b : ℝ} (hab : a < b)
    (v : Space n × ℝ → ℝ) :
    let E := Analysis.Comparison.spatialBox lo hi
    ContinuousOn v (closure E ×ˢ Icc a b) →
      ∃ q : Space n × ℝ → ℝ, ContinuousOn q (closure E ×ˢ Icc a b) ∧
        PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder E a b) q ∧
        EqOn q v (parabolicBoundary E a b) := by
  intro E hv
  have hE : IsOpen E := Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hEb : Bornology.IsBounded E :=
    (Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset
      subset_closure
  have hfaces (k : Fin n) : Function.Injective (fun js : Fin 1 × Bool =>
      if js.2 then hi k else lo k) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    refine Prod.ext (Subsingleton.elim _ _) ?_
    cases x <;> cases y <;> simp_all [ne_of_lt (hbox k), ne_of_gt (hbox k)]
  have hEL : Analysis.HasLipschitzBoundary E := by
    simpa only [iUnion_const] using
      (Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn
        (fun _ : Fin 1 => lo) (fun _ => hi) (fun _ => hbox) hfaces)
  let B := parabolicBoundary E a b
  have hBC : B ⊆ closure E ×ˢ Icc a b := union_subset
    (prod_mono subset_rfl (singleton_subset_iff.mpr ⟨le_rfl, hab.le⟩))
    (prod_mono frontier_subset_closure subset_rfl)
  let f : C(B, ℝ) := ⟨fun z => v z, (hv.mono hBC).domRestrict⟩
  obtain ⟨q, hqC, hq, htrace, _⟩ :=
    (stopped_dirichlet_limit hn p hp ν Λ ν₁ A E hE hEb hEL a b hab).1 f
  exact ⟨q, hqC, hq, fun z hz => htrace ⟨z, hz⟩⟩

private theorem stopped_update_order {n : ℕ} {p : Exponent}
    {A : StructureOperator n} {U : Set (Space n × ℝ)} {u : Space n × ℝ → EReal}
    (hu : PParabolic.Coefficient.IsSuperparabolic p A U u)
    (lo hi : Space n) (hbox : ∀ i, lo i < hi i) {a b : ℝ} (hab : a < b)
    (v q : Space n × ℝ → ℝ) :
    let E := Analysis.Comparison.spatialBox lo hi
    let Cₑ := closure E ×ˢ Icc a b
    Cₑ ⊆ U → ContinuousOn q Cₑ →
      PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder E a b) q →
      EqOn q v (parabolicBoundary E a b) →
      (∀ z ∈ Cₑ, z.2 < b → (v z : EReal) ≤ u z) →
      ∀ z ∈ Cₑ, z.2 < b → (q z : EReal) ≤ u z := by
  intro E Cₑ hfit hqC hq hqv hv z hz hzb
  have hE : IsOpen E := Equation.Internal.Comparison.spatialBox_isOpen lo hi
  by_cases hzB : z ∈ parabolicBoundary E a b
  · rw [hqv hzB]
    exact hv z hz hzb
  have hzE : z.1 ∈ E := by
    by_contra hn
    exact hzB (Or.inr ⟨hE.frontier_eq.symm ▸ ⟨hz.1, hn⟩, hz.2⟩)
  have hza : a < z.2 := lt_of_le_of_ne hz.2.1 fun heq => hzB (Or.inl ⟨hz.1, heq.symm⟩)
  obtain ⟨c, hzc, hcb⟩ := exists_between hzb
  have hac := hza.trans hzc
  have hboxEq := Analysis.Comparison.comparisonBox_eq_spaceTimeCylinder lo hi a c
  have hcl : closure (Analysis.Comparison.comparisonBox lo hi a c) = closure E ×ˢ Icc a c := by
    rw [hboxEq, spaceTimeCylinder, closure_prod_eq, closure_Ioo hac.ne]
  have hCC : closure (Analysis.Comparison.comparisonBox lo hi a c) ⊆ Cₑ :=
    hcl ▸ prod_mono subset_rfl (Icc_subset_Icc_right hcb.le)
  have hsub : spaceTimeCylinder E a c ⊆ spaceTimeCylinder E a b :=
    prod_mono subset_rfl (Ioo_subset_Ioo_right hcb.le)
  have hQ : IsOpen (spaceTimeCylinder E a c) := hE.prod isOpen_Ioo
  have hsolve : PParabolic.Coefficient.IsParabolic p A
      (Analysis.Comparison.comparisonBox lo hi a c) q := by
    rw [hboxEq]
    exact ⟨hqC.mono (prod_mono subset_closure (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc_right hcb.le))), hq.restrict hQ hsub⟩
  have hord : ∀ y ∈ Analysis.Comparison.comparisonBoundary lo hi a c, (q y : EReal) ≤ u y := by
    rw [comparisonBoundary_eq_parabolicBoundary]
    intro y hy
    rcases hy with hbottom | hside
    · have hya : y.2 = a := hbottom.2
      rw [hqv (Or.inl hbottom)]
      exact hv y ⟨hbottom.1, hya.symm ▸ ⟨le_rfl, hab.le⟩⟩ (hya.symm ▸ hab)
    · have hyt : y.2 ∈ Icc a b := Icc_subset_Icc_right hcb.le hside.2
      rw [hqv (Or.inr ⟨hside.1, hyt⟩)]
      exact hv y ⟨frontier_subset_closure hside.1, hyt⟩ (hside.2.2.trans_lt hcb)
  exact hu.2.2.2.2 lo hi a c hbox hac (hCC.trans hfit) q (hqC.mono hCC) hsolve hord z
    (hboxEq ▸ ⟨hzE, hza, hzc⟩)

private theorem stopped_family_limit_continuous {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (V : Set (Space n × ℝ)) (hV : IsOpen V) (R : ℝ) (v : ℕ → Space n × ℝ → ℝ)
    (w : Space n × ℝ → ℝ)
    (hc : ∀ j, ContinuousOn (v j) V)
    (hs : ∀ j, PParabolic.Coefficient.IsWeakSolution p A V (v j))
    (hcap : ∀ j z, z ∈ V → -R ≤ v j z ∧ v j z ≤ R)
    (hlim : ∀ z ∈ V, Tendsto (fun j => v j z) atTop (𝓝 (w z))) :
    ContinuousOn w V := by
  intro z hz
  obtain ⟨s, hs₀, hsV⟩ := Metric.isOpen_iff.mp hV z hz
  let Q := Metric.closedBall z (s / 2)
  have hQV : Q ⊆ V := (Metric.closedBall_subset_ball (half_lt_self hs₀)).trans hsV
  have hzQ : z ∈ Q := Metric.mem_closedBall_self (half_pos hs₀).le
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨r, hr, hmod⟩ := PParabolic.Coefficient.Internal.sourceFreeFamilyModulus
    hn p hp ν Λ ν₁ (2 * R) V Q hV (isCompact_closedBall _ _) hQV (ε / 2) (half_pos hε)
  refine ⟨min r (s / 2), lt_min hr (half_pos hs₀), fun y hy hyz => ?_⟩
  have hyQ : y ∈ Q := (hyz.trans_le (min_le_right _ _)).le
  have hj (j : ℕ) : dist (v j y) (v j z) ≤ ε / 2 := by
    have hbound : ∀ᵐ x ∂volume.restrict V, v j x + R ∈ Icc 0 (2 * R) :=
      (ae_restrict_mem hV.measurableSet).mono fun x hx =>
        ⟨by linarith only [(hcap j x hx).1], by linarith only [(hcap j x hx).2]⟩
    obtain ⟨q, hqC, hqae, hq⟩ := hmod A (fun x => v j x + R) ((hs j).add_const R) hbound
    have heq : EqOn q (fun x => v j x + R) V :=
      Measure.eqOn_open_of_ae_eq hqae hV hqC ((hc j).add continuousOn_const)
    have hdist := hq y hyQ z hzQ (hyz.trans_le (min_le_left _ _))
    simpa only [heq hy, heq hz, Real.dist_eq, add_sub_add_right_eq_sub] using hdist
  exact (le_of_tendsto' ((hlim y hy).dist (hlim z hz)) hj).trans_lt (half_lt_self hε)

private theorem stopped_solution_congr {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {V : Set (Space n × ℝ)} (hV : IsOpen V) {q w : Space n × ℝ → ℝ}
    (hq : PParabolic.Coefficient.IsWeakSolution p A V q) (heq : EqOn q w V) :
    PParabolic.Coefficient.IsWeakSolution p A V w := by
  obtain ⟨G, hG⟩ := hq
  have hae : q =ᵐ[volume.restrict V] w :=
    (ae_restrict_mem hV.measurableSet).mono fun z hz => heq hz
  refine ⟨G, ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hV
    (Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hG.1.rawEnergy hae) MemLp.zero, fun φ => ?_⟩⟩
  rw [← hG.2 φ]
  exact integral_congr_ae (hae.mono fun z hz => by rw [weakIntegrand, weakIntegrand, hz])

private theorem stopped_equation_of_open_cover {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {K : Set (Space n × ℝ)} {w : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hw : PParabolic.Coefficient.IsWeakSupersolutionWith p A K w G)
    {ι : Type*} (V : ι → Set (Space n × ℝ)) (hV : ∀ j, IsOpen (V j))
    (hVK : ∀ j, V j ⊆ K) (hcover : K ⊆ ⋃ j, V j)
    (hsol : ∀ j, PParabolic.Coefficient.IsWeakSolution p A (V j) w) :
    PParabolic.Coefficient.IsWeakSolutionWith p A K w G := by
  refine PParabolic.Coefficient.IsWeakSolutionWith.of_super_and_sub hw
    (weak_sign_of_open_cover hw.1 V hV hVK hcover ?_)
  intro j φ hφ
  obtain ⟨H, hH⟩ := hsol j
  have hsame := (hw.restrict (hV j) (hVK j)).1.gradient_ae_eq hH.1.coherent
  calc
    (∫ z in V j, weakIntegrand A w G φ.val z) =
        ∫ z in V j, weakIntegrand A w H φ.val z :=
      integral_congr_ae (hsame.mono fun z hz => by simp only [weakIntegrand, hz])
    _ ≤ 0 := by
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using hH.to_super_and_sub.2.2 φ hφ

set_option linter.unusedVariables false in
/-- Cycle the true closed box lifts and identify their limit on each shortened slab. -/
theorem _root_.PParabolic.Coefficient.Internal.fitted_finite_union_limit {n N : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (lo hi : Fin N → Space n) (hbox : ∀ j i, lo j i < hi j i) (hfaces : ∀ i, Function.Injective (fun js : Fin N × Bool => if js.2 then hi js.1 i else lo js.1 i)) (hconn : IsConnected (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j))) (a b : ℝ) (hab : a < b) (U : Set (Space n × ℝ)) (hU : IsOpen U) (hfit : closure (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b ⊆ U) (u : Space n × ℝ → EReal) (hu : PParabolic.Coefficient.IsSuperparabolic p A U u) (h : Space n × ℝ → ℝ) (hN : 0 < N) (δ : ℝ) (hδ : 0 < δ) (v₀ : Space n × ℝ → ℝ) : let D := (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)); let K := spaceTimeCylinder D a b; let C := closure D ×ˢ Icc a b; let B := parabolicBoundary D a b; (∃ M : ℝ, ∀ z ∈ C, u z ≤ (M : EReal)) → ContinuousOn h C → PParabolic.Coefficient.IsWeakSolution p A K h → ContinuousOn v₀ C ∧ PParabolic.Coefficient.IsWeakSubsolution p A K v₀ → (∀ z ∈ C, (v₀ z : EReal) ≤ u z) → (∀ z ∈ B, h z - δ ≤ v₀ z ∧ (h z : EReal) ≤ u z) → ∃ (v : ℕ → Space n × ℝ → ℝ) (w : Space n × ℝ → ℝ), EqOn (v 0) v₀ C ∧ (∀ k, let i : Fin N := ⟨k % N, Nat.mod_lt k hN⟩; let E := Analysis.Comparison.spatialBox (lo i) (hi i); let Cbox := closure E ×ˢ Icc a b; ContinuousOn (v (k+1)) C ∧ PParabolic.Coefficient.IsWeakSubsolution p A K (v (k+1)) ∧ EqOn (v (k+1)) (v k) (B ∪ (C \ Cbox)) ∧ PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder E a b) (v (k+1)) ∧ ∀ z ∈ C, v k z ≤ v (k+1) z) ∧ (∀ k z, z ∈ C → z.2 < b → (v k z : EReal) ≤ u z) ∧ (∀ ρ : ℝ, 0 < ρ → a < b-ρ → TendstoUniformlyOn v w atTop (closure D ×ˢ Icc a (b-ρ))) ∧ PParabolic.Coefficient.IsParabolic p A K w ∧ EqOn w v₀ (B ∩ (Prod.snd ⁻¹' Iio b)) ∧ ∀ z ∈ K, h z-δ ≤ w z ∧ (w z : EReal) ≤ u z := by
  classical
  intro D K C B hM hh hhs hv₀ hv₀u hboundary
  let E (i : Fin N) := Analysis.Comparison.spatialBox (lo i) (hi i)
  let L (i : Fin N) (c : ℝ) := spaceTimeCylinder (E i) a c
  let CE (i : Fin N) (c : ℝ) := closure (E i) ×ˢ Icc a c
  let BE (i : Fin N) (c : ℝ) := parabolicBoundary (E i) a c
  let idx (k : ℕ) : Fin N := ⟨k % N, Nat.mod_lt k hN⟩
  have hE (i : Fin N) : IsOpen (E i) :=
    Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)
  have hEb (i : Fin N) : Bornology.IsBounded (E i) :=
    (Equation.Internal.Comparison.spatialBox_closure_isCompact (lo i) (hi i)).isBounded.subset
      subset_closure
  have hD : IsOpen D := isOpen_iUnion hE
  have hDb : Bornology.IsBounded D := Bornology.isBounded_iUnion.mpr hEb
  have hED (i : Fin N) : E i ⊆ D := subset_iUnion E i
  have hK : IsOpen K := hD.prod isOpen_Ioo
  have hLK (i : Fin N) {c : ℝ} (hc : c ≤ b) : L i c ⊆ K :=
    prod_mono (hED i) (Ioo_subset_Ioo_right hc)
  have hL (i : Fin N) (c : ℝ) : IsOpen (L i c) := (hE i).prod isOpen_Ioo
  have hEC (i : Fin N) {c : ℝ} (hc : c ≤ b) : CE i c ⊆ C :=
    prod_mono (closure_mono (hED i)) (Icc_subset_Icc_right hc)
  have hBC : B ⊆ C := union_subset
    (prod_mono subset_rfl (singleton_subset_iff.mpr ⟨le_rfl, hab.le⟩))
    (prod_mono frontier_subset_closure subset_rfl)
  have hCK : closure K = C := by
    change closure (D ×ˢ Ioo a b) = C
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hKC : K ⊆ C := hCK ▸ subset_closure
  let State := {f : Space n × ℝ → ℝ // ContinuousOn f C ∧
    PParabolic.Coefficient.IsWeakSubsolution p A K f ∧
    ∀ z ∈ C, z.2 < b → (f z : EReal) ≤ u z}
  have hstep (k : ℕ) (s : State) : ∃ t : State,
      EqOn t.val s.val (B ∪ (C \ CE (idx k) b)) ∧
      PParabolic.Coefficient.IsWeakSolution p A (L (idx k) b) t.val ∧
      ∀ z ∈ C, s.val z ≤ t.val z := by
    let i := idx k
    obtain ⟨q, hqC, hq, hqv⟩ := stopped_box_dirichlet hn p hp ν Λ ν₁ A (lo i) (hi i)
      (hbox i) hab s.val (s.2.1.mono (hEC i le_rfl))
    -- Keep the solved value on the entire closed active box.
    let t (z : Space n × ℝ) := if z ∈ CE i b then q z else s.val z
    have htq : EqOn t q (CE i b) := fun z hz => if_pos hz
    obtain ⟨htC, hts, htB, hmono, _⟩ :=
      fitted_poisson_modification hn p hp ν Λ ν₁ A lo hi hbox hfaces a b hab i s.val q
        s.2.1 s.2.2.1 hqC hq hqv
    have htu : ∀ z ∈ C, z.2 < b → (t z : EReal) ≤ u z := by
      intro z hz hzb
      by_cases hzE : z ∈ CE i b
      · rw [htq hzE]
        exact stopped_update_order hu (lo i) (hi i) (hbox i) hab s.val q
          ((hEC i le_rfl).trans hfit) hqC hq hqv (fun y hy => s.2.2.2 y (hEC i le_rfl hy))
          z hzE hzb
      · simpa only [t, if_neg hzE] using s.2.2.2 z hz hzb
    have hLE : L i b ⊆ CE i b := prod_mono subset_closure Ioo_subset_Icc_self
    refine ⟨⟨t, htC, hts, htu⟩, ?_, stopped_solution_congr (ν := ν) (Λ := Λ)
      (hL i b) hq (htq.mono hLE).symm, hmono⟩
    rintro z (hz | hz)
    · exact htB hz
    · exact if_neg hz.2
  choose next hnext using hstep
  let states : ℕ → State := Nat.rec ⟨v₀, hv₀.1, hv₀.2, fun z hz _ => hv₀u z hz⟩ next
  let v (k : ℕ) := (states k).val
  have hvC (k : ℕ) : ContinuousOn (v k) C := (states k).2.1
  have hvs (k : ℕ) : PParabolic.Coefficient.IsWeakSubsolution p A K (v k) :=
    (states k).2.2.1
  have hvu (k : ℕ) (z : Space n × ℝ) (hz : z ∈ C) (ht : z.2 < b) :
      (v k z : EReal) ≤ u z := (states k).2.2.2 z hz ht
  have hcycle (k : ℕ) :
      EqOn (v (k + 1)) (v k) (B ∪ (C \ CE (idx k) b)) ∧
      PParabolic.Coefficient.IsWeakSolution p A (L (idx k) b) (v (k + 1)) ∧
      ∀ z ∈ C, v k z ≤ v (k + 1) z := hnext k (states k)
  have hvB (k : ℕ) : EqOn (v k) v₀ B := by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k hk => exact ((hcycle k).1.mono subset_union_left).trans hk
  have hmono (z : Space n × ℝ) (hz : z ∈ C) : Monotone (fun k => v k z) :=
    monotone_nat_of_le_succ (fun k => (hcycle k).2.2 z hz)
  let f : C(B, ℝ) := ⟨fun z => v₀ z, (hv₀.1.mono hBC).domRestrict⟩
  obtain ⟨H₀, hH₀C, hH₀, hH₀B, _⟩ :=
    (fitted_dirichlet hn p hp ν Λ ν₁ A lo hi hbox hfaces a b hab U hU hfit).1 f
  have hH₀eq : EqOn H₀ v₀ B := fun z hz => hH₀B ⟨z, hz⟩
  obtain ⟨G₀, hG₀⟩ := hH₀
  have hupper (k : ℕ) : ∀ z ∈ C, v k z ≤ H₀ z := by
    obtain ⟨G, hG⟩ := hvs k
    have hord := compactWeakOrder hn p hp ν Λ ν₁ A D hD hDb a b hab (v k) H₀ G G₀
      (Or.inl hG) hG₀ ((hvC k).mono hKC) (hH₀C.mono hKC)
      (Or.inl ⟨hvC k, hH₀C, fun z hz => ((hvB k hz).trans (hH₀eq hz).symm).le⟩)
    intro z hz
    exact le_on_closure hord (hCK.symm ▸ hvC k) (hCK.symm ▸ hH₀C) (hCK.symm ▸ hz)
  let w (z : Space n × ℝ) := ⨆ k, v k z
  have hwlim (z : Space n × ℝ) (hz : z ∈ C) :
      Tendsto (fun k => v k z) atTop (𝓝 (w z)) :=
    tendsto_atTop_ciSup (hmono z hz) ⟨H₀ z, by rintro x ⟨k, rfl⟩; exact hupper k z hz⟩
  have hwle (z : Space n × ℝ) (hz : z ∈ C) : v₀ z ≤ w z ∧ w z ≤ H₀ z := by
    refine ⟨ge_of_tendsto' (hwlim z hz) (fun k => ?_), le_of_tendsto' (hwlim z hz) (fun k => hupper k z hz)⟩
    exact hmono z hz (Nat.zero_le k)
  have hwB : EqOn w v₀ B := fun z hz =>
    le_antisymm ((hwle z (hBC hz)).2.trans (hH₀eq hz).le) (hwle z (hBC hz)).1
  obtain ⟨M, hM⟩ := hM
  have hcompact₀ : IsCompact (v₀ '' C) :=
    (hDb.isCompact_closure.prod isCompact_Icc).image_of_continuousOn hv₀.1
  obtain ⟨r, hr, hcap₀⟩ := hcompact₀.isBounded.exists_pos_norm_lt
  let R := max r M
  have hR : 0 < R := hr.trans_le (le_max_left _ _)
  have hcap (k : ℕ) (z : Space n × ℝ) (hz : z ∈ K) : -R ≤ v k z ∧ v k z ≤ R := by
    have hzC := hKC hz
    have habs : |v₀ z| < r := by
      simpa only [Real.norm_eq_abs] using hcap₀ _ (mem_image_of_mem v₀ hzC)
    have hlo := (abs_lt.mp habs).1
    exact ⟨((neg_le_neg (le_max_left r M)).trans hlo.le).trans (hmono z hzC (Nat.zero_le k)),
      (EReal.coe_le_coe_iff.mp ((hvu k z hzC hz.2.2).trans (hM z hzC))).trans (le_max_right _ _)⟩
  let jbox (i : Fin N) (j : ℕ) : ℕ := j * N + i.val
  have hidx (i : Fin N) (j : ℕ) : idx (jbox i j) = i := by
    apply Fin.ext
    change (j * N + i.val) % N = i.val
    rw [Nat.add_mod, Nat.mul_mod_left]
    simp only [zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt i.isLt
  have hjbox (i : Fin N) : Tendsto (fun j => jbox i j + 1) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_id
    have hj : j * 1 ≤ j * N := Nat.mul_le_mul_left j (Nat.succ_le_of_lt hN)
    simp only [Nat.mul_one] at hj
    exact hj.trans (by dsimp only [jbox]; omega)
  have hbranch (i : Fin N) (j : ℕ) :
      PParabolic.Coefficient.IsWeakSolution p A (L i b) (v (jbox i j + 1)) := by
    simpa only [hidx] using (hcycle (jbox i j)).2.1
  have hwCi (i : Fin N) : ContinuousOn w (L i b) :=
    stopped_family_limit_continuous hn p hp ν Λ ν₁ A (L i b) (hL i b) R
      (fun j => v (jbox i j + 1)) w
      (fun j => (hvC (jbox i j + 1)).mono ((hLK i le_rfl).trans hKC)) (hbranch i)
      (fun j z hz => hcap (jbox i j + 1) z (hLK i le_rfl hz))
      (fun z hz => (hwlim z (hKC (hLK i le_rfl hz))).comp (hjbox i))
  have hwK : ContinuousOn w K := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz.1
    have hzL : z ∈ L i b := ⟨hi, hz.2⟩
    exact ((hwCi i z hzL).continuousAt ((hL i b).mem_nhds hzL)).continuousWithinAt
  have hwShort (c : ℝ) (hac : a < c) (hcb : c < b) :
      ContinuousOn w (closure D ×ˢ Icc a c) := by
    let C' := closure D ×ˢ Icc a c
    have hsub : C' ⊆ C := prod_mono subset_rfl (Icc_subset_Icc_right hcb.le)
    intro z hz
    by_cases hzB : z ∈ B
    · have h₀ : Tendsto v₀ (𝓝[C'] z) (𝓝 (v₀ z)) := (hv₀.1 z (hsub hz)).mono hsub
      have h₁ : Tendsto H₀ (𝓝[C'] z) (𝓝 (H₀ z)) := (hH₀C z (hsub hz)).mono hsub
      rw [← hwB hzB] at h₀
      rw [hH₀eq hzB, ← hwB hzB] at h₁
      have hmem : ∀ᶠ y in 𝓝[C'] z, y ∈ C' := eventually_mem_nhdsWithin
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ h₁
        (hmem.mono fun y hy => (hwle y (hsub hy)).1)
        (hmem.mono fun y hy => (hwle y (hsub hy)).2)
    · have hx : z.1 ∈ D := by
        by_contra hn
        exact hzB (Or.inr ⟨hD.frontier_eq.symm ▸ ⟨hz.1, hn⟩, (hsub hz).2⟩)
      have ht : a < z.2 := lt_of_le_of_ne hz.2.1 fun heq => hzB (Or.inl ⟨hz.1, heq.symm⟩)
      have hzK : z ∈ K := ⟨hx, ht, hz.2.2.trans_lt hcb⟩
      exact ((hwK z hzK).continuousAt (hK.mem_nhds hzK)).continuousWithinAt
  have huni (ρ : ℝ) (hρ : 0 < ρ) (hr : a < b - ρ) :
      TendstoUniformlyOn v w atTop (closure D ×ˢ Icc a (b - ρ)) := by
    have hshort : b - ρ < b := sub_lt_self _ hρ
    have hsub : closure D ×ˢ Icc a (b - ρ) ⊆ C :=
      prod_mono subset_rfl (Icc_subset_Icc_right hshort.le)
    exact finite_union_dini D hDb.isCompact_closure a b hab ρ hρ hr v w
      (fun j => (hvC j).mono hsub) (hwShort _ hr hshort)
      (fun z hz => ⟨hmono z (hsub hz), hwlim z (hsub hz)⟩)
  have hwbox (i : Fin N) (c : ℝ) (hac : a < c) (hcb : c < b) :
      PParabolic.Coefficient.IsWeakSolution p A (L i c) w := by
    have hCE : CE i c ⊆ closure D ×ˢ Icc a c :=
      prod_mono (closure_mono (hED i)) subset_rfl
    have hBE : BE i c ⊆ CE i c := union_subset
      (prod_mono subset_rfl (singleton_subset_iff.mpr ⟨le_rfl, hac.le⟩))
      (prod_mono frontier_subset_closure subset_rfl)
    have hLE : L i c ⊆ CE i c := prod_mono subset_closure Ioo_subset_Icc_self
    have hvlim : TendstoUniformlyOn v w atTop (closure D ×ˢ Icc a c) := by
      have he : b - (b - c) = c := sub_sub_cancel _ _
      simpa only [he] using huni (b - c) (sub_pos.mpr hcb) (he.symm ▸ hac)
    obtain ⟨q, hqC, hq, hqw⟩ := stopped_box_dirichlet hn p hp ν Λ ν₁ A (lo i) (hi i)
      (hbox i) hac w ((hwShort c hac hcb).mono hCE)
    have heq : EqOn q w (L i c) := by
      intro z hz
      have hlim := (hwlim z (hEC i hcb.le (hLE hz))).comp (hjbox i)
      apply tendsto_nhds_unique _ hlim
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hclose := (hjbox i).eventually ((Metric.tendstoUniformlyOn_iff.mp hvlim) (ε / 2) (half_pos hε))
      filter_upwards [hclose] with j hj
      let g := v (jbox i j + 1)
      have hgC : ContinuousOn g (CE i c) := (hvC (jbox i j + 1)).mono (hEC i hcb.le)
      have hg : PParabolic.Coefficient.IsWeakSolution p A (L i c) g :=
        (hbranch i j).restrict (hL i c) (prod_mono subset_rfl (Ioo_subset_Ioo_right hcb.le))
      have hbd (y : Space n × ℝ) (hy : y ∈ BE i c) :
          q y ≤ g y + ε / 2 ∧ g y ≤ q y + ε / 2 := by
        have hdist := hj y (hCE (hBE hy))
        change dist (w y) (g y) < ε / 2 at hdist
        rw [← hqw hy, Real.dist_eq, abs_lt] at hdist
        constructor <;> linarith only [hdist.1, hdist.2]
      have horder := stopped_dirichlet_closed_order hn p hp ν Λ ν₁ A (hE i) (hEb i) hac
      have hqg := horder q (fun y => g y + ε / 2) hqC (hgC.add continuousOn_const)
        hq (hg.add_const _) (fun y hy => (hbd y hy).1) z (hLE hz)
      have hgq := horder g (fun y => q y + ε / 2) hgC (hqC.add continuousOn_const)
        hg (hq.add_const _) (fun y hy => (hbd y hy).2) z (hLE hz)
      change dist (g z) (q z) < ε
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith only [hqg, hgq, hε]
    exact stopped_solution_congr (ν := ν) (Λ := Λ) (hL i c) hq heq
  -- The complemented iterates provide one coherent gradient on the full cylinder.
  let W (z : Space n × ℝ) := R - w z
  let Wj (j : ℕ) (z : Space n × ℝ) := R - v j z
  choose G hG using hvs
  have hWj (j : ℕ) :
      PParabolic.Coefficient.IsWeakSupersolutionWith p A K (Wj j) (-G j) := by
    simpa only [neg_zero] using (hG j).const_sub (ν := ν) (Λ := Λ) R
  have hWcap (j : ℕ) : ∀ᵐ z ∂volume.restrict K, Wj j z ∈ Icc 0 (2 * R) :=
    (ae_restrict_mem hK.measurableSet).mono fun z hz =>
      ⟨sub_nonneg.mpr (hcap j z hz).2, by dsimp only [Wj]; linarith only [(hcap j z hz).1]⟩
  have hWlim : ∀ᵐ z ∂volume.restrict K, Tendsto (fun j => Wj j z) atTop (𝓝 (W z)) :=
    (ae_restrict_mem hK.measurableSet).mono fun z hz =>
      tendsto_const_nhds.sub (hwlim z (hKC hz))
  obtain ⟨H, hH, _, _⟩ := Coefficient.Internal.boundedSupersolutionFluxCompactness
    hn p hp ν Λ ν₁ A K hK (2 * R) (by positivity) Wj (fun j => -G j) W hWj hWcap hWlim
  let V (j : Fin N × Ioo a b) := L j.1 j.2.val
  have hWsol : PParabolic.Coefficient.IsWeakSolutionWith p A K W H := by
    refine stopped_equation_of_open_cover (ν := ν) (Λ := Λ) hH V
      (fun j => hL j.1 j.2.val) (fun j => hLK j.1 j.2.2.2.le) ?_ ?_
    · intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz.1
      obtain ⟨c, hzc, hcb⟩ := exists_between hz.2.2
      exact mem_iUnion.mpr ⟨(i, ⟨c, hz.2.1.trans hzc, hcb⟩), hi, hz.2.1, hzc⟩
    · intro j
      simpa only [W, neg_zero] using
        (hwbox j.1 j.2.val j.2.2.1 j.2.2.2).const_sub (ν := ν) (Λ := Λ) R
  have hws : PParabolic.Coefficient.IsWeakSolution p A K w := by
    exact ⟨-H, by simpa only [W, sub_sub_cancel, neg_zero] using
      hWsol.const_sub (ν := ν) (Λ := Λ) R⟩
  refine ⟨v, w, fun _ _ => rfl, fun k => ⟨hvC (k + 1), (states (k + 1)).2.2.1, (hcycle k).1,
    (hcycle k).2.1, (hcycle k).2.2⟩, hvu, huni, ⟨hwK, hws⟩,
    hwB.mono inter_subset_left, ?_⟩
  intro z hz
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hzc, hcb⟩ := exists_between hz.2.2
    have hac := hz.2.1.trans hzc
    let K' := spaceTimeCylinder D a c
    have hK' : IsOpen K' := hD.prod isOpen_Ioo
    have hK'K : K' ⊆ K := prod_mono subset_rfl (Ioo_subset_Ioo_right hcb.le)
    have hK'C : K' ⊆ closure D ×ˢ Icc a c := prod_mono subset_closure Ioo_subset_Icc_self
    have hC'C : closure D ×ˢ Icc a c ⊆ C := prod_mono subset_rfl (Icc_subset_Icc_right hcb.le)
    have hB'B : parabolicBoundary D a c ⊆ B :=
      union_subset_union subset_rfl (prod_mono subset_rfl (Icc_subset_Icc_right hcb.le))
    obtain ⟨F, hF⟩ := (hhs.restrict hK' hK'K).add_const (-δ)
    obtain ⟨J, hJ⟩ := hws.restrict hK' hK'K
    have hh' : ContinuousOn (fun y => h y + -δ) (closure D ×ˢ Icc a c) :=
      (hh.mono hC'C).add continuousOn_const
    have hbound : ∀ y ∈ parabolicBoundary D a c, h y + -δ ≤ w y := by
      intro y hy
      rw [hwB (hB'B hy), ← sub_eq_add_neg]
      exact (hboundary y (hB'B hy)).1
    have hord := compactWeakOrder hn p hp ν Λ ν₁ A D hD hDb a c hac
      (fun y => h y + -δ) w F J (Or.inr hF) hJ (hh'.mono hK'C) (hwK.mono hK'K)
      (Or.inl ⟨hh', hwShort c hac hcb, hbound⟩) z ⟨hz.1, hz.2.1, hzc⟩
    simpa only [sub_eq_add_neg] using hord
  · have hcoe : Continuous ((↑) : ℝ → EReal) := EReal.continuous_coe_iff.mpr continuous_id
    exact le_of_tendsto' ((hcoe.tendsto (w z)).comp (hwlim z (hKC hz)))
      (fun k => hvu k z (hKC hz) hz.2.2)

end SchwarzLimit

set_option linter.unusedVariables false in
/-- Compare a homogeneous solution on a fitted component with a superparabolic competitor. -/
theorem _root_.PParabolic.Coefficient.Internal.fitted_component_comparison {n N : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (lo hi : Fin N → Space n) (hbox : ∀ j i, lo j i < hi j i) (hfaces : ∀ i, Function.Injective (fun js : Fin N × Bool => if js.2 then hi js.1 i else lo js.1 i)) (hconn : IsConnected (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j))) (a b : ℝ) (hab : a < b) (U : Set (Space n × ℝ)) (hU : IsOpen U) (hfit : closure (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b ⊆ U) (u : Space n × ℝ → EReal) (hu : PParabolic.Coefficient.IsSuperparabolic p A U u) (h : Space n × ℝ → ℝ) : let D := (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)); let K := spaceTimeCylinder D a b; let C := closure D ×ˢ Icc a b; let B := parabolicBoundary D a b; ContinuousOn h C → PParabolic.Coefficient.IsWeakSolution p A K h → (∀ z ∈ B, (h z : EReal) ≤ u z) → ∀ z ∈ K, (h z : EReal) ≤ u z := by
  classical
  intro D K C B hh hsol hb
  obtain ⟨x, hx⟩ := hconn.1
  obtain ⟨j, _⟩ := mem_iUnion.mp hx
  have hN : 0 < N := Nat.zero_lt_of_lt j.isLt
  have hDb : Bornology.IsBounded D := Bornology.isBounded_iUnion.mpr fun i =>
    (Equation.Internal.Comparison.spatialBox_closure_isCompact (lo i) (hi i)).isBounded.subset
      subset_closure
  have hC : IsCompact C := hDb.isCompact_closure.prod isCompact_Icc
  have hCne : C.Nonempty := ⟨(x, a), subset_closure hx, le_rfl, hab.le⟩
  have hBC : B ⊆ C := union_subset
    (prod_mono subset_rfl (singleton_subset_iff.mpr ⟨le_rfl, hab.le⟩))
    (prod_mono frontier_subset_closure subset_rfl)
  obtain ⟨zmax, _, hmax⟩ := hC.exists_isMaxOn hCne hh
  let M := h zmax
  let ucap (z : Space n × ℝ) := min (u z) (M : EReal)
  have hcap (z : Space n × ℝ) : ucap z ≤ (M : EReal) := min_le_right _ _
  have hcapBot (z : Space n × ℝ) (hz : z ∈ U) : (⊥ : EReal) < ucap z :=
    lt_min (bot_lt_iff_ne_bot.mpr (hu.2.2.1 z hz)) (EReal.bot_lt_coe M)
  have hucap : PParabolic.Coefficient.IsSuperparabolic p A U ucap := by
    refine ⟨hU, hu.2.1.inf lowerSemicontinuousOn_const, fun z hz => (hcapBot z hz).ne',
      ?_, ?_⟩
    · intro z hz
      exact subset_closure ⟨hz, ((hcap z).trans_lt (EReal.coe_lt_top M)).ne⟩
    · intro l r s t hbox' hst hfit' q hqC hqpar hqB z hz
      refine le_min (hu.2.2.2.2 l r s t hbox' hst hfit' q hqC hqpar
        (fun y hy => (hqB y hy).trans (min_le_left _ _)) z hz) ?_
      let E := Analysis.Comparison.spatialBox l r
      have hE : IsOpen E := Equation.Internal.Comparison.spatialBox_isOpen l r
      have hEb : Bornology.IsBounded E :=
        (Equation.Internal.Comparison.spatialBox_closure_isCompact l r).isBounded.subset
          subset_closure
      have hboxEq := Analysis.Comparison.comparisonBox_eq_spaceTimeCylinder l r s t
      have hcl : closure (Analysis.Comparison.comparisonBox l r s t) =
          closure E ×ˢ Icc s t := by
        rw [hboxEq, spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
      have hqC' : ContinuousOn q (closure E ×ˢ Icc s t) := hcl ▸ hqC
      obtain ⟨F, hF⟩ := (hboxEq ▸ hqpar).2
      obtain ⟨G, hG⟩ := (Internal.realConstants hn p hp ν Λ ν₁ A
        (spaceTimeCylinder E s t) (hE.prod isOpen_Ioo) M).1.2
      have hqB' : ∀ y ∈ parabolicBoundary E s t, q y ≤ M := by
        intro y hy
        have hy' : y ∈ Analysis.Comparison.comparisonBoundary l r s t :=
          (comparisonBoundary_eq_parabolicBoundary l r s t).symm ▸ hy
        exact EReal.coe_le_coe_iff.mp ((hqB y hy').trans (hcap y))
      exact EReal.coe_le_coe_iff.mpr
        (compactWeakOrder hn p hp ν Λ ν₁ A E hE hEb s t hst q (fun _ => M) F G
          (Or.inr hF) hG (hboxEq ▸ hqpar.1) continuousOn_const
          (Or.inl ⟨hqC', continuousOn_const, hqB'⟩) z (hboxEq ▸ hz))
  have hbcap (z : Space n × ℝ) (hz : z ∈ B) : (h z : EReal) ≤ ucap z :=
    le_min (hb z hz) (EReal.coe_le_coe_iff.mpr (hmax (hBC hz)))
  intro z hz
  by_contra! hlt
  obtain ⟨c, huc, hch⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  let δ := h z - c
  have hδ : 0 < δ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hch)
  obtain ⟨v₀, hvC, hvsub, hvu, hvB⟩ :=
    fitted_finite_union_seed hn p hp ν Λ ν₁ A lo hi hbox hfaces hconn
      a b hab U hU hfit ucap hucap h (fun y hy => hcapBot y (hfit hy)) hh hbcap δ hδ
  obtain ⟨_, w, _, _, _, _, _, _, horder⟩ :=
    fitted_finite_union_limit hn p hp ν Λ ν₁ A lo hi hbox hfaces hconn
      a b hab U hU hfit ucap hucap h hN δ hδ v₀ ⟨M, fun y _ => hcap y⟩ hh hsol
      ⟨hvC, hvsub⟩ hvu (fun y hy => ⟨hvB y hy, hbcap y hy⟩)
  have hcw : c ≤ w z := by
    simpa only [δ, sub_sub_cancel] using (horder z hz).1
  exact huc.not_ge ((EReal.coe_le_coe_iff.mpr hcw).trans
    ((horder z hz).2.trans (min_le_left _ _)))

/-- Transfer the order on a fitted component to the full finite box union. -/
private theorem fitted_union_superparabolic_order {n N : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (lo hi : Fin N → Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun js : Fin N × Bool =>
      if js.2 then hi js.1 i else lo js.1 i))
    (a b : ℝ) (hab : a < b) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → EReal) (hu : PParabolic.Coefficient.IsSuperparabolic p A U u)
    (h : Space n × ℝ → ℝ) :
    let D := ⋃ j, Analysis.Comparison.spatialBox (lo j) (hi j)
    let K := spaceTimeCylinder D a b
    let C := closure D ×ˢ Icc a b
    (C ⊆ U) → ContinuousOn h C → PParabolic.Coefficient.IsWeakSolution p A K h →
      (∀ y ∈ parabolicBoundary D a b, (h y : EReal) ≤ u y) →
      ∀ z ∈ K, (h z : EReal) ≤ u z := by
  classical
  intro D K C hfit hh hsol hb z hz
  obtain ⟨M, E, hDE, hE, hcomp, hsep⟩ :=
    Dirichlet.Internal.Comparison.distinct_box_union_component_geometry lo hi hbox hfaces
  change D = ⋃ k : Fin M, E k at hDE
  have hzD : z.1 ∈ D := hz.1
  obtain ⟨k, hzk⟩ := mem_iUnion.mp (hDE ▸ hzD)
  have hED : E k ⊆ D := hDE.symm ▸ subset_iUnion E k
  have hDopen : IsOpen D :=
    isOpen_iUnion (fun j => Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j))
  have hEopen := (hE k).2.1
  have hfront : frontier (E k) ⊆ frontier D := by
    intro x hx
    refine hDopen.frontier_eq.symm ▸ ⟨closure_mono hED (frontier_subset_closure hx), ?_⟩
    intro hxD
    obtain ⟨l, hxl⟩ := mem_iUnion.mp (hDE ▸ hxD)
    by_cases hkl : k = l
    · subst l
      exact (hEopen.frontier_eq ▸ hx).2 hxl
    · exact Set.disjoint_left.mp (hsep hkl) (frontier_subset_closure hx) (subset_closure hxl)
  have hBE : parabolicBoundary (E k) a b ⊆ parabolicBoundary D a b :=
    union_subset_union (prod_mono (closure_mono hED) Subset.rfl) (prod_mono hfront Subset.rfl)
  let box (j : Fin N) := Analysis.Comparison.spatialBox (lo j) (hi j)
  have hboxPre (j : Fin N) : IsPreconnected (box j) := by
    have hs : box j = univ.pi (fun i => Ioo (lo j i) (hi j i)) := by
      ext x
      exact ⟨fun hx i _ => hx i, fun hx i => hx i (mem_univ i)⟩
    rw [hs]
    exact isPreconnected_univ_pi (fun _ => isPreconnected_Ioo)
  let J := {j : Fin N // box j ⊆ E k}
  let e := Fintype.equivFin J
  let I (j : Fin (Fintype.card J)) : Fin N := (e.symm j).val
  have hI : Function.Injective I := Subtype.val_injective.comp e.symm.injective
  let l := lo ∘ I
  let r := hi ∘ I
  have hUnion : (⋃ j, Analysis.Comparison.spatialBox (l j) (r j)) = E k := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      exact (e.symm j).property hxj
    · intro hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (hED hx)
      have hj : box j ⊆ E k :=
        (hcomp k x hx) ▸ (hboxPre j).subset_connectedComponentIn hxj (subset_iUnion box j)
      let j' : J := ⟨j, hj⟩
      refine mem_iUnion.mpr ⟨e j', ?_⟩
      change x ∈ box (e.symm (e j')).val
      rw [Equiv.symm_apply_apply]
      exact hxj
  have hfaces' (i : Fin n) : Function.Injective
      (fun js : Fin (Fintype.card J) × Bool => if js.2 then r js.1 i else l js.1 i) := by
    intro x y heq
    have hs : (I x.1, x.2) = (I y.1, y.2) := hfaces i heq
    exact Prod.ext (hI (congrArg Prod.fst hs)) (congrArg (fun js : Fin N × Bool => js.2) hs)
  have hCE : closure (E k) ×ˢ Icc a b ⊆ C := prod_mono (closure_mono hED) Subset.rfl
  have hsolE : PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder (E k) a b) h :=
    hsol.restrict (hEopen.prod isOpen_Ioo) (prod_mono hED Subset.rfl)
  have horder := fitted_component_comparison hn p hp ν Λ ν₁ A l r
    (fun j i => hbox (I j) i) hfaces' (hUnion.symm ▸ (hE k).2.2.2) a b hab U hU
    (hUnion.symm ▸ hCE.trans hfit) u hu h
  rw [hUnion] at horder
  exact horder (hh.mono hCE) hsolE (fun y hy => hb y (hBE hy)) z ⟨hzk, hz.2⟩

/-- Solve and compare on the fitted cylinders of the stopped comparison argument. -/
theorem _root_.PParabolic.Coefficient.Internal.stopped_auxiliary_cylinders {n N : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (lo hi : Fin N → Space n) (hbox : ∀ j i, lo j i < hi j i) (hfaces : ∀ i, Function.Injective (fun js : Fin N × Bool => if js.2 then hi js.1 i else lo js.1 i)) (a b : ℝ) (hab : a < b) (U : Set (Space n × ℝ)) (hU : IsOpen U) (hfit : closure (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b ⊆ U) : let D := (⋃ j : Fin N, Analysis.Comparison.spatialBox (lo j) (hi j)); let K := spaceTimeCylinder D a b; let C := closure D ×ˢ Icc a b; let B := parabolicBoundary D a b; ∀ f : C(B, ℝ), ∃ (h : Space n × ℝ → ℝ), ContinuousOn h C ∧ PParabolic.Coefficient.IsWeakSolution p A K h ∧ (∀ z : B, h z.val = f z) ∧ (∀ (g : Space n × ℝ → ℝ), ContinuousOn g C → PParabolic.Coefficient.IsWeakSolution p A K g → (∀ z : B, h z.val ≤ g z.val) → ∀ z ∈ C, h z ≤ g z) ∧ ∀ (up low : Space n × ℝ → EReal), PParabolic.Coefficient.IsSuperparabolic p A U up → PParabolic.Coefficient.IsSubparabolic p A U low → (∀ z : B, (h z.val : EReal) ≤ up z.val ∧ low z.val ≤ (h z.val : EReal)) → ∀ z ∈ K, low z ≤ (h z : EReal) ∧ (h z : EReal) ≤ up z := by
  intro D K C B f
  obtain ⟨hexists, horder⟩ := fitted_dirichlet hn p hp ν Λ ν₁ A lo hi hbox hfaces a b hab U hU hfit
  obtain ⟨h, hh, hsol, htrace, _⟩ := hexists f
  refine ⟨h, hh, hsol, htrace, fun g hg hgs hb => horder h g hh hg hsol hgs
    (fun z hz => hb ⟨z, hz⟩), ?_⟩
  intro up low hup hlow hb z hz
  have hUpper := fitted_union_superparabolic_order hn p hp ν Λ ν₁ A lo hi hbox hfaces
    a b hab U hU up hup h hfit hh hsol (fun y hy => (hb ⟨y, hy⟩).1) z hz
  have hneg : PParabolic.Coefficient.IsWeakSolution p A K (-h) := by
    simpa only [neg_zero] using hsol.neg (ν := ν) (Λ := Λ)
  have hnegB (y : Space n × ℝ) (hy : y ∈ B) : ((-h) y : EReal) ≤ -low y := by
    simpa only [Pi.neg_apply, EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hb ⟨y, hy⟩).2
  have hLower := fitted_union_superparabolic_order hn p hp ν Λ ν₁ A lo hi hbox hfaces
    a b hab U hU (fun y => -low y) hlow (-h) hfit hh.neg hneg hnegB z hz
  have hLower' : -(h z : EReal) ≤ -low z := by
    simpa only [Pi.neg_apply, EReal.coe_neg] using hLower
  exact ⟨EReal.neg_le_neg_iff.mp hLower', hUpper⟩

end PParabolic.Coefficient.Internal
