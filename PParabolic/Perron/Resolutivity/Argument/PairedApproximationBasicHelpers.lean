/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Shared helper estimates for the paired inequalities. -/
module
import PParabolic.Equation.Operator.Euler.FluxPairing
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PParabolic.Analysis.BochnerFoundations.WeakCompactness
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument


@[expose] public section
noncomputable section
open MeasureTheory Filter Wiener
open Wiener.Resolutivity.Obstacle
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Argument

/-- Limit identification data for the paired correction estimates. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.C29StageLimitIdentification (p : PParabolic.Exponent) (n : ℕ)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) : Prop :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
  ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
    let w := F.limit g data a
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g w.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g w.u w.U ∧
    ∀ seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖(F.limit g data (seq.fields k).coefficient).U t - w.U t‖ < ε) ∧
      Tendsto (fun k =>
        (F.limit g data (seq.fields k).coefficient).G
          (F.limit g data (seq.fields k).coefficient).u) atTop (𝓝 (w.G w.u))

/-- Distributional equation and plateau identity for the correction limit. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.C29StageEquations (p : PParabolic.Exponent) (n : ℕ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) : Prop :=
  ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
    let w := F.limit g data a
    (∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ g.Q → (∀ y, 0 ≤ φ y) →
      0 ≤ ∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ y ∂g.μ) ∧
    (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → O ⊆ g.Q →
      ∀ M : ℝ, g.T * ‖data.q‖ < M → (∀ y ∈ O, data.psi y = -M) →
      ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ O →
      (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ y ∂g.μ.restrict O) = 0)

/-- Stability estimate in the singular exponent range. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.C29StageSingularEstimate {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (K B C : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) : Prop :=
  ∀ (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g), ‖data.q‖ ≤ K →
    ∀ a b : Lp (PParabolic.HilbertVec n) p.q g.μ, ‖a‖ + ‖b‖ ≤ B →
    (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
      ‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ)) +
    ‖(F.limit g data a).G (F.limit g data a).u -
      (F.limit g data b).G (F.limit g data b).u‖ ^ (2 : ℕ) ≤
    C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u) -
      PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u)‖ ^ (2 : ℕ)

/-- Stability estimate in the degenerate exponent range. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.C29StageDegenerateEstimate (p : PParabolic.Exponent) (n : ℕ) (Cst : ℝ)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) : Prop :=
  ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a b : Lp (PParabolic.HilbertVec n) p.q g.μ),
    (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
      ‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ)) +
    ‖(F.limit g data a).G (F.limit g data a).u -
      (F.limit g data b).G (F.limit g data b).u‖ ^ p.val ≤
    Cst * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u) -
      PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u)‖ ^ p.dual.val

/-- Combined equations and stability estimates, with their constant
quantifiers. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.C29ParentInput (p : PParabolic.Exponent) (n : ℕ) : Prop :=
  (∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
    PParabolic.Perron.Internal.Resolutivity.Argument.C29StageLimitIdentification p n F R → PParabolic.Perron.Internal.Resolutivity.Argument.C29StageEquations p n F) ∧
  (p.val ≤ 2 → ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (K B : ℝ), 0 ≤ K → 0 ≤ B →
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        PParabolic.Perron.Internal.Resolutivity.Argument.C29StageLimitIdentification p n F R → PParabolic.Perron.Internal.Resolutivity.Argument.C29StageSingularEstimate p g K B C F) ∧
  (2 < p.val → ∃ Cst : ℝ, 0 < Cst ∧
    ∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
      PParabolic.Perron.Internal.Resolutivity.Argument.C29StageLimitIdentification p n F R → PParabolic.Perron.Internal.Resolutivity.Argument.C29StageDegenerateEstimate p n Cst F)

/-- Combined physical hypotheses for the correction and regularized correction families. -/
def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.C30ApplicationInput (p : PParabolic.Exponent) (n : ℕ) (Cen Cst : ℝ)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) : Prop :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R

/-- The source approximation clause and smooth pin imply the identification
hypothesis for the source-limit estimate. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.c29IdentificationFromC30
    (p : PParabolic.Exponent) (n : ℕ) (Cen Cst : ℝ)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Perron.Internal.Resolutivity.Argument.C30ApplicationInput p n Cen Cst F R) :
    PParabolic.Perron.Internal.Resolutivity.Argument.C29StageLimitIdentification p n F R := by
  rcases h30 with ⟨hclaims, hpin, _hregularized⟩
  refine ⟨hpin, ?_⟩
  intro g data a
  have hsource := hclaims.1 g data a
  rcases hsource with ⟨hs, hp, _hinitial, happrox, _hrest⟩
  exact ⟨hs, hp, happrox⟩

private def pathClamp {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (hT : 0 < d.T) (t : ℝ) : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T :=
  ⟨max 0 (min d.T t), le_max_left _ _, max_le hT.le (min_le_left _ _)⟩

private theorem pathClamp_continuous {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (hT : 0 < d.T) : Continuous (pathClamp hT) := by
  exact Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id))
    (fun t => ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩)

private theorem pathClamp_eq_of_mem {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (hT : 0 < d.T) {t : ℝ} (ht : t ∈ Set.Ioo 0 d.T) :
    pathClamp hT t = PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩ := by
  apply Subtype.ext
  simp only [pathClamp, max_eq_right ht.1.le, min_eq_right ht.2.le,
    PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val]

private def pathDifference {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (hT : 0 < d.T) (u v : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) : ℝ → PParabolic.FunctionSpaces.ValueLp d.D :=
  fun t => u.path (pathClamp hT t) - v.path (pathClamp hT t)

private def pathAt {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (t : ℝ) : PParabolic.FunctionSpaces.ValueLp d.D :=
  if ht : t ∈ Set.Ioo 0 d.T then U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0

private theorem sourceEnergy_path_section {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (hsections : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections u)
    (hpath : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity u) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u (x,t) = pathAt u.path t x := by
  obtain ⟨sections⟩ := hsections
  obtain ⟨path, _hzero⟩ := hpath
  obtain ⟨path⟩ := path
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  have hP := sections.value_sections.holds u.value
  have hinc := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD d.T u.value
  have hpath' := path.holds
  filter_upwards [hP, hinc, hpath'] with t hPt hIt hUt
  have hclass : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.value.1 t) = pathAt u.path t := by
    calc
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.value.1 t) =
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T u.value) t := hIt.symm
      _ = pathAt u.path t := hUt
  have hpi := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD (u.value.1 t)
  filter_upwards [hPt, hpi] with x hx hpix
  calc
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u (x,t) = PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u (x,t) := rfl
    _ = u.maps.P u.value (x,t) := rfl
    _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.value.1 t) x := hx
    _ = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.value.1 t) x := hpix.symm
    _ = pathAt u.path t x := congrArg (fun f : PParabolic.FunctionSpaces.ValueLp d.D => f x) hclass

private theorem pathDifference_continuous {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (hT : 0 < d.T) (u v : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) : Continuous (pathDifference hT u v) := by
  exact (u.path.continuous.comp (pathClamp_continuous hT)).sub
    (v.path.continuous.comp (pathClamp_continuous hT))

private theorem pathDifference_memLp {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (hT : 0 < d.T) (u v : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (B : ℝ)
    (hbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ≤ B) :
    MemLp (pathDifference hT u v) 2 (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let g : C(ℝ, PParabolic.FunctionSpaces.ValueLp d.D) := ⟨pathDifference hT u v,
    pathDifference_continuous hT u v⟩
  apply MemLp.of_bound g.continuous.aestronglyMeasurable B
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hclamp := pathClamp_eq_of_mem hT ht
  change ‖pathDifference hT u v t‖ ≤ B
  rw [pathDifference, hclamp]
  exact hbound _

attribute [local irreducible] PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue

private structure PairedPathData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u v : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) where
  sections_u : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections u
  path_u : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity u
  sections_v : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections v
  path_v : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity v
  valueClass : Lp ℝ 2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  valueClass_eq : (valueClass : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
    fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v z

private def PairValueNormBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (f : Lp ℝ 2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (H : ℝ) : Prop :=
  ‖f‖ ^ 2 ≤ d.T * H

def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.IteratedPairSections {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (f : Lp ℝ 2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (g : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T)) : Prop :=
  ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, (g t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
    fun x => f (x,t)

attribute [local irreducible] PParabolic.Perron.Internal.Resolutivity.Argument.IteratedPairSections

private theorem rawLpNormPower {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (v : Lp E q μ) :
    ‖v‖ ^ q.toReal = ∫ x, ‖(v : α → E) x‖ ^ q.toReal ∂μ := by
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q))
  have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hnorm : ‖v‖ = lpNorm (v : α → E) q μ := by
    rw [Lp.norm_def, toReal_eLpNorm (Lp.aestronglyMeasurable v)]
  rw [hnorm, lpNorm_eq_integral_norm_rpow_toReal hq0 hq (Lp.aestronglyMeasurable v)]
  exact Real.rpow_inv_rpow
    (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) hp.ne'

private theorem rawLpNormEqOfSections {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f : Lp E q (μ.prod ν)) (g : Lp (Lp E q μ) q ν)
    (hsec : ∀ᵐ t ∂ν, (g t : α → E) =ᵐ[μ] fun x => f (x,t)) : ‖g‖ = ‖f‖ := by
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q))
  have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne').mp
  rw [rawLpNormPower ν q hq g, rawLpNormPower (μ.prod ν) q hq f]
  have henergy : Integrable (fun z : α × β => ‖f z‖ ^ q.toReal) (μ.prod ν) := by
    have h := (Lp.memLp f).norm_rpow hq0 hq
    exact memLp_one_iff_integrable.mp h
  calc
    (∫ t, ‖g t‖ ^ q.toReal ∂ν) =
        ∫ t, ∫ x, ‖f (x,t)‖ ^ q.toReal ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hsec] with t ht
      rw [rawLpNormPower μ q hq (g t)]
      exact integral_congr_ae (ht.fun_comp fun y => ‖y‖ ^ q.toReal)
    _ = ∫ z, ‖f z‖ ^ q.toReal ∂μ.prod ν := (integral_prod_symm _ henergy).symm

private theorem sourcePair_path_value_bound {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (hT : 0 < d.T) (u v : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d)
    (f : Lp ℝ 2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (g : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hsec : PParabolic.Perron.Internal.Resolutivity.Argument.IteratedPairSections d f g)
    (hgt : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, g t = pathDifference hT u v t)
    (H : ℝ) (_hH : 0 ≤ H)
    (hbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ^ 2 ≤ H) :
    PairValueNormBound d f H := by
  unfold PairValueNormBound
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  unfold PParabolic.Perron.Internal.Resolutivity.Argument.IteratedPairSections at hsec
  have hq : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hnorm := rawLpNormEqOfSections μ ν (2 : ℝ≥0∞) hq f g hsec
  have hboundPath : ∀ᵐ t ∂ν, ‖g t‖ ^ (2 : ℝ) ≤ H := by
    filter_upwards [hgt] with t hgt
    have hnormt : ‖g t‖ = ‖pathDifference hT u v t‖ := congrArg norm hgt
    rw [hnormt]
    rw [pathDifference]
    change Real.rpow ‖u.path (pathClamp hT t) - v.path (pathClamp hT t)‖ 2 ≤ H
    calc
      Real.rpow ‖u.path (pathClamp hT t) - v.path (pathClamp hT t)‖ 2 =
          ‖u.path (pathClamp hT t) - v.path (pathClamp hT t)‖ ^ 2 := Real.rpow_natCast _ 2
      _ ≤ H := hbound (pathClamp hT t)
  have hInt : Integrable (fun t => ‖g t‖ ^ (2 : ℝ)) ν := by
    have hpow := (Lp.memLp g).norm_rpow (by norm_num) (by norm_num)
    exact memLp_one_iff_integrable.mp (by simpa using hpow)
  have hconst : Integrable (fun _ : ℝ => H) ν := integrable_const _
  have hIntegral := integral_mono_ae hInt hconst (by
    filter_upwards [hboundPath] with t ht
    exact ht)
  have hmass : ν.real Set.univ = d.T := by
    simp [ν, PParabolic.FunctionSpaces.timeMeasure, Measure.real, le_of_lt hT]
  have hnormSq : ‖g‖ ^ 2 = ∫ t, ‖g t‖ ^ (2 : ℝ) ∂ν := by
    have hh := rawLpNormPower ν (2 : ℝ≥0∞) hq g
    simpa using hh
  calc
    ‖f‖ ^ 2 = ‖g‖ ^ 2 := by rw [hnorm]
    _ = ∫ t, ‖g t‖ ^ (2 : ℝ) ∂ν := hnormSq
    _ ≤ ∫ t, H ∂ν := hIntegral
    _ = d.T * H := by rw [integral_const]; simp [hmass]

private theorem eLpNorm_toReal_eq_norm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α)
    (f : α → E) (hf : MemLp f (2 : ℝ≥0∞) μ) :
    (eLpNorm f 2 μ).toReal = ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp]

private theorem sourcePair_path_product_bound {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (hT : 0 < d.T) (u v : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d)
    (hval : MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hsectionsU : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections u) (hpathU : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity u)
    (hsectionsV : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections v) (hpathV : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity v)
    (H : ℝ) (hH : 0 ≤ H)
    (hbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ^ 2 ≤ H) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourcePairValueL2 u v hval ^ 2 ≤ d.T * H := by
  let pair : PParabolic.Space n × ℝ → ℝ := fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v z
  let f : Lp ℝ 2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hval.toLp pair
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let B : ℝ := Real.sqrt H
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hboundB : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ≤ B := by
    intro t
    have hnorm := norm_nonneg (u.path t - v.path t)
    have hsqrt : B ^ 2 = H := Real.sq_sqrt hH
    dsimp [B]
    nlinarith [hbound t]
  let gfun := pathDifference hT u v
  have hgmem : MemLp gfun 2 (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    pathDifference_memLp hT u v B hboundB
  let g : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T) := hgmem.toLp gfun
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, g t = pathDifference hT u v t :=
    hgmem.coeFn_toLp
  have hsectionU := sourceEnergy_path_section u hsectionsU hpathU
  have hsectionV := sourceEnergy_path_section v hsectionsV hpathV
  have hpairProduct : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, f z = pair z := by
    filter_upwards [hval.coeFn_toLp] with z hz
    exact hz
  have hpairSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, f (x,t) = pair (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap
        (μ := PParabolic.FunctionSpaces.timeMeasure d.T) (ν := PParabolic.FunctionSpaces.spatialMeasure d.D)).quasiMeasurePreserving.ae
        hpairProduct)
  have hsec : PParabolic.Perron.Internal.Resolutivity.Argument.IteratedPairSections d f g := by
    unfold PParabolic.Perron.Internal.Resolutivity.Argument.IteratedPairSections
    filter_upwards [hsectionU, hsectionV, htime, hpairSections,
      ae_restrict_mem measurableSet_Ioo] with t hu hv hg hf ht
    have hclamp := pathClamp_eq_of_mem hT ht
    have hsub := Lp.coeFn_sub (u.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩))
      (v.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩))
    filter_upwards [hu, hv, hf, hsub] with x hux hvx hfx hsubx
    change (g t) x = f (x,t)
    rw [hg]
    have hux' : PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u (x,t) = u.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) x := by
      simpa [pathAt, ht] using hux
    have hvx' : PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v (x,t) = v.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) x := by
      simpa [pathAt, ht] using hvx
    have hfx' : f (x,t) = pair (x,t) := by simpa [f, pair] using hfx
    rw [pathDifference, hclamp]
    rw [hsubx]
    simp only [Pi.sub_apply]
    rw [← hux', ← hvx', hfx']
  have hnormBound := sourcePair_path_value_bound hT u v f g hsec htime H hH hbound
  have hpairNorm : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePairValueL2 u v hval = ‖f‖ := by
    dsimp [PParabolic.Perron.Internal.Resolutivity.Argument.sourcePairValueL2, pair]
    exact eLpNorm_toReal_eq_norm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) _ hval
  change ‖f‖ ^ 2 ≤ d.T * H at hnormBound
  rw [hpairNorm]
  exact hnormBound

def _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxLp {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (a b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  PParabolic.Obstacle.Internal.shiftedFluxLp p a (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) - PParabolic.Obstacle.Internal.shiftedFluxLp p b (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u)

private theorem sourceFluxError_eq_sourceFluxLp {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (a b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError a b u =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxLp a b u := by
  unfold PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxLp PParabolic.Obstacle.Internal.shiftedFluxLp
  let ξ := PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u
  filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (a + ξ), PParabolic.Equation.Internal.coeFn_pFluxLp p a,
    PParabolic.Equation.Internal.coeFn_pFluxLp p (b + ξ), PParabolic.Equation.Internal.coeFn_pFluxLp p b,
    Lp.coeFn_add a ξ, Lp.coeFn_add b ξ,
    Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (a + ξ)) (PParabolic.Equation.Internal.pFluxLp p a),
    Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (b + ξ)) (PParabolic.Equation.Internal.pFluxLp p b),
    Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (a + ξ) - PParabolic.Equation.Internal.pFluxLp p a)
      (PParabolic.Equation.Internal.pFluxLp p (b + ξ) - PParabolic.Equation.Internal.pFluxLp p b)]
    with z h1 h2 h3 h4 haddA haddB hsub1 hsub2 houter
  simp only [Pi.add_apply] at haddA haddB
  simp only [Pi.sub_apply] at hsub1 hsub2 houter
  calc
    _ = ((PParabolic.Equation.Internal.pFluxLp p (a + ξ) z - PParabolic.Equation.Internal.pFluxLp p a z) -
          (PParabolic.Equation.Internal.pFluxLp p (b + ξ) z - PParabolic.Equation.Internal.pFluxLp p b z)) := by
      rw [← haddA, ← haddB, ← h1, ← h2, ← h3, ← h4]
      abel
    _ = ((PParabolic.Obstacle.Internal.shiftedFluxLp p a ξ) z - (PParabolic.Obstacle.Internal.shiftedFluxLp p b ξ) z) := by
      simp only [PParabolic.Obstacle.Internal.shiftedFluxLp]
      rw [← hsub1, ← hsub2]
    _ = (PParabolic.Equation.Internal.pFluxLp p (a + ξ) - PParabolic.Equation.Internal.pFluxLp p a -
          (PParabolic.Equation.Internal.pFluxLp p (b + ξ) - PParabolic.Equation.Internal.pFluxLp p b)) z := houter.symm

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError_memLp {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (a b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) :
    MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError a b u) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have h1 := PParabolic.Equation.Internal.memLp_pFlux p ((Lp.memLp a).add (Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u)))
  have h2 := PParabolic.Equation.Internal.memLp_pFlux p (Lp.memLp a)
  have h3 := PParabolic.Equation.Internal.memLp_pFlux p ((Lp.memLp b).add (Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u)))
  have h4 := PParabolic.Equation.Internal.memLp_pFlux p (Lp.memLp b)
  change MemLp (fun z => PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (a z) -
    PParabolic.Equation.pFlux p (b z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) + PParabolic.Equation.pFlux p (b z))
    (ENNReal.ofReal p.conjugate) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  exact ((h1.sub h2).sub h3).add h4

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm_eq_sourceFluxLp_norm {n : ℕ} {p : PParabolic.Exponent}
    {d : PParabolic.ShiftedObstacleData n p} (a b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (herr : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError a b u)
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm a b u herr = ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxLp a b u‖ := by
  unfold PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxErrorNorm
  rw [eLpNorm_congr_ae (Wiener.Resolutivity.Argument.sourceFluxError_eq_sourceFluxLp a b u), Lp.norm_def,
    toReal_eLpNorm (Lp.aestronglyMeasurable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxLp a b u))]

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.eLpNorm_le_of_Lp_norm_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α)
    (q : ℝ≥0∞) (_hq : q ≠ ∞) (f : Lp E q μ) (B : ℝ)
    (hB : ‖f‖ ≤ B) : eLpNorm (f : α → E) q μ ≤ ENNReal.ofReal B := by
  have heq : (eLpNorm (f : α → E) q μ).toReal = ‖f‖ := by
    rw [Lp.norm_def, toReal_eLpNorm (Lp.aestronglyMeasurable f)]
  have hfinite : eLpNorm (f : α → E) q μ ≠ ∞ := (Lp.memLp f).eLpNorm_lt_top.ne
  calc
    eLpNorm (f : α → E) q μ = ENNReal.ofReal (eLpNorm (f : α → E) q μ).toReal :=
      (ENNReal.ofReal_toReal hfinite).symm
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (by rw [heq]; exact hB)

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.eLpNorm_pair_difference_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u v : ℕ → α → ℝ) (uLimit vLimit : α → ℝ)
    (hu : ∀ m, MemLp (u m) 2 μ) (hv : ∀ m, MemLp (v m) 2 μ)
    (huLimit : MemLp uLimit 2 μ) (hvLimit : MemLp vLimit 2 μ)
    (hU : Tendsto (fun m => eLpNorm (u m - uLimit) 2 μ) atTop (𝓝 0))
    (hV : Tendsto (fun m => eLpNorm (v m - vLimit) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m => eLpNorm ((u m - v m) - (uLimit - vLimit)) 2 μ) atTop (𝓝 0) := by
  have hsum : Tendsto (fun m => eLpNorm (u m - uLimit) 2 μ + eLpNorm (v m - vLimit) 2 μ)
      atTop (𝓝 0) := by
    simpa using hU.add hV
  have hbound : ∀ m, eLpNorm ((u m - v m) - (uLimit - vLimit)) 2 μ ≤
      eLpNorm (u m - uLimit) 2 μ + eLpNorm (v m - vLimit) 2 μ := by
    intro m
    have hid : (u m - v m) - (uLimit - vLimit) =
        (u m - uLimit) - (v m - vLimit) := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [hid]
    exact eLpNorm_sub_le ((hu m).1.sub huLimit.1) ((hv m).1.sub hvLimit.1) (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum (Eventually.of_forall fun _ => bot_le)
    (Eventually.of_forall hbound)

private theorem sourcePathSq_le_iSup {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (u v : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ‖u.path t - v.path t‖ ^ 2 ≤
      ⨆ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path s - v.path s‖ ^ 2 := by
  let f : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T → ℝ := fun s => ‖u.path s - v.path s‖ ^ 2
  have hcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hbounded : BddAbove (Set.range f) := (isCompact_range hcont).bddAbove
  exact le_ciSup hbounded t

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.pair_low_estimate {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (T C F : ℝ) (hT : d.T = T)
    (u v : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d)
    (hval : MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hsecU : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections u) (hpathU : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity u)
    (hsecV : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections v) (hpathV : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity v)
    (hstable : (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ^ (2 : ℕ)) +
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ ^ (2 : ℕ) ≤ C * F ^ 2) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourcePairValueL2 u v hval ^ 2 +
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ ^ 2 ≤
      max T 1 * C * F ^ 2 := by
  let S : ℝ := ⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ^ (2 : ℕ)
  have hS : 0 ≤ S := by
    dsimp [S]
    exact le_trans (sq_nonneg _) (Wiener.Resolutivity.Argument.sourcePathSq_le_iSup u v (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos))
  have hpath : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ^ 2 ≤ S := by
    intro t
    dsimp [S]
    exact Wiener.Resolutivity.Argument.sourcePathSq_le_iSup u v t
  have hpair := Wiener.Resolutivity.Argument.sourcePair_path_product_bound d.T_pos u v hval hsecU hpathU
    hsecV hpathV S hS hpath
  have hM0 : 0 ≤ max T 1 := le_trans (le_of_lt zero_lt_one) (le_max_right _ _)
  have hTM : d.T ≤ max T 1 := by rw [hT]; exact le_max_left _ _
  have hM1 : 1 ≤ max T 1 := le_max_right _ _
  have hG : 0 ≤ ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ ^ 2 := sq_nonneg _
  have hscale : d.T * S + ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ ^ 2 ≤
      max T 1 * (S + ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hTM) hS,
      mul_nonneg (sub_nonneg.mpr hM1) hG]
  have hstable' : S + ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ ^ 2 ≤ C * F ^ 2 := by
    simpa [S] using hstable
  calc
    PParabolic.Perron.Internal.Resolutivity.Argument.sourcePairValueL2 u v hval ^ 2 + ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ ^ 2
        ≤ d.T * S + ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ ^ 2 :=
          add_le_add hpair le_rfl
    _ ≤ max T 1 * (S + ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ ^ 2) := hscale
    _ ≤ max T 1 * (C * F ^ 2) := mul_le_mul_of_nonneg_left hstable' hM0
    _ = max T 1 * C * F ^ 2 := by ring

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.pair_high_estimate {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (T C F : ℝ) (hT : d.T = T)
    (u v : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d)
    (hval : MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hsecU : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections u) (hpathU : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity u)
    (hsecV : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections v) (hpathV : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity v)
    (hstable : (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ^ (2 : ℕ)) +
      Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ p.val ≤
        C * Real.rpow F p.conjugate) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourcePairValueL2 u v hval ^ 2 +
      Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ p.val ≤
      max T 1 * C * Real.rpow F p.conjugate := by
  let S : ℝ := ⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ^ (2 : ℕ)
  have hS : 0 ≤ S := by
    dsimp [S]
    exact le_trans (sq_nonneg _) (Wiener.Resolutivity.Argument.sourcePathSq_le_iSup u v (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos))
  have hpath : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ^ 2 ≤ S := by
    intro t
    dsimp [S]
    exact Wiener.Resolutivity.Argument.sourcePathSq_le_iSup u v t
  have hpair := Wiener.Resolutivity.Argument.sourcePair_path_product_bound d.T_pos u v hval hsecU hpathU
    hsecV hpathV S hS hpath
  have hM0 : 0 ≤ max T 1 := le_trans (le_of_lt zero_lt_one) (le_max_right _ _)
  have hTM : d.T ≤ max T 1 := by rw [hT]; exact le_max_left _ _
  have hM1 : 1 ≤ max T 1 := le_max_right _ _
  have hG : 0 ≤ Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ p.val :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hscale : d.T * S + Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ p.val ≤
      max T 1 * (S + Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ p.val) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hTM) hS,
      mul_nonneg (sub_nonneg.mpr hM1) hG]
  have hstable' : S + Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ p.val ≤
      C * Real.rpow F p.conjugate := by
    simpa [S] using hstable
  calc
    PParabolic.Perron.Internal.Resolutivity.Argument.sourcePairValueL2 u v hval ^ 2 + Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ p.val
        ≤ d.T * S + Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ p.val :=
          add_le_add hpair le_rfl
    _ ≤ max T 1 * (S + Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ p.val) := hscale
    _ ≤ max T 1 * (C * Real.rpow F p.conjugate) := mul_le_mul_of_nonneg_left hstable' hM0
    _ = max T 1 * C * Real.rpow F p.conjugate := by ring

/-- Singular stability at the correction limit, with the source background
bound fixed before the sequence indices. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.c29_source_low_stability {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hID : PParabolic.Perron.Internal.Resolutivity.Argument.C29StageLimitIdentification p n F R) (hC29 : PParabolic.Perron.Internal.Resolutivity.Argument.C29ParentInput p n)
    (hq : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (ψ : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
    (aj : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (Bseq : ℝ)
    (hBseq : ∀ j, ‖aj j‖ ≤ Bseq) (hp : p.val ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ j m,
      let u := PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F hq (ψ m) (aj j)
      let v := PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F hq (ψ m) a
      (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ^ (2 : ℕ)) +
        ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ ^ (2 : ℕ) ≤
        C * ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxLp (aj j) a v‖ ^ (2 : ℕ) := by
  let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d
  let K := ‖hq.val‖
  let B := Bseq + ‖a‖
  have hK : 0 ≤ K := norm_nonneg _
  have hB : 0 ≤ B := add_nonneg (le_trans (norm_nonneg _) (hBseq 0)) (norm_nonneg _)
  rcases hC29.2.1 hp g K B hK hB with ⟨C, hC, hstable⟩
  refine ⟨C, hC, ?_⟩
  intro j m
  let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d hq (ψ m)
  let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
  have hqdata : ‖data.q‖ ≤ K := by
    change ‖hq.val‖ ≤ ‖hq.val‖
    exact le_rfl
  have hcoef : ‖aj j‖ + ‖a‖ ≤ B := by
    dsimp [B]
    exact add_le_add (hBseq j) le_rfl
  exact hstable F R hID data hqdata (aj j) a hcoef

/-- Degenerate stability with its constant selected before any datum or pair
index. -/
private theorem c29_source_high_stability {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hID : PParabolic.Perron.Internal.Resolutivity.Argument.C29StageLimitIdentification p n F R) (hC29 : PParabolic.Perron.Internal.Resolutivity.Argument.C29ParentInput p n)
    (hq : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (ψ : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
    (aj : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (hp : 2 < p.val) :
    ∃ Cdeg : ℝ, 0 < Cdeg ∧ ∀ j m,
      let u := PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F hq (ψ m) (aj j)
      let v := PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F hq (ψ m) a
      (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ^ (2 : ℕ)) +
        Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient v‖ p.val ≤
        Cdeg * Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxLp (aj j) a v‖ p.conjugate := by
  rcases hC29.2.2 hp with ⟨Cdeg, hCdeg, hstable⟩
  refine ⟨Cdeg, hCdeg, ?_⟩
  intro j m
  let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d hq (ψ m)
  let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
  have h := hstable F R hID (PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d') data (aj j) a
  convert h using 1 <;> rfl

end Wiener.Resolutivity.Argument
end
