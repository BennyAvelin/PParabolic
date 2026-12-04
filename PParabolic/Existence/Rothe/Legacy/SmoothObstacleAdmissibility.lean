/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
import PParabolic.Equation.Weak.Density.Coordinates
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! The compactly supported smooth obstacle is a source graph profile. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section

namespace Wiener.Resolutivity.Obstacle

/-- The source evolution-derivative identity in the literal `V,H,V*` carriers. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (G : d.XStar) : Prop :=
  ∀ v : d.V, ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, G.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)

private def c3CompactSpatialSet {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Set (PParabolic.Space n) :=
  (fun y : PParabolic.HilbertVec n => d.center + PParabolic.HilbertVec.toVec y) ''
    Metric.closedBall (0 : PParabolic.HilbertVec n) d.radius

private theorem c3CompactSpatialSet_isCompact {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsCompact (c3CompactSpatialSet d) := by
  apply (ProperSpace.isCompact_closedBall (0 : PParabolic.HilbertVec n) d.radius).image
  exact continuous_const.add (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous

private theorem c3Center_mem_compactSpatialSet {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : d.center ∈ c3CompactSpatialSet d := by
  refine ⟨0, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    simpa using d.radius_pos.le
  · exact add_zero d.center

private theorem c3Domain_subset_compactSpatialSet {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : d.D ⊆ c3CompactSpatialSet d := by
  intro x hx
  change x - d.center ∈ PParabolic.euclideanBall d.radius at hx
  change PParabolic.spatialLength (x - d.center) < d.radius at hx
  let y : PParabolic.HilbertVec n := PParabolic.HilbertVec.ofVec (x - d.center)
  refine ⟨y, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    rw [show ‖y‖ = PParabolic.spatialLength (x - d.center) by
      dsimp [y]
      exact (PParabolic.Analysis.spatialLength_eq_norm (x - d.center)).symm]
    exact hx.le
  · have hy : y.toVec = x - d.center := by
      dsimp [y]
      exact PParabolic.HilbertVec.toVec_ofVec _
    change d.center + y.toVec = x
    rw [hy]
    abel

private theorem c3Domain_isBounded {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Bornology.IsBounded d.D :=
  (c3CompactSpatialSet_isCompact d).isBounded.subset
    (c3Domain_subset_compactSpatialSet d)

private noncomputable def c3SpatialLift {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : PParabolic.Space n → c3CompactSpatialSet d := by
  classical
  exact fun x => ⟨if x ∈ d.D then x else d.center, by
    split_ifs with h
    · exact c3Domain_subset_compactSpatialSet d h
    · exact c3Center_mem_compactSpatialSet d⟩

private theorem c3SpatialLift_measurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Measurable (c3SpatialLift d) := by
  classical
  apply Measurable.subtype_mk
  exact measurable_id.ite (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius).measurableSet
    measurable_const

private noncomputable def c3CompactSpatialMeasure {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Measure (c3CompactSpatialSet d) :=
  Measure.map (c3SpatialLift d) (PParabolic.FunctionSpaces.spatialMeasure d.D)

private theorem c3SpatialMeasure_finite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
  rw [MeasureTheory.isFiniteMeasure_iff]
  simpa [PParabolic.FunctionSpaces.spatialMeasure] using (c3Domain_isBounded d).measure_lt_top

private theorem c3CompactSpatialMeasure_finite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (c3CompactSpatialMeasure d) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) := c3SpatialMeasure_finite d
  exact Measure.isFiniteMeasure_map (PParabolic.FunctionSpaces.spatialMeasure d.D) (c3SpatialLift d)

private theorem c3SpatialLift_measurePreserving {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    MeasurePreserving (c3SpatialLift d) (PParabolic.FunctionSpaces.spatialMeasure d.D)
      (c3CompactSpatialMeasure d) := by
  exact ⟨c3SpatialLift_measurable d, rfl⟩

private noncomputable def c3LpPullbackMap {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    C(c3CompactSpatialSet d, ℝ) →L[ℝ] Lp ℝ q (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
  letI : CompactSpace (c3CompactSpatialSet d) :=
    (isCompact_iff_compactSpace.mp (c3CompactSpatialSet_isCompact d))
  let : IsFiniteMeasure (c3CompactSpatialMeasure d) :=
    c3CompactSpatialMeasure_finite d
  exact (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ (c3SpatialLift d)
      (c3SpatialLift_measurePreserving d)).toContinuousLinearMap.comp
    (ContinuousMap.toLp q (c3CompactSpatialMeasure d) ℝ)

private noncomputable def c3VectorLpPullbackMap {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    C(c3CompactSpatialSet d, PParabolic.HilbertVec n) →L[ℝ]
      Lp (PParabolic.HilbertVec n) q (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
  letI : CompactSpace (c3CompactSpatialSet d) :=
    (isCompact_iff_compactSpace.mp (c3CompactSpatialSet_isCompact d))
  let : IsFiniteMeasure (c3CompactSpatialMeasure d) :=
    c3CompactSpatialMeasure_finite d
  exact (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ (c3SpatialLift d)
      (c3SpatialLift_measurePreserving d)).toContinuousLinearMap.comp
    (ContinuousMap.toLp q (c3CompactSpatialMeasure d) ℝ)

private def c3PsiSlice {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) :
    PParabolic.Space n → ℝ := fun x => d.psiExtension (x, t)

private def c3PsiJoint {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    C(ℝ × c3CompactSpatialSet d, ℝ) := by
  let f : ℝ × c3CompactSpatialSet d → PParabolic.Space n × ℝ :=
    fun z => ((z.2 : PParabolic.Space n), z.1)
  have hf : Continuous f := by fun_prop
  exact ⟨fun z => d.psiExtension (f z), d.psiExtension_smooth.continuous.comp hf⟩

private def c3PsiCurry {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ℝ → C(c3CompactSpatialSet d, ℝ) := fun t => (c3PsiJoint d).curry t

private theorem c3PsiCurry_apply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) (x : c3CompactSpatialSet d) :
    c3PsiCurry d t x = d.psiExtension ((x : PParabolic.Space n), t) := rfl

private theorem c3PsiCurry_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Continuous (c3PsiCurry d) :=
  (c3PsiJoint d).curry.continuous

private noncomputable def c3PsiValuePath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ℝ → Lp ℝ q (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  fun t => c3LpPullbackMap d q (c3PsiCurry d t)

private theorem c3PsiValuePath_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Continuous (c3PsiValuePath d q) := by
  exact (c3LpPullbackMap d q).continuous.comp (c3PsiCurry_continuous d)

private theorem c3PsiValuePath_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (q : ℝ≥0∞) [Fact (1 ≤ q)] (t : ℝ) :
    (c3PsiValuePath d q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      c3PsiSlice d t := by
  let : CompactSpace (c3CompactSpatialSet d) :=
    isCompact_iff_compactSpace.mp (c3CompactSpatialSet_isCompact d)
  let : IsFiniteMeasure (c3CompactSpatialMeasure d) :=
    c3CompactSpatialMeasure_finite d
  have hcomp := MeasureTheory.Lp.coeFn_compMeasurePreserving
    (ContinuousMap.toLp q (c3CompactSpatialMeasure d) ℝ (c3PsiCurry d t))
    (c3SpatialLift_measurePreserving d)
  have hcm := ContinuousMap.coeFn_toLp (p := q)
    (μ := c3CompactSpatialMeasure d) (𝕜 := ℝ) (c3PsiCurry d t)
  have hcm' := (c3SpatialLift_measurePreserving d).quasiMeasurePreserving.ae_eq_comp hcm
  filter_upwards [hcomp, hcm', ae_restrict_mem
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius).measurableSet] with x hcomp hcm hx
  have hval : c3PsiCurry d t (c3SpatialLift d x) = d.psiExtension (x,t) := by
    rw [c3PsiCurry_apply]
    simp [c3SpatialLift, hx]
  change (MeasureTheory.Lp.compMeasurePreserving (c3SpatialLift d)
    (c3SpatialLift_measurePreserving d)
    (ContinuousMap.toLp q (c3CompactSpatialMeasure d) ℝ (c3PsiCurry d t))) x =
      c3PsiSlice d t x
  have hpoint := hcomp.trans hcm
  calc
    _ = c3PsiCurry d t (c3SpatialLift d x) := hpoint
    _ = c3PsiSlice d t x := by simpa [c3PsiSlice] using hval

private def c3GradJoint {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    C(ℝ × c3CompactSpatialSet d, PParabolic.HilbertVec n) := by
  let f : ℝ × c3CompactSpatialSet d → PParabolic.Space n × ℝ :=
    fun z => ((z.2 : PParabolic.Space n), z.1)
  have hf : Continuous f := by fun_prop
  have hderiv : Continuous (fun y : PParabolic.Space n × ℝ => fderiv ℝ d.psiExtension y) :=
    d.psiExtension_smooth.continuous_fderiv (by norm_num)
  refine ⟨fun z => PParabolic.HilbertVec.ofVec fun i =>
    (fderiv ℝ d.psiExtension (f z)) (PParabolic.FunctionSpaces.Internal.basisVec i, 0), ?_⟩
  apply (PParabolic.HilbertVec.ofVecL n).continuous.comp
  apply continuous_pi
  intro i
  exact (hderiv.clm_apply continuous_const).comp hf

private def c3GradCurry {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ℝ → C(c3CompactSpatialSet d, PParabolic.HilbertVec n) := fun t => (c3GradJoint d).curry t

private theorem c3GradCurry_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Continuous (c3GradCurry d) :=
  (c3GradJoint d).curry.continuous

private theorem c3GradCurry_eq_sliceGradient {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) (x : c3CompactSpatialSet d) :
    c3GradCurry d t x = PParabolic.FunctionSpaces.smoothSpatialGradient (c3PsiSlice d t) (x : PParabolic.Space n) := by
  ext i
  change (fderiv ℝ d.psiExtension ((x : PParabolic.Space n),t)) (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    (fderiv ℝ (d.psiExtension ∘ (fun y : PParabolic.Space n => (y,t))) (x : PParabolic.Space n)) (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hinner : DifferentiableAt ℝ (fun y : PParabolic.Space n => (y,t)) (x : PParabolic.Space n) := by
    fun_prop
  have houter : DifferentiableAt ℝ d.psiExtension ((x : PParabolic.Space n),t) := by
    exact d.psiExtension_smooth.differentiable (by norm_num) _
  have hcomp : fderiv ℝ (d.psiExtension ∘ (fun y : PParabolic.Space n => (y,t))) x =
      (fderiv ℝ d.psiExtension (x,t)).comp
        (fderiv ℝ (fun y : PParabolic.Space n => (y,t)) x) := by
    exact fderiv_comp (f := fun y : PParabolic.Space n => (y,t)) (x := (x : PParabolic.Space n))
      houter hinner
  have hid : DifferentiableAt ℝ (fun y : PParabolic.Space n => y) (x : PParabolic.Space n) := by
    fun_prop
  have hconst : DifferentiableAt ℝ (fun _ : PParabolic.Space n => t) (x : PParabolic.Space n) := by
    fun_prop
  have hprod : fderiv ℝ (fun y : PParabolic.Space n => (y,t)) (x : PParabolic.Space n) =
      (ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ) := by
    simpa using (DifferentiableAt.fderiv_prodMk hid hconst)
  have hprod_apply :
      (fderiv ℝ (fun y : PParabolic.Space n => (y,t)) (x : PParabolic.Space n)) (PParabolic.FunctionSpaces.Internal.basisVec i) =
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) := by
    rw [hprod]
    simp
  calc
    _ = (fderiv ℝ d.psiExtension (x,t)).comp
        (fderiv ℝ (fun y : PParabolic.Space n => (y,t)) x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      rw [ContinuousLinearMap.comp_apply, hprod_apply]
    _ = (fderiv ℝ (d.psiExtension ∘ (fun y : PParabolic.Space n => (y,t))) x) (PParabolic.FunctionSpaces.Internal.basisVec i) :=
      (congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec i)) hcomp).symm

private noncomputable def c3PsiGradientPath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ℝ → Lp (PParabolic.HilbertVec n) q (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  fun t => c3VectorLpPullbackMap d q (c3GradCurry d t)

private theorem c3PsiGradientPath_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Continuous (c3PsiGradientPath d q) := by
  exact (c3VectorLpPullbackMap d q).continuous.comp (c3GradCurry_continuous d)

private theorem c3PsiGradientPath_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (q : ℝ≥0∞) [Fact (1 ≤ q)] (t : ℝ) :
    (c3PsiGradientPath d q t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      PParabolic.FunctionSpaces.smoothSpatialGradient (c3PsiSlice d t) := by
  let : CompactSpace (c3CompactSpatialSet d) :=
    isCompact_iff_compactSpace.mp (c3CompactSpatialSet_isCompact d)
  let : IsFiniteMeasure (c3CompactSpatialMeasure d) :=
    c3CompactSpatialMeasure_finite d
  have hcomp := MeasureTheory.Lp.coeFn_compMeasurePreserving
    (ContinuousMap.toLp q (c3CompactSpatialMeasure d) ℝ (c3GradCurry d t))
    (c3SpatialLift_measurePreserving d)
  have hcm := ContinuousMap.coeFn_toLp (p := q)
    (μ := c3CompactSpatialMeasure d) (𝕜 := ℝ) (c3GradCurry d t)
  have hcm' := (c3SpatialLift_measurePreserving d).quasiMeasurePreserving.ae_eq_comp hcm
  filter_upwards [hcomp, hcm', ae_restrict_mem
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius).measurableSet] with x hcomp hcm hx
  have hval : c3GradCurry d t (c3SpatialLift d x) =
      PParabolic.FunctionSpaces.smoothSpatialGradient (c3PsiSlice d t) x := by
    rw [c3GradCurry_eq_sliceGradient]
    simp [c3SpatialLift, hx]
  change (MeasureTheory.Lp.compMeasurePreserving (c3SpatialLift d)
    (c3SpatialLift_measurePreserving d)
    (ContinuousMap.toLp q (c3CompactSpatialMeasure d) ℝ (c3GradCurry d t))) x =
      PParabolic.FunctionSpaces.smoothSpatialGradient (c3PsiSlice d t) x
  have hpoint := hcomp.trans hcm
  calc
    _ = c3GradCurry d t (c3SpatialLift d x) := hpoint
    _ = PParabolic.FunctionSpaces.smoothSpatialGradient (c3PsiSlice d t) x := hval

private theorem c3PsiSlice_smooth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (c3PsiSlice d t) := by
  apply d.psiExtension_smooth.comp
  exact contDiff_id.prodMk contDiff_const

private theorem c3PsiSlice_tsupport_subset {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) : tsupport (c3PsiSlice d t) ⊆ d.D := by
  intro x hx
  have hf : Continuous (fun x : PParabolic.Space n => (x, t)) := by fun_prop
  have h := tsupport_comp_subset_preimage d.psiExtension hf hx
  change (x, t) ∈ tsupport d.psiExtension at h
  exact (d.psiExtension_support h).1

private theorem c3PsiSlice_hasCompactSupport {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) : HasCompactSupport (c3PsiSlice d t) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Prod.fst '' tsupport d.psiExtension)
  · exact d.psiExtension_compact.image continuous_fst
  · intro x hx
    have hx' : x ∈ tsupport (c3PsiSlice d t) := subset_closure hx
    have hf : Continuous (fun x : PParabolic.Space n => (x, t)) := by fun_prop
    have h := tsupport_comp_subset_preimage d.psiExtension hf hx'
    change (x, t) ∈ tsupport d.psiExtension at h
    exact ⟨(x, t), h, rfl⟩

private noncomputable def c3SobolevPairPath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) : PParabolic.FunctionSpaces.SobolevLpPair p d.D :=
  WithLp.toLp p.q (c3PsiValuePath d p.q t, c3PsiGradientPath d p.q t)

private theorem c3SobolevPairPath_eq_supported {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) :
    c3SobolevPairPath d t = PParabolic.FunctionSpaces.Internal.supportedSmoothPair p d.D (c3PsiSlice d t)
      (c3PsiSlice_smooth d t) (c3PsiSlice_hasCompactSupport d t) := by
  let hm : MemLp (c3PsiSlice d t) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    (c3PsiSlice_smooth d t).continuous.memLp_of_hasCompactSupport
      (c3PsiSlice_hasCompactSupport d t) |>.restrict d.D
  let hg : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient (c3PsiSlice d t)) p.q
      (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := d.D) (c3PsiSlice_smooth d t)
      (c3PsiSlice_hasCompactSupport d t)
  change WithLp.toLp p.q (c3PsiValuePath d p.q t, c3PsiGradientPath d p.q t) =
    WithLp.toLp p.q (hm.toLp (c3PsiSlice d t),
      hg.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient (c3PsiSlice d t)))
  apply congrArg (WithLp.toLp p.q)
  apply Prod.ext
  · apply Lp.ext
    exact (c3PsiValuePath_ae d p.q t).trans hm.coeFn_toLp.symm
  · apply Lp.ext
    exact (c3PsiGradientPath_ae d p.q t).trans hg.coeFn_toLp.symm

private theorem c3SobolevPairPath_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Continuous (c3SobolevPairPath d) := by
  have hpair : Continuous (fun t : ℝ =>
      (c3PsiValuePath d p.q t, c3PsiGradientPath d p.q t)) :=
    (c3PsiValuePath_continuous d p.q).prodMk
      (c3PsiGradientPath_continuous d p.q)
  exact (WithLp.prod_continuous_toLp p.q _ _).comp hpair

private noncomputable def c3ZeroTracePath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) :
    PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) :=
  ⟨c3SobolevPairPath d t, by
    rw [c3SobolevPairPath_eq_supported]
    exact PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (c3PsiSlice d t)
      (c3PsiSlice_smooth d t) (c3PsiSlice_hasCompactSupport d t)
      (c3PsiSlice_tsupport_subset d t)⟩

private theorem c3ZeroTracePath_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Continuous (c3ZeroTracePath d) := by
  exact Continuous.subtype_mk (c3SobolevPairPath_continuous d)
    (fun t => (c3ZeroTracePath d t).property)

private noncomputable def c3PsiGraphAt {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) :
    PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) := by
  let z := c3ZeroTracePath d t
  let v : PParabolic.FunctionSpaces.ValueLp d.D := c3PsiValuePath d 2 t
  refine ⟨WithLp.toLp 1 (z, v), ?_⟩
  change (c3PsiValuePath d p.q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
    (c3PsiValuePath d 2 t : PParabolic.Space n → ℝ)
  exact (c3PsiValuePath_ae d p.q t).trans (c3PsiValuePath_ae d 2 t).symm

private theorem c3PsiGraphAt_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Continuous (c3PsiGraphAt d) := by
  have hpair : Continuous (fun t : ℝ => (c3ZeroTracePath d t,
      (c3PsiValuePath d 2 t : PParabolic.FunctionSpaces.ValueLp d.D))) :=
    (c3ZeroTracePath_continuous d).prodMk
      (c3PsiValuePath_continuous d 2)
  apply Continuous.subtype_mk
    ((WithLp.prod_continuous_toLp 1 _ _).comp hpair)

private theorem c3PsiSlice_eq_zero_of_time_not_mem {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) (ht : t ∉ Set.Ioo 0 d.T) :
    c3PsiSlice d t = 0 := by
  funext x
  change d.psiExtension (x,t) = 0
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  exact ht (by simpa using (d.psiExtension_support hs).2)

private theorem c3PsiValuePath_eq_zero_of_time_not_mem {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (q : ℝ≥0∞) [Fact (1 ≤ q)] (t : ℝ)
    (ht : t ∉ Set.Ioo 0 d.T) : c3PsiValuePath d q t = 0 := by
  have hcur : c3PsiCurry d t = 0 := by
    ext x
    rw [c3PsiCurry_apply]
    exact congrFun (c3PsiSlice_eq_zero_of_time_not_mem d t ht) (x : PParabolic.Space n)
  simp [c3PsiValuePath, hcur]

private theorem c3PsiGradientPath_eq_zero_of_time_not_mem {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (q : ℝ≥0∞) [Fact (1 ≤ q)] (t : ℝ)
    (ht : t ∉ Set.Ioo 0 d.T) : c3PsiGradientPath d q t = 0 := by
  have hcur : c3GradCurry d t = 0 := by
    ext x
    rw [c3GradCurry_eq_sliceGradient]
    simp [PParabolic.FunctionSpaces.smoothSpatialGradient, c3PsiSlice_eq_zero_of_time_not_mem d t ht]
  simp [c3PsiGradientPath, hcur]

private theorem c3PsiGraphAt_eq_zero_of_time_not_mem {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) (ht : t ∉ Set.Ioo 0 d.T) : c3PsiGraphAt d t = 0 := by
  have hz : c3ZeroTracePath d t = 0 := by
    apply Subtype.ext
    change c3SobolevPairPath d t = 0
    rw [c3SobolevPairPath,
      c3PsiValuePath_eq_zero_of_time_not_mem d p.q t ht,
      c3PsiGradientPath_eq_zero_of_time_not_mem d p.q t ht]
    simp
  apply Subtype.ext
  change WithLp.toLp 1 (c3ZeroTracePath d t, c3PsiValuePath d 2 t) = 0
  rw [hz, c3PsiValuePath_eq_zero_of_time_not_mem d 2 t ht]
  simp

private theorem c3PsiGraphAt_hasCompactSupport {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : HasCompactSupport (c3PsiGraphAt d) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc 0 d.T)
  · exact isCompact_Icc
  · intro t ht
    by_contra hnot
    have ht' : t ∉ Set.Ioo 0 d.T := by
      intro h
      exact hnot ⟨h.1.le, h.2.le⟩
    exact ht (c3PsiGraphAt_eq_zero_of_time_not_mem d t ht')

private theorem c3PsiGraphAt_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    MemLp (c3PsiGraphAt d) p.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact (c3PsiGraphAt_continuous d).memLp_of_hasCompactSupport
    (c3PsiGraphAt_hasCompactSupport d)

private noncomputable def c3PsiX {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : d.X :=
  (c3PsiGraphAt_memLp d).toLp (c3PsiGraphAt d)

private theorem c3PsiX_coeFn {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ((c3PsiX d).1 : ℝ → PParabolic.MixedGraph p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] c3PsiGraphAt d :=
  (c3PsiGraphAt_memLp d).coeFn_toLp

private theorem c3PsiX_value_profile_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        ((c3PsiX d).1 t) : PParabolic.Space n → ℝ) x = d.psiExtension (x,t) := by
  filter_upwards [c3PsiX_coeFn d] with t hprofile
  have hval : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((c3PsiX d).1 t) =
      c3PsiValuePath d 2 t := by
    rw [hprofile]
    simp [PParabolic.FunctionSpaces.Internal.sourceMixedInclusion, c3PsiGraphAt]
    rfl
  have hfun :
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        ((c3PsiX d).1 t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
        (c3PsiValuePath d 2 t : PParabolic.Space n → ℝ) := by
    rw [hval]
    exact EventuallyEq.rfl
  have hpsi : (c3PsiValuePath d 2 t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      (fun x => d.psiExtension (x,t)) := by
    exact c3PsiValuePath_ae d 2 t
  exact hfun.trans hpsi

private theorem c3PsiX_HSlice_eq_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      c3PsiValuePath d 2 t =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          ((c3PsiX d).1 t) := by
  filter_upwards [c3PsiX_coeFn d] with t hprofile
  have hval : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((c3PsiX d).1 t) =
      c3PsiValuePath d 2 t := by
    rw [hprofile]
    simp [PParabolic.FunctionSpaces.Internal.sourceMixedInclusion, c3PsiGraphAt]
    rfl
  exact hval.symm

private theorem c3PsiX_zeroTrace_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (((c3PsiX d).1 t).val.fst).val ∈
        PParabolic.FunctionSpaces.zeroTraceGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) := by
  filter_upwards [c3PsiX_coeFn d] with t hprofile
  rw [hprofile]
  exact (c3PsiGraphAt d t).val.fst.property

private def c3PsiTimeDerivative {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : PParabolic.Space n × ℝ → ℝ :=
  fun z => (fderiv ℝ d.psiExtension z) (0,1)

private theorem c3PsiTimeDerivative_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Continuous (c3PsiTimeDerivative d) :=
  (d.psiExtension_smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const

private theorem c3PsiTimeDerivative_hasCompactSupport {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : HasCompactSupport (c3PsiTimeDerivative d) :=
  d.psiExtension_compact.fderiv_apply ℝ (0,1)

private theorem c3CylinderMeasure_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T) = volume.restrict d.Q := by
  simp [PParabolic.FunctionSpaces.spatialMeasure, PParabolic.FunctionSpaces.timeMeasure, PParabolic.ShiftedObstacleData.D, PParabolic.ShiftedObstacleData.Q, PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder,
    Measure.prod_restrict, ← Measure.volume_eq_prod]

private theorem c3PsiTimeDerivative_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    MemLp (c3PsiTimeDerivative d) ⊤
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) := by
  have hglobal : MemLp (c3PsiTimeDerivative d) ⊤ volume :=
    (c3PsiTimeDerivative_continuous d).memLp_of_hasCompactSupport
      (c3PsiTimeDerivative_hasCompactSupport d)
  have hrestrict := hglobal.restrict d.Q
  rw [← c3CylinderMeasure_eq d] at hrestrict
  exact hrestrict

private noncomputable def c3PsiDerivativeLP {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    Lp ℝ ⊤ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  (c3PsiTimeDerivative_memLp d).toLp (c3PsiTimeDerivative d)

private theorem c3PsiDerivativeLP_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    (c3PsiDerivativeLP d : PParabolic.Space n × ℝ → ℝ) =ᵐ[
      (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)]
        (fun z => (fderiv ℝ d.psiExtension z) (0,1)) := by
  have hco : (c3PsiDerivativeLP d : PParabolic.Space n × ℝ → ℝ) =ᵐ[
      (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)] c3PsiTimeDerivative d := by
    change ((c3PsiTimeDerivative_memLp d).toLp
      (c3PsiTimeDerivative d) : Lp ℝ ⊤
        ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))) =ᵐ[
          (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)] c3PsiTimeDerivative d
    exact (c3PsiTimeDerivative_memLp d).coeFn_toLp
  have hraw : c3PsiTimeDerivative d =ᵐ[
      (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)]
        (fun z => (fderiv ℝ d.psiExtension z) (0,1)) := by
    filter_upwards [] with z
    rfl
  exact hco.trans hraw

private noncomputable def c3PsiTimeDerivativeValuePath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : ℝ → PParabolic.FunctionSpaces.ValueLp d.D := by
  let f : ℝ × c3CompactSpatialSet d → PParabolic.Space n × ℝ :=
    fun z => ((z.2 : PParabolic.Space n), z.1)
  have hf : Continuous f := by fun_prop
  let F : C(ℝ × c3CompactSpatialSet d, ℝ) :=
    ⟨fun z => c3PsiTimeDerivative d (f z),
      c3PsiTimeDerivative_continuous d |>.comp hf⟩
  exact fun t => c3LpPullbackMap d 2 (F.curry t)

private theorem c3PsiTimeDerivativeValuePath_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Continuous (c3PsiTimeDerivativeValuePath d) := by
  unfold c3PsiTimeDerivativeValuePath
  exact (c3LpPullbackMap d 2).continuous.comp (by fun_prop)

private theorem c3PsiTimeDerivativeValuePath_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) :
    (c3PsiTimeDerivativeValuePath d t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      fun x => c3PsiTimeDerivative d (x,t) := by
  let f : ℝ × c3CompactSpatialSet d → PParabolic.Space n × ℝ :=
    fun z => ((z.2 : PParabolic.Space n), z.1)
  let F : C(ℝ × c3CompactSpatialSet d, ℝ) :=
    ⟨fun z => c3PsiTimeDerivative d (f z),
      c3PsiTimeDerivative_continuous d |>.comp (by fun_prop)⟩
  let : CompactSpace (c3CompactSpatialSet d) :=
    isCompact_iff_compactSpace.mp (c3CompactSpatialSet_isCompact d)
  let : IsFiniteMeasure (c3CompactSpatialMeasure d) := c3CompactSpatialMeasure_finite d
  have hcomp := MeasureTheory.Lp.coeFn_compMeasurePreserving
    (ContinuousMap.toLp 2 (c3CompactSpatialMeasure d) ℝ (F.curry t))
    (c3SpatialLift_measurePreserving d)
  have hcm := ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞))
    (μ := c3CompactSpatialMeasure d) (𝕜 := ℝ) (F.curry t)
  have hcm' := (c3SpatialLift_measurePreserving d).quasiMeasurePreserving.ae_eq_comp hcm
  filter_upwards [hcomp, hcm', ae_restrict_mem
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius).measurableSet] with x hcomp hcm hx
  have hval : F.curry t (c3SpatialLift d x) = c3PsiTimeDerivative d (x,t) := by
    simp [F, f, c3SpatialLift, hx]
  change (MeasureTheory.Lp.compMeasurePreserving (c3SpatialLift d)
    (c3SpatialLift_measurePreserving d)
    (ContinuousMap.toLp 2 (c3CompactSpatialMeasure d) ℝ (F.curry t))) x = _
  have hpoint := hcomp.trans hcm
  calc
    _ = F.curry t (c3SpatialLift d x) := hpoint
    _ = c3PsiTimeDerivative d (x,t) := hval

private def c3TensorTest {n : ℕ} (g : PParabolic.Space n → ℝ) (φ : ℝ → ℝ) :
    PParabolic.Space n × ℝ → ℝ := fun z => g z.1 * φ z.2

private theorem c3TensorTest_contDiff {n : ℕ} (g : PParabolic.Space n → ℝ) (φ : ℝ → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (c3TensorTest g φ) := by
  have hfst : ContDiff ℝ (⊤ : ℕ∞) (fun z : PParabolic.Space n × ℝ => z.1) := by fun_prop
  have hsnd : ContDiff ℝ (⊤ : ℕ∞) (fun z : PParabolic.Space n × ℝ => z.2) := by fun_prop
  exact (hg.comp hfst).mul (hφ.comp hsnd)

private theorem c3TensorTest_hasCompactSupport {n : ℕ} (g : PParabolic.Space n → ℝ)
    (φ : ℝ → ℝ) (hcg : HasCompactSupport g) (hcφ : HasCompactSupport φ) :
    HasCompactSupport (c3TensorTest g φ) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hcg.isCompact.prod hcφ.isCompact)
  intro z hz
  by_contra hnot
  have hzero : c3TensorTest g φ z = 0 := by
    by_cases hx : z.1 ∈ tsupport g
    · have ht : z.2 ∉ tsupport φ := by
        intro h
        exact hnot ⟨hx, h⟩
      simp [c3TensorTest, image_eq_zero_of_notMem_tsupport ht]
    · simp [c3TensorTest, image_eq_zero_of_notMem_tsupport hx]
  exact hz hzero

private theorem c3TensorTest_timeFderiv {n : ℕ} (g : PParabolic.Space n → ℝ) (φ : ℝ → ℝ)
    (x : PParabolic.Space n) (t : ℝ) (hg : DifferentiableAt ℝ g x)
    (hφ : DifferentiableAt ℝ φ t) :
    (fderiv ℝ (c3TensorTest g φ) (x,t)) (0,1) = g x * deriv φ t := by
  have hleft : DifferentiableAt ℝ (fun z : PParabolic.Space n × ℝ => g z.1) (x,t) := by
    fun_prop
  have hright : DifferentiableAt ℝ (fun z : PParabolic.Space n × ℝ => φ z.2) (x,t) := by
    fun_prop
  have hprod := fderiv_mul hleft hright
  change (fderiv ℝ ((fun z : PParabolic.Space n × ℝ => g z.1) *
    (fun z : PParabolic.Space n × ℝ => φ z.2)) (x,t)) (0,1) = _
  rw [hprod]
  have hfst : DifferentiableAt ℝ (fun z : PParabolic.Space n × ℝ => z.1) (x,t) := by fun_prop
  have hsnd : DifferentiableAt ℝ (fun z : PParabolic.Space n × ℝ => z.2) (x,t) := by fun_prop
  have hleftComp : fderiv ℝ (fun z : PParabolic.Space n × ℝ => g z.1) (x,t) =
      (fderiv ℝ g x).comp
        (fderiv ℝ (fun z : PParabolic.Space n × ℝ => z.1) (x,t)) := by
    exact fderiv_comp (f := fun z : PParabolic.Space n × ℝ => z.1) (x := (x,t)) hg hfst
  have hrightComp : fderiv ℝ (fun z : PParabolic.Space n × ℝ => φ z.2) (x,t) =
      (fderiv ℝ φ t).comp
        (fderiv ℝ (fun z : PParabolic.Space n × ℝ => z.2) (x,t)) := by
    exact fderiv_comp (f := fun z : PParabolic.Space n × ℝ => z.2) (x := (x,t)) hφ hsnd
  have hleftEval : (fderiv ℝ (fun z : PParabolic.Space n × ℝ => g z.1) (x,t)) (0,1) = 0 := by
    rw [hleftComp]
    simp [fderiv_fst]
  have hrightEval :
      (fderiv ℝ (fun z : PParabolic.Space n × ℝ => φ z.2) (x,t)) (0,1) = deriv φ t := by
    rw [hrightComp]
    rw [ContinuousLinearMap.comp_apply, fderiv_snd]
    rfl
  simp only [add_apply, smul_apply,
    hleftEval, hrightEval, smul_eq_mul]
  ring

private theorem c3Domain_volume_pos {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : 0 < volume d.D := by
  exact (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius).measure_pos (μ := volume)
    ⟨d.center, by
      simp [PParabolic.Existence.Resolutivity.Obstacle.cDataDomain, PParabolic.euclideanBall, PParabolic.spatialLength]
      exact d.radius_pos
    ⟩

private theorem c3A6_exists {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T))) :
    ∃ G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T, PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G := by
  have hA6 : ∃ G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T,
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G ∧
      ‖G‖ ≤ T ^ (1 / p.dual.q.toReal) *
        ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) :=
    @PParabolic.Existence.Internal.source_A6_dual_from_bounded n hn p D hD hDb hDpos T hT g
  obtain ⟨G, hG, _⟩ := hA6
  exact ⟨G, hG⟩

private theorem c3PsiDualResidual_exists {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ∃ G : d.XStar, PParabolic.Existence.Internal.sourceA6ResidualPairing p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (c3PsiDerivativeLP d) G := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  have hA6 := c3A6_exists d.dimension_pos p hD
    (c3Domain_isBounded d) (c3Domain_volume_pos d) d.T d.T_pos
    (c3PsiDerivativeLP d)
  exact hA6

private theorem c3PsiTimeIntegrationByParts {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    (∫ z in d.Q, d.psiExtension z * (fderiv ℝ φ z) (0,1)) =
      -(∫ z in d.Q, c3PsiTimeDerivative d z * φ z) := by
  have hφder_cont : Continuous (fun z => (fderiv ℝ φ z) (0,1)) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcφder : HasCompactSupport (fun z => (fderiv ℝ φ z) (0,1)) :=
    hcφ.fderiv_apply ℝ (0,1)
  have h1 : Integrable (fun z => c3PsiTimeDerivative d z * φ z) volume :=
    (c3PsiTimeDerivative_continuous d).mul hφ.continuous
      |>.integrable_of_hasCompactSupport
        (c3PsiTimeDerivative_hasCompactSupport d).mul_right (μ := volume)
  have h2 : Integrable (fun z => d.psiExtension z * (fderiv ℝ φ z) (0,1)) volume :=
    d.psiExtension_smooth.continuous.mul hφder_cont
      |>.integrable_of_hasCompactSupport
        d.psiExtension_compact.mul_right (μ := volume)
  have h3 : Integrable (fun z => d.psiExtension z * φ z) volume :=
    d.psiExtension_smooth.continuous.mul hφ.continuous
      |>.integrable_of_hasCompactSupport
        d.psiExtension_compact.mul_right (μ := volume)
  have hmp : MeasurePreserving
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)).symm
      (volume : Measure (PParabolic.Space (n + 1))) (volume : Measure (PParabolic.Space n × ℝ)) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving
      (n := n)).symm
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)).toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)).symm
      (volume : Measure (PParabolic.Space (n + 1))) = (volume : Measure (PParabolic.Space n × ℝ)) :=
    hmp.map_eq
  have hhaar : Measure.IsAddHaarMeasure (volume : Measure (PParabolic.Space n × ℝ)) := by
    rw [← hmap]
    infer_instance
  have hglobal := @integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (PParabolic.Space n × ℝ)
    (inferInstance : NormedAddCommGroup (PParabolic.Space n × ℝ))
    (inferInstance : NormedSpace ℝ (PParabolic.Space n × ℝ))
    (inferInstance : MeasurableSpace (PParabolic.Space n × ℝ))
    (volume : Measure (PParabolic.Space n × ℝ))
    (inferInstance : BorelSpace (PParabolic.Space n × ℝ))
    (inferInstance : FiniteDimensional ℝ (PParabolic.Space n × ℝ)) hhaar
    ℝ (inferInstance : NormedField ℝ) (inferInstance : NormedAlgebra ℝ ℝ)
    d.psiExtension φ (0,1) h1 h2 h3
    (fun z _ => d.psiExtension_smooth.differentiable (by norm_num) z)
    (fun z _ => hφ.differentiable (by norm_num) z)
  have hz1 : ∀ z, z ∉ d.Q →
      d.psiExtension z * (fderiv ℝ φ z) (0,1) = 0 := by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hz (d.psiExtension_support hs)), zero_mul]
  have hz2 : ∀ z, z ∉ d.Q → c3PsiTimeDerivative d z * φ z = 0 := by
    intro z hz
    have hzψ : z ∉ tsupport d.psiExtension := fun hs => hz (d.psiExtension_support hs)
    change (fderiv ℝ d.psiExtension z) (0,1) * φ z = 0
    rw [fderiv_of_notMem_tsupport ℝ hzψ, zero_apply, zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
  exact hglobal

private theorem c3TensorTimeIntegrationByParts {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (g : PParabolic.Space n → ℝ) (φ : ℝ → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hcg : HasCompactSupport g)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    (∫ t, ∫ x, c3PsiTimeDerivative d (x,t) * g x * φ t
      ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ t, ∫ x, d.psiExtension (x,t) * g x * deriv φ t
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let θ := c3TensorTest g φ
  have hθsmooth : ContDiff ℝ (⊤ : ℕ∞) θ := c3TensorTest_contDiff g φ hg hφ
  have hθcompact : HasCompactSupport θ := c3TensorTest_hasCompactSupport g φ hcg hcφ
  have hθderiv_cont : Continuous (fun z => (fderiv ℝ θ z) (0,1)) :=
    (hθsmooth.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hθderiv_compact : HasCompactSupport (fun z => (fderiv ℝ θ z) (0,1)) :=
    hθcompact.fderiv_apply ℝ (0,1)
  have hderiv (z : PParabolic.Space n × ℝ) :
      (fderiv ℝ θ z) (0,1) = g z.1 * deriv φ z.2 := by
    exact c3TensorTest_timeFderiv g φ z.1 z.2
      (hg.differentiable (by norm_num) _) (hφ.differentiable (by norm_num) _)
  have hleft : Integrable
      (fun z : PParabolic.Space n × ℝ => d.psiExtension z * (fderiv ℝ θ z) (0,1)) volume :=
    (d.psiExtension_smooth.continuous.mul hθderiv_cont).integrable_of_hasCompactSupport
      d.psiExtension_compact.mul_right
  have hright : Integrable
      (fun z : PParabolic.Space n × ℝ => c3PsiTimeDerivative d z * θ z) volume :=
    (c3PsiTimeDerivative_continuous d).mul hθsmooth.continuous
      |>.integrable_of_hasCompactSupport
        (c3PsiTimeDerivative_hasCompactSupport d).mul_right
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) := c3SpatialMeasure_finite d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hleftProd : Integrable
      (fun z : PParabolic.Space n × ℝ => d.psiExtension z * (fderiv ℝ θ z) (0,1))
        ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) := by
    rw [c3CylinderMeasure_eq d]
    exact hleft.restrict
  have hrightProd : Integrable
      (fun z : PParabolic.Space n × ℝ => c3PsiTimeDerivative d z * θ z)
        ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) := by
    rw [c3CylinderMeasure_eq d]
    exact hright.restrict
  have hIBP := c3PsiTimeIntegrationByParts d θ hθsmooth hθcompact
  change (∫ z, d.psiExtension z * (fderiv ℝ θ z) (0,1)
      ∂volume.restrict d.Q) =
    -(∫ z, c3PsiTimeDerivative d z * θ z ∂volume.restrict d.Q) at hIBP
  rw [← c3CylinderMeasure_eq d, integral_prod_symm _ hleftProd,
    integral_prod_symm _ hrightProd] at hIBP
  have hfinal :
      (∫ t, ∫ x, d.psiExtension (x,t) * g x * deriv φ t
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, ∫ x, c3PsiTimeDerivative d (x,t) * g x * φ t
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
    have htmp :
        -(∫ t, ∫ x, c3PsiTimeDerivative d (x,t) * g x * φ t
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ t, ∫ x, d.psiExtension (x,t) * g x * deriv φ t
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
      simpa [θ, c3TensorTest, hderiv, mul_assoc] using hIBP.symm
    linarith
  linarith

private theorem c3PsiValuePath_evolution_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    ∀ v : PParabolic.FunctionSpaces.ValueLp d.D,
      (∫ t, inner ℝ (c3PsiTimeDerivativeValuePath d t) v * φ t
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ t, inner ℝ (c3PsiValuePath d 2 t) v * deriv φ t
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let F := c3PsiTimeDerivativeValuePath d
  let B := c3PsiValuePath d 2
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  have hFcont : Continuous F := c3PsiTimeDerivativeValuePath_continuous d
  have hBcont : Continuous B := c3PsiValuePath_continuous d 2
  have hderiv_cont : Continuous (fun t => deriv φ t) :=
    hφ.continuous_deriv (by norm_num)
  have hderiv_compact : HasCompactSupport (fun t => deriv φ t) := by
    change HasCompactSupport (fun t => (fderiv ℝ φ t) (1 : ℝ))
    exact hcφ.fderiv_apply ℝ (1 : ℝ)
  have hFweighted_cont : Continuous (fun t => φ t • F t) :=
    hφ.continuous.smul hFcont
  have hBweighted_cont : Continuous (fun t => deriv φ t • B t) :=
    hderiv_cont.smul hBcont
  have hFweighted_compact : HasCompactSupport (fun t => φ t • F t) := by
    apply HasCompactSupport.of_support_subset_isCompact hcφ.isCompact
    intro t ht
    by_contra hnot
    have hzero : φ t • F t = 0 := by
      rw [image_eq_zero_of_notMem_tsupport hnot]
      simp
    exact ht hzero
  have hBweighted_compact : HasCompactSupport (fun t => deriv φ t • B t) := by
    apply HasCompactSupport.of_support_subset_isCompact hderiv_compact.isCompact
    intro t ht
    by_contra hnot
    have hzero : deriv φ t • B t = 0 := by
      rw [image_eq_zero_of_notMem_tsupport hnot]
      simp
    exact ht hzero
  have hFweighted : Integrable (fun t => φ t • F t) ν := by
    change Integrable (fun t => φ t • F t) (volume.restrict (Set.Ioo 0 d.T))
    exact (hFweighted_cont.integrable_of_hasCompactSupport hFweighted_compact).restrict
  have hBweighted : Integrable (fun t => deriv φ t • B t) ν := by
    change Integrable (fun t => deriv φ t • B t) (volume.restrict (Set.Ioo 0 d.T))
    exact (hBweighted_cont.integrable_of_hasCompactSupport hBweighted_compact).restrict
  let I : PParabolic.FunctionSpaces.ValueLp d.D := ∫ t, φ t • F t ∂ν
  let J : PParabolic.FunctionSpaces.ValueLp d.D := -(∫ t, deriv φ t • B t ∂ν)
  let S : Set (PParabolic.FunctionSpaces.ValueLp d.D) := {w | ∃ g : PParabolic.Space n → ℝ,
    ∃ hg : MemLp g 2 (PParabolic.FunctionSpaces.spatialMeasure d.D),
      w = hg.toLp g ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
        tsupport g ⊆ d.D}
  have hDense : Dense S := PParabolic.FunctionSpaces.Internal.dense_smoothCompactSupport_valueLp_tsupport_subset
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (c3Domain_isBounded d).measure_lt_top.ne
  have hDenseRange : DenseRange (fun w : S => (w : PParabolic.FunctionSpaces.ValueLp d.D)) :=
    denseRange_subtype_val.mpr hDense
  have htest (w : S) : inner ℝ I (w : PParabolic.FunctionSpaces.ValueLp d.D) =
      inner ℝ J (w : PParabolic.FunctionSpaces.ValueLp d.D) := by
    obtain ⟨g, hg, hgw, hgcont, hgc, _hgsupport⟩ := w.property
    have hFinner (t : ℝ) :
        inner ℝ (F t) (hg.toLp g) =
          ∫ x, c3PsiTimeDerivative d (x,t) * g x ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [c3PsiTimeDerivativeValuePath_ae d t, hg.coeFn_toLp] with x hFx hx
      rw [hFx, hx, Real.inner_apply]
    have hBinner (t : ℝ) :
        inner ℝ (B t) (hg.toLp g) =
          ∫ x, d.psiExtension (x,t) * g x ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [c3PsiValuePath_ae d 2 t, hg.coeFn_toLp] with x hBx hx
      rw [hBx, hx]
      simp [c3PsiSlice]
      ring
    have hIinner : inner ℝ I (hg.toLp g) =
        ∫ t, φ t * inner ℝ (F t) (hg.toLp g) ∂ν := by
      change inner ℝ (∫ t, φ t • F t ∂ν) (hg.toLp g) = _
      calc
        inner ℝ (∫ t, φ t • F t ∂ν) (hg.toLp g) =
            inner ℝ (hg.toLp g) (∫ t, φ t • F t ∂ν) := real_inner_comm _ _
        _ = ∫ t, inner ℝ (hg.toLp g) (φ t • F t) ∂ν :=
          (integral_inner hFweighted (hg.toLp g)).symm
        _ = ∫ t, φ t * inner ℝ (F t) (hg.toLp g) ∂ν := by
          apply integral_congr_ae
          filter_upwards [] with t
          simp [real_inner_comm, inner_smul_right]
    have hJinner : inner ℝ J (hg.toLp g) =
        -(∫ t, deriv φ t * inner ℝ (B t) (hg.toLp g) ∂ν) := by
      change inner ℝ (-(∫ t, deriv φ t • B t ∂ν)) (hg.toLp g) = _
      rw [inner_neg_left]
      calc
        -inner ℝ (∫ t, deriv φ t • B t ∂ν) (hg.toLp g) =
            -inner ℝ (hg.toLp g) (∫ t, deriv φ t • B t ∂ν) := by
              congr 1
              exact real_inner_comm _ _
        _ = -(∫ t, inner ℝ (hg.toLp g) (deriv φ t • B t) ∂ν) := by
          congr 1
          exact (integral_inner hBweighted (hg.toLp g)).symm
        _ = -(∫ t, deriv φ t * inner ℝ (B t) (hg.toLp g) ∂ν) := by
          congr 1
          apply integral_congr_ae
          filter_upwards [] with t
          simp [real_inner_comm, inner_smul_right]
    have hTensor := c3TensorTimeIntegrationByParts d g φ hgcont hgc hφ hcφ
    have hTensor' :
        (∫ t, (∫ x, c3PsiTimeDerivative d (x,t) * g x ∂PParabolic.FunctionSpaces.spatialMeasure d.D) * φ t ∂ν) =
        -(∫ t, (∫ x, d.psiExtension (x,t) * g x ∂PParabolic.FunctionSpaces.spatialMeasure d.D) * deriv φ t ∂ν) := by
      have hleft (t : ℝ) :
          (∫ x, c3PsiTimeDerivative d (x,t) * g x * φ t ∂PParabolic.FunctionSpaces.spatialMeasure d.D) =
            (∫ x, c3PsiTimeDerivative d (x,t) * g x ∂PParabolic.FunctionSpaces.spatialMeasure d.D) * φ t := by
        rw [← integral_mul_const]
      have hright (t : ℝ) :
          (∫ x, d.psiExtension (x,t) * g x * deriv φ t ∂PParabolic.FunctionSpaces.spatialMeasure d.D) =
            (∫ x, d.psiExtension (x,t) * g x ∂PParabolic.FunctionSpaces.spatialMeasure d.D) * deriv φ t := by
        rw [← integral_mul_const]
      calc
        _ = ∫ t, ∫ x, c3PsiTimeDerivative d (x,t) * g x * φ t
              ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂ν := by
                apply integral_congr_ae
                filter_upwards [] with t
                exact (hleft t).symm
        _ = -(∫ t, ∫ x, d.psiExtension (x,t) * g x * deriv φ t
              ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂ν) := hTensor
        _ = -(∫ t, (∫ x, d.psiExtension (x,t) * g x
              ∂PParabolic.FunctionSpaces.spatialMeasure d.D) * deriv φ t ∂ν) := by
                congr 1
                apply integral_congr_ae
                filter_upwards [] with t
                exact hright t
    rw [hgw]
    rw [hIinner, hJinner]
    simp_rw [hFinner, hBinner]
    simpa [mul_comm] using hTensor'
  have hIJ : I = J := by
    apply ext_inner_right ℝ
    intro w
    exact hDenseRange.induction_on w
      (isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id)) htest
  intro v
  have hleft :
      (∫ t, inner ℝ (F t) v * φ t ∂ν) = inner ℝ I v := by
    calc
      _ = ∫ t, inner ℝ v (φ t • F t) ∂ν := by
        apply integral_congr_ae
        filter_upwards [] with t
        simp [real_inner_comm, inner_smul_right]
        ring
      _ = inner ℝ v I := integral_inner hFweighted v
      _ = inner ℝ I v := real_inner_comm _ _
  have hright :
      (∫ t, inner ℝ (B t) v * deriv φ t ∂ν) =
        inner ℝ (∫ t, deriv φ t • B t ∂ν) v := by
    calc
      _ = ∫ t, inner ℝ v (deriv φ t • B t) ∂ν := by
        apply integral_congr_ae
        filter_upwards [] with t
        simp [real_inner_comm, inner_smul_right]
        ring
      _ = inner ℝ v (∫ t, deriv φ t • B t ∂ν) := integral_inner hBweighted v
      _ = inner ℝ (∫ t, deriv φ t • B t ∂ν) v := real_inner_comm _ _
  calc
    _ = inner ℝ I v := hleft
    _ = inner ℝ J v := congrArg (fun z : PParabolic.FunctionSpaces.ValueLp d.D => inner ℝ z v) hIJ
    _ = -(∫ t, inner ℝ (B t) v * deriv φ t ∂ν) := by
      rw [show J = -(∫ t, deriv φ t • B t ∂ν) from rfl, inner_neg_left]
      rw [← hright]

private theorem c3PsiEvolutionDerivativeIdentity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (G : d.XStar)
    (hG : PParabolic.Existence.Internal.sourceA6ResidualPairing p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (c3PsiDerivativeLP d) G) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d (c3PsiX d) G := by
  intro v φ hφ hcφ hφsupport
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let Jv : PParabolic.FunctionSpaces.ValueLp d.D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v
  have hsections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (c3PsiDerivativeLP d : PParabolic.Space n × ℝ → ℝ) (x,t) =
        c3PsiTimeDerivative d (x,t) := by
    let _ : IsFiniteMeasure μ := c3SpatialMeasure_finite d
    let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        (c3PsiDerivativeLP_ae d))
  have hFsection : ∀ᵐ t ∂ν,
      (c3PsiTimeDerivativeValuePath d t : PParabolic.Space n → ℝ) =ᵐ[μ]
        fun x => (c3PsiDerivativeLP d : PParabolic.Space n × ℝ → ℝ) (x,t) := by
    filter_upwards [hsections] with t ht
    filter_upwards [c3PsiTimeDerivativeValuePath_ae d t, ht] with x hF hx
    exact hF.trans hx.symm
  have hpair : ∀ᵐ t ∂ν, ∀ w : d.V,
      G t w = ∫ x, (c3PsiDerivativeLP d : PParabolic.Space n × ℝ → ℝ) (x,t) *
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w : PParabolic.Space n → ℝ) x ∂μ := hG
  have hGsection : ∀ᵐ t ∂ν,
      G t v = inner ℝ (c3PsiTimeDerivativeValuePath d t) Jv := by
    filter_upwards [hpair, hFsection] with t hp hf
    calc
      G t v = ∫ x, (c3PsiDerivativeLP d : PParabolic.Space n × ℝ → ℝ) (x,t) *
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂μ := hp v
      _ = inner ℝ (c3PsiTimeDerivativeValuePath d t) Jv := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hf] with x hx
        rw [← hx, Real.inner_apply]
  have hU : ∀ᵐ t ∂ν,
      c3PsiValuePath d 2 t = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((c3PsiX d).1 t) :=
    c3PsiX_HSlice_eq_ae d
  have hvalue : ∀ᵐ t ∂ν,
      inner ℝ (c3PsiValuePath d 2 t) Jv =
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((c3PsiX d).1 t)) Jv := by
    filter_upwards [hU] with t ht
    exact congrArg (fun z : PParabolic.FunctionSpaces.ValueLp d.D => inner ℝ z Jv) ht
  have hleft :
      (∫ t, G.1 t v * φ t ∂ν) =
        ∫ t, inner ℝ (c3PsiTimeDerivativeValuePath d t) Jv * φ t ∂ν := by
    apply integral_congr_ae
    filter_upwards [hGsection] with t ht
    exact congrArg (fun z : ℝ => z * φ t) ht
  have hright :
      (∫ t, inner ℝ (c3PsiValuePath d 2 t) Jv * deriv φ t ∂ν) =
        ∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((c3PsiX d).1 t)) Jv *
          deriv φ t ∂ν := by
    apply integral_congr_ae
    filter_upwards [hvalue] with t ht
    exact congrArg (fun z : ℝ => z * deriv φ t) ht
  calc
    _ = ∫ t, inner ℝ (c3PsiTimeDerivativeValuePath d t) Jv * φ t ∂ν := hleft
    _ = -(∫ t, inner ℝ (c3PsiValuePath d 2 t) Jv * deriv φ t ∂ν) :=
      c3PsiValuePath_evolution_identity d φ hφ hcφ Jv
    _ = -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((c3PsiX d).1 t)) Jv *
        deriv φ t ∂ν) := congrArg Neg.neg hright

private def c3ZeroEvolutionDerivativeStatement {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Prop :=
  ∀ v : d.V, ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, (0 : d.XStar).1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            ((0 : d.X).1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)

private theorem c3ZeroEvolutionDerivativeIdentity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : c3ZeroEvolutionDerivativeStatement d := by
  intro v φ _hφ _hcφ _hφsupport
  have hGzero : (0 : d.XStar).1 =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun _ => (0 : StrongDual ℝ d.V)) := by
    exact Lp.coeFn_zero _ _ _
  have huzero : (0 : d.X).1 =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun _ => (0 : d.V)) := by
    exact Lp.coeFn_zero _ _ _
  have hleft : (∫ t, (0 : d.XStar).1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) = 0 := by
    calc
      _ = ∫ t, (0 : ℝ) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
        apply integral_congr_ae
        filter_upwards [hGzero] with t ht
        rw [ht]
        simp only [zero_apply, zero_mul]
      _ = 0 := by simp
  have hzeroMap : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (0 : d.V) = (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) := map_zero _
  have hright : (∫ t, inner ℝ
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((0 : d.X).1 t))
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
      deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) = 0 := by
    calc
      _ = ∫ t, (0 : ℝ) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
        apply integral_congr_ae
        filter_upwards [huzero] with t ht
        have hval : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((0 : d.X).1 t) =
              (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) :=
          (congrArg (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ht).trans hzeroMap
        rw [hval]
        simp only [inner_zero_left, zero_mul]
      _ = 0 := by simp
  calc
    _ = 0 := hleft
    _ = -(0 : ℝ) := by norm_num
    _ = -(∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((0 : d.X).1 t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) := congrArg Neg.neg hright.symm


private def c3PsiSliceGraph {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D) : PParabolic.MixedGraph p hD := by
  let hmP : MemLp φ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict D
  let hmH : MemLp φ 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict D
  let z : PParabolic.FunctionSpaces.ZeroTraceClass p hD :=
    ⟨PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc,
      PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD φ hφ hc hs⟩
  let v : PParabolic.FunctionSpaces.ValueLp D := hmH.toLp φ
  have hcommon : (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v := by
    change (hmP.toLp φ : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (hmH.toLp φ : Lp ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    exact hmP.coeFn_toLp.trans hmH.coeFn_toLp.symm
  exact ⟨WithLp.toLp 1 (z, v), hcommon⟩

private def c3PsiGraphProfile {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ℝ → PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) :=
  fun t => c3PsiSliceGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (c3PsiSlice d t) (c3PsiSlice_smooth d t) (c3PsiSlice_hasCompactSupport d t)
    (c3PsiSlice_tsupport_subset d t)

def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (h : ℝ → d.H)
    (g : Lp ℝ ⊤ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
    (G : d.XStar) : Prop :=
  Continuous h ∧ h 0 = 0 ∧
  (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
    h t = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u.1 t)) ∧
  (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
    (h t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      (fun x => d.psiExtension (x,t))) ∧
  (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
    (u.1 t).val.fst.val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ∧
  (g : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)]
    (fun z => (fderiv ℝ d.psiExtension z) (0,1)) ∧
  PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T g G ∧
  (∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ → tsupport φ ⊆ d.Q →
    (∫ z in d.Q, d.psiExtension z * (fderiv ℝ φ z) (0,1)) =
      -(∫ z in d.Q, (fderiv ℝ d.psiExtension z) (0,1) * φ z)) ∧
  PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u G

def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneClaim {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) d.psiExtension ∧ HasCompactSupport d.psiExtension ∧
  tsupport d.psiExtension ⊆ d.Q ∧
  ∃ (u : d.X) (h : ℝ → d.H)
    (g : Lp ℝ ⊤ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
    (G : d.XStar), PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d u h g G

private def c3ObstacleAdmissibilityStepTwoData {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X)
    (g : Lp ℝ ⊤ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
    (G : d.XStar) : Prop :=
  (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u.1 t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
        (fun x => d.psiExtension (x,t))) ∧
  (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
    d.psiExtension (x,t) ≤
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u.1 t) : PParabolic.Space n → ℝ) x) ∧
  (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
    d.psiExtension (x,t) ≤ 0) ∧
  (g : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)]
    (fun z => (fderiv ℝ d.psiExtension z) (0,1)) ∧
  PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T g G ∧
  (∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ → tsupport φ ⊆ d.Q →
    (∫ z in d.Q, d.psiExtension z * (fderiv ℝ φ z) (0,1)) =
      -(∫ z in d.Q, (fderiv ℝ d.psiExtension z) (0,1) * φ z)) ∧
  (∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ → tsupport φ ⊆ d.Q →
    (∫ z in d.Q, (0 : ℝ) * (fderiv ℝ φ z) (0,1)) =
      -(∫ z in d.Q, (0 : ℝ) * φ z)) ∧
  PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u G ∧ c3ZeroEvolutionDerivativeStatement d

private def c3ObstacleAdmissibilityStepTwoClaim {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Prop :=
  ∃ (u : d.X)
    (g : Lp ℝ ⊤ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
    (G : d.XStar), c3ObstacleAdmissibilityStepTwoData d u g G

private def c3ObstacleAdmissibilityConclusion {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) d.psiExtension ∧ HasCompactSupport d.psiExtension ∧
  tsupport d.psiExtension ⊆ d.Q ∧
  ∃ (u : d.X) (h : ℝ → d.H)
    (g : Lp ℝ ⊤ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
    (G : d.XStar),
      PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d u h g G ∧
      c3ObstacleAdmissibilityStepTwoData d u g G

private theorem c3ObstacleAdmissibilityData {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ∃ (u : d.X) (h : ℝ → d.H)
      (g : Lp ℝ ⊤ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
      (G : d.XStar),
      PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d u h g G ∧
      c3ObstacleAdmissibilityStepTwoData d u g G := by
  let hdual := c3PsiDualResidual_exists d
  let G := hdual.choose
  have hG := hdual.choose_spec
  have hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (c3PsiValuePath d 2 t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
        (fun x => d.psiExtension (x,t)) := by
    filter_upwards [] with t
    exact c3PsiValuePath_ae d 2 t
  have hgder := c3PsiDerivativeLP_ae d
  have hpsiLe : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      d.psiExtension (x,t) ≤
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          ((c3PsiX d).1 t) : PParabolic.Space n → ℝ) x := by
    filter_upwards [c3PsiX_value_profile_ae d] with t ht
    filter_upwards [ht] with x hx
    exact hx.symm.le
  have hzeroLe : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      d.psiExtension (x,t) ≤ 0 := by
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
    filter_upwards [ae_restrict_mem
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius).measurableSet] with x hx
    exact d.psi_nonpos (x,t) ⟨hx, ht⟩
  have hzeroTest : ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ d.Q →
      (∫ z in d.Q, (0 : ℝ) * (fderiv ℝ φ z) (0,1)) =
        -(∫ z in d.Q, (0 : ℝ) * φ z) := by
    intro φ hφ hcφ _hφQ
    simp
  refine ⟨c3PsiX d, c3PsiValuePath d 2, c3PsiDerivativeLP d, G, ?_, ?_⟩
  · refine ⟨c3PsiValuePath_continuous d 2, ?_, c3PsiX_HSlice_eq_ae d,
      hrep, c3PsiX_zeroTrace_ae d, hgder, hG, ?_, ?_⟩
    · simpa using c3PsiValuePath_eq_zero_of_time_not_mem d 2 0 (by simp)
    · intro φ hφ hcφ _hφQ
      exact c3PsiTimeIntegrationByParts d φ hφ hcφ
    · exact c3PsiEvolutionDerivativeIdentity d G hG
  · refine ⟨c3PsiX_value_profile_ae d, hpsiLe, hzeroLe, hgder, hG, ?_, hzeroTest,
      c3PsiEvolutionDerivativeIdentity d G hG, c3ZeroEvolutionDerivativeIdentity d⟩
    intro φ hφ hcφ _hφQ
    exact c3PsiTimeIntegrationByParts d φ hφ hcφ

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.c3_obstacle_admissibility_step_one {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneClaim d := by
  let hdual := Wiener.Resolutivity.Obstacle.c3PsiDualResidual_exists d
  let G := hdual.choose
  have hG := hdual.choose_spec
  have hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (Wiener.Resolutivity.Obstacle.c3PsiValuePath d 2 t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
        (fun x => d.psiExtension (x,t)) := by
    filter_upwards [] with t
    exact Wiener.Resolutivity.Obstacle.c3PsiValuePath_ae d 2 t
  have hgder := Wiener.Resolutivity.Obstacle.c3PsiDerivativeLP_ae d
  refine ⟨d.psiExtension_smooth, d.psiExtension_compact, d.psiExtension_support,
    Wiener.Resolutivity.Obstacle.c3PsiX d, Wiener.Resolutivity.Obstacle.c3PsiValuePath d 2, Wiener.Resolutivity.Obstacle.c3PsiDerivativeLP d, G, ?_⟩
  refine ⟨Wiener.Resolutivity.Obstacle.c3PsiValuePath_continuous d 2, ?_, Wiener.Resolutivity.Obstacle.c3PsiX_HSlice_eq_ae d,
    hrep, Wiener.Resolutivity.Obstacle.c3PsiX_zeroTrace_ae d, hgder, hG, ?_, ?_⟩
  · simpa using Wiener.Resolutivity.Obstacle.c3PsiValuePath_eq_zero_of_time_not_mem d 2 0 (by simp)
  · intro φ hφ hcφ _hφQ
    exact Wiener.Resolutivity.Obstacle.c3PsiTimeIntegrationByParts d φ hφ hcφ
  · exact Wiener.Resolutivity.Obstacle.c3PsiEvolutionDerivativeIdentity d G hG

private theorem c3_obstacle_admissibility_step_two {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : c3ObstacleAdmissibilityStepTwoClaim d := by
  let hdual := c3PsiDualResidual_exists d
  let G := hdual.choose
  have hG := hdual.choose_spec
  have hpsiLe : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      d.psiExtension (x,t) ≤
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          ((c3PsiX d).1 t) : PParabolic.Space n → ℝ) x := by
    filter_upwards [c3PsiX_value_profile_ae d] with t ht
    filter_upwards [ht] with x hx
    exact hx.symm.le
  have hzeroLe : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      d.psiExtension (x,t) ≤ 0 := by
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
    filter_upwards [ae_restrict_mem
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius).measurableSet] with x hx
    exact d.psi_nonpos (x,t) ⟨hx, ht⟩
  have hgder := c3PsiDerivativeLP_ae d
  have hzeroTest : ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ d.Q →
      (∫ z in d.Q, (0 : ℝ) * (fderiv ℝ φ z) (0,1)) =
        -(∫ z in d.Q, (0 : ℝ) * φ z) := by
    intro φ hφ hcφ _hφQ
    simp
  refine ⟨c3PsiX d, c3PsiDerivativeLP d, G,
    c3PsiX_value_profile_ae d, hpsiLe, hzeroLe, hgder, hG, ?_, hzeroTest,
    c3PsiEvolutionDerivativeIdentity d G hG, c3ZeroEvolutionDerivativeIdentity d⟩
  intro φ hφ hcφ _hφQ
  exact c3PsiTimeIntegrationByParts d φ hφ hcφ

private theorem c3_obstacle_admissibility {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : c3ObstacleAdmissibilityConclusion d := by
  refine ⟨d.psiExtension_smooth, d.psiExtension_compact, d.psiExtension_support, ?_⟩
  exact c3ObstacleAdmissibilityData d

end Wiener.Resolutivity.Obstacle

end
