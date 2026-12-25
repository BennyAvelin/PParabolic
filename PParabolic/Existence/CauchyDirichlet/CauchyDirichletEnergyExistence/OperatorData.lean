/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
import PParabolic.Equation.Operator.FluxLpContinuity
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
import PParabolic.Equation.Operator.Flux.Singular
import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualProfileSource
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingLimits
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! Source operator and forcing data for the unpenalized lifted evolution. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Dirichlet

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ClmSpace (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ClmModule (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Module ℝ (E →L[ℝ] F) :=
  (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ClmSpace E F).toModule

/-- The gradient of the actual smooth lift, in the source Euclidean carrier. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (t : PParabolic.FunctionSpaces.Evolution.Time a b)
    (x : PParabolic.Space n) : PParabolic.HilbertVec n :=
  PParabolic.HilbertVec.ofVec (fun i =>
    (fderiv ℝ (fun y : PParabolic.Space n => F.toFun (y, t.val)) x (Pi.single i 1)))

/-- The time derivative of the actual smooth lift. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (t : PParabolic.FunctionSpaces.Evolution.Time a b)
    (x : PParabolic.Space n) : ℝ :=
  (fderiv ℝ F.toFun (x, t.val)) ((0 : PParabolic.Space n), (1 : ℝ))

/-- The actual gradient projection from the source graph triple to its Lp gradient. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) :
    PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
  (WithLp.sndL p.q ℝ (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))).comp
    ((PParabolic.FunctionSpaces.Internal.sobolevGraph p hD).subtypeL.comp
      ((PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp
        ((WithLp.fstL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) (PParabolic.FunctionSpaces.ValueLp D)).comp
          (PParabolic.MixedGraph p hD).subtypeL)))

/-- The actual value projection from the source graph triple to its Lp value. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ValueProjection {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) :
    PParabolic.MixedGraph p hD →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
  (WithLp.fstL p.q ℝ (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))).comp
    ((PParabolic.FunctionSpaces.Internal.sobolevGraph p hD).subtypeL.comp
      ((PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp
        ((WithLp.fstL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) (PParabolic.FunctionSpaces.ValueLp D)).comp
          (PParabolic.MixedGraph p hD).subtypeL)))

/-- Pair a scalar Lp dual density with the source graph's scalar value. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      StrongDual ℝ (PParabolic.MixedGraph p hD) := by
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : NormedSpace ℝ
      (PParabolic.MixedGraph p hD →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) := inferInstance
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let P : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ] ℝ :=
    (innerSL ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure D) p.dual.q p.q
  exact ((ContinuousLinearMap.compL ℝ (PParabolic.MixedGraph p hD)
      (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) ℝ).flip (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ValueProjection p hD)).comp P

noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDual {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (f : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap p hD f

/-- Pair a flux density with the source graph's Euclidean weak gradient. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : NormedSpace ℝ
      (PParabolic.MixedGraph p hD →L[ℝ]
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) := inferInstance
  ((ContinuousLinearMap.compL ℝ (PParabolic.MixedGraph p hD)
    (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) ℝ).flip
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD)).comp
        (PParabolic.Analysis.Internal.fluxLpPairing (μ := PParabolic.FunctionSpaces.spatialMeasure D) (n := n) p)

noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDual {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (f : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD f


theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let B : PParabolic.Space n × ℝ → PParabolic.Space n →L[ℝ] ℝ := fun z =>
    (fderiv ℝ F.toFun z).comp (ContinuousLinearMap.inl ℝ (PParabolic.Space n) ℝ)
  let T : (PParabolic.Space n →L[ℝ] ℝ) →L[ℝ] PParabolic.HilbertVec n :=
    (PParabolic.HilbertVec.ofVecL n).comp (ContinuousLinearMap.pi
      (fun i : Fin n => ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)))
  have hBc : ContinuousOn B F.neighborhood :=
    (F.smooth.continuousOn_fderiv_of_isOpen F.isOpen (by norm_num)).clm_comp
      continuousOn_const
  have hK := hDb.isCompact_closure.prod (isCompact_Icc (a := a) (b := b))
  obtain ⟨C, hC⟩ := hK.bddAbove_image (hBc.mono F.contains).norm
  have hBcont : Continuous (fun x : D => B (x.val, t.val)) := by
    apply hBc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
    intro x
    exact F.contains ⟨subset_closure x.property, (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).property⟩
  have hgradient (x : D) :
      PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =
        T (B (x.val, t.val)) := by
    have hpt : (x.val, t.val) ∈ F.neighborhood :=
      F.contains ⟨subset_closure x.property, (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).property⟩
    have hwhole : DifferentiableAt ℝ F.toFun (x.val, t.val) :=
      (F.smooth.differentiableOn (by norm_num)).differentiableAt
        (F.isOpen.mem_nhds hpt)
    have hs : HasFDerivAt (fun y : PParabolic.Space n => F.toFun (y, t.val))
        (B (x.val, t.val)) x.val :=
      hwhole.hasFDerivAt.comp x.val (hasFDerivAt_prodMk_left x.val t.val)
    change T (fderiv ℝ (fun y : PParabolic.Space n => F.toFun (y, t.val)) x.val) = _
    rw [hs.fderiv]
  have hgradcont : Continuous
      (fun x : D => PParabolic.Existence.Internal.Replacement.liftingGradient F x
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    rw [show (fun x : D => PParabolic.Existence.Internal.Replacement.liftingGradient F x
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) = fun x => T (B (x.val, t.val)) from by
          funext x; exact hgradient x]
    exact T.continuous.comp hBcont
  have hgradbound (x : D) :
      ‖PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ≤
        ‖T‖ * max C 0 := by
    rw [hgradient]
    calc
      ‖T (B (x.val, t.val))‖ ≤ ‖T‖ * ‖B (x.val, t.val)‖ := T.le_opNorm _
      _ ≤ ‖T‖ * max C 0 := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg T)
        exact (hC (Set.mem_image_of_mem _
          ⟨subset_closure x.property, (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).property⟩)).trans
          (le_max_left _ _)
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D hD) := ⟨by
    rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]
    exact hDb.measure_lt_top⟩
  have hmD : MemLp
      (fun x : D => PParabolic.Existence.Internal.Replacement.liftingGradient F x
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) p.q
      (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D hD) :=
    MemLp.of_bound hgradcont.aestronglyMeasurable (‖T‖ * max C 0)
      (Filter.Eventually.of_forall hgradbound)
  have hmp : MeasurePreserving (Subtype.val : D → PParabolic.Space n)
      (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D hD) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ⟨measurable_subtype_coe,
      map_comap_subtype_coe hD.measurableSet volume⟩
  rw [← hmp.map_eq]
  exact (MeasurableEmbedding.subtype_coe hD.measurableSet).memLp_map_measure_iff.mpr hmD

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftTimeDerivative {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let T : PParabolic.Space n × ℝ → ℝ := fun z =>
    (fderiv ℝ F.toFun z) ((0 : PParabolic.Space n), (1 : ℝ))
  have hTc : ContinuousOn T F.neighborhood :=
    (F.smooth.continuousOn_fderiv_of_isOpen F.isOpen (by norm_num)).clm_apply
      continuousOn_const
  have hK := hDb.isCompact_closure.prod (isCompact_Icc (a := a) (b := b))
  obtain ⟨C, hC⟩ := hK.bddAbove_image (hTc.mono F.contains).norm
  have hTcont : Continuous (fun x : D => T (x.val, t.val)) := by
    apply hTc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
    intro x
    exact F.contains ⟨subset_closure x.property, (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).property⟩
  have hTbound (x : D) : ‖T (x.val, t.val)‖ ≤ max C 0 :=
    (hC (Set.mem_image_of_mem _
      ⟨subset_closure x.property, (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).property⟩)).trans
        (le_max_left _ _)
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D hD) := ⟨by
    rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]
    exact hDb.measure_lt_top⟩
  have hmD : MemLp (fun x : D => T (x.val, t.val)) p.dual.q
      (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D hD) :=
    MemLp.of_bound hTcont.aestronglyMeasurable (max C 0)
      (Filter.Eventually.of_forall hTbound)
  have hmp : MeasurePreserving (Subtype.val : D → PParabolic.Space n)
      (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D hD) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ⟨measurable_subtype_coe,
      map_comap_subtype_coe hD.measurableSet volume⟩
  rw [← hmp.map_eq]
  exact (MeasurableEmbedding.subtype_coe hD.measurableSet).memLp_map_measure_iff.mpr hmD

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftDerivatives_bounded {n : ℕ} {D : Set (PParabolic.Space n)}
    (_hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (x : PParabolic.Space n), x ∈ D →
        ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x‖ ≤ C ∧
        ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x‖ ≤ C := by
  let B : PParabolic.Space n × ℝ → PParabolic.Space n →L[ℝ] ℝ := fun z =>
    (fderiv ℝ F.toFun z).comp (ContinuousLinearMap.inl ℝ (PParabolic.Space n) ℝ)
  let T : (PParabolic.Space n →L[ℝ] ℝ) →L[ℝ] PParabolic.HilbertVec n :=
    (PParabolic.HilbertVec.ofVecL n).comp (ContinuousLinearMap.pi
      (fun i : Fin n => ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)))
  let U : PParabolic.Space n × ℝ → ℝ := fun z =>
    (fderiv ℝ F.toFun z) ((0 : PParabolic.Space n), (1 : ℝ))
  have hBc : ContinuousOn B F.neighborhood :=
    (F.smooth.continuousOn_fderiv_of_isOpen F.isOpen (by norm_num)).clm_comp
      continuousOn_const
  have hUc : ContinuousOn U F.neighborhood :=
    (F.smooth.continuousOn_fderiv_of_isOpen F.isOpen (by norm_num)).clm_apply
      continuousOn_const
  have hK := hDb.isCompact_closure.prod (isCompact_Icc (a := a) (b := b))
  obtain ⟨CB, hCB⟩ := hK.bddAbove_image (hBc.mono F.contains).norm
  obtain ⟨CU, hCU⟩ := hK.bddAbove_image (hUc.mono F.contains).norm
  let CB₀ := max CB 0
  let CU₀ := max CU 0
  let C := max (‖T‖ * CB₀) CU₀
  have hprod : 0 ≤ ‖T‖ * CB₀ :=
    mul_nonneg (norm_nonneg T) (le_max_right _ _)
  have hC : 0 ≤ C := le_trans hprod (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro t x hx
  let xD : D := ⟨x, hx⟩
  have hpt : (x, t.val) ∈ F.neighborhood :=
    F.contains ⟨subset_closure hx, (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).property⟩
  have hBbound : ‖B (x, t.val)‖ ≤ CB₀ :=
    (hCB (Set.mem_image_of_mem _
      ⟨subset_closure hx, (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).property⟩)).trans
        (le_max_left _ _)
  have hUbound : ‖U (x, t.val)‖ ≤ CU₀ :=
    (hCU (Set.mem_image_of_mem _
      ⟨subset_closure hx, (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).property⟩)).trans
        (le_max_left _ _)
  have hwhole : DifferentiableAt ℝ F.toFun (x, t.val) :=
    (F.smooth.differentiableOn (by norm_num)).differentiableAt
      (F.isOpen.mem_nhds hpt)
  have hs : HasFDerivAt (fun y : PParabolic.Space n => F.toFun (y, t.val))
      (B (x, t.val)) x :=
    hwhole.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t.val)
  have hgradient : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x = T (B (x, t.val)) := by
    change T (fderiv ℝ (fun y : PParabolic.Space n => F.toFun (y, t.val)) x) = _
    rw [hs.fderiv]
  have hgrad : ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x‖ ≤ ‖T‖ * CB₀ := by
    rw [hgradient]
    calc
      ‖T (B (x, t.val))‖ ≤ ‖T‖ * ‖B (x, t.val)‖ := T.le_opNorm _
      _ ≤ ‖T‖ * CB₀ := by
        apply mul_le_mul_of_nonneg_left hBbound (norm_nonneg T)
  have htime : ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x‖ ≤ CU₀ := by
    change ‖U (x, t.val)‖ ≤ CU₀
    exact hUbound
  exact ⟨hgrad.trans (le_max_left _ _), htime.trans (le_max_right _ _)⟩

/-- The source Lp-class of the actual spatial gradient of the smooth lift. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
  (PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t).toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t)

/-- The source Lp-class of the actual time derivative of the smooth lift. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
  (PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftTimeDerivative p hD hDb F t).toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t)

private theorem dd12LiftLp_norm_bounds {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ Mt Mg Mf : ℝ, 0 ≤ Mt ∧ 0 ≤ Mg ∧ 0 ≤ Mf ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp p hD hDb F t‖ ≤ Mt ∧
        ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ ≤ Mg ∧
        ‖PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t)‖ ≤ Mf := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := ⟨by
    rw [PParabolic.FunctionSpaces.spatialMeasure, Measure.restrict_apply_univ]
    exact hDb.measure_lt_top⟩
  obtain ⟨C, hC, hCpoint⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftDerivatives_bounded hD hDb F
  let μfac : ℝ := (measureUnivNNReal (PParabolic.FunctionSpaces.spatialMeasure D) : ℝ)
  let Mt := μfac ^ p.dual.q.toReal⁻¹ * C
  let Mg := μfac ^ p.q.toReal⁻¹ * C
  let Mf := μfac ^ p.dual.q.toReal⁻¹ * C ^ (p.val - 1)
  have hμfac : 0 ≤ μfac := by
    dsimp [μfac]
    positivity
  have hMt : 0 ≤ Mt :=
    mul_nonneg (Real.rpow_nonneg hμfac _) hC
  have hMg : 0 ≤ Mg :=
    mul_nonneg (Real.rpow_nonneg hμfac _) hC
  have hMf : 0 ≤ Mf :=
    mul_nonneg (Real.rpow_nonneg hμfac _)
      (Real.rpow_nonneg hC _)
  refine ⟨Mt, Mg, Mf, hMt, hMg, hMf, ?_⟩
  intro t
  have htime : ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp p hD hDb F t‖ ≤ Mt := by
    apply Lp.norm_le_of_ae_bound hC
    filter_upwards [(PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftTimeDerivative p hD hDb F t).coeFn_toLp,
      ae_restrict_mem hD.measurableSet] with x hLp hx
    change ‖(PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftTimeDerivative p hD hDb F t).toLp
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t) x‖ ≤ C
    rw [hLp]
    exact (hCpoint t x hx).2
  have hgrad : ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ ≤ Mg := by
    apply Lp.norm_le_of_ae_bound hC
    filter_upwards [(PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t).coeFn_toLp,
      ae_restrict_mem hD.measurableSet] with x hLp hx
    change ‖(PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t).toLp
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t) x‖ ≤ C
    rw [hLp]
    exact (hCpoint t x hx).1
  have hflux : ‖PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t)‖ ≤ Mf := by
    apply Lp.norm_le_of_ae_bound (Real.rpow_nonneg hC (p.val - 1))
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t),
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t).coeFn_toLp,
      ae_restrict_mem hD.measurableSet] with x hflux hgrad hx
    rw [hflux]
    change ‖PParabolic.Equation.pFlux p ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t).toLp
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t) x)‖ ≤ C ^ (p.val - 1)
    rw [hgrad, PParabolic.Equation.Internal.norm_pFlux]
    exact Real.rpow_le_rpow (norm_nonneg _) (hCpoint t x hx).1
      (sub_nonneg.mpr p.one_lt.le)
  exact ⟨htime, hgrad, hflux⟩


/-- The singular flux estimate gives the Lp to Lp' continuity modulus. -/
private theorem norm_pFluxLp_difference_le_singular {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (b c : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Equation.Internal.pFluxLp p b - PParabolic.Equation.Internal.pFluxLp p c‖ ≤
      (2 : ℝ) ^ (2 - p.val) * ‖b - c‖ ^ (p.val - 1) := by
  let K : ℝ := (2 : ℝ) ^ (2 - p.val)
  let r : ℝ := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  have hK : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  have hq : p.dual.q * ENNReal.ofReal r = p.q := by
    rw [PParabolic.Exponent.dual_q, PParabolic.Exponent.q, ← ENNReal.ofReal_mul
      (show 0 ≤ p.conjugate from (Real.HolderConjugate.conjExponent p.one_lt).symm.nonneg)]
    congr 1
    change p.val / (p.val - 1) * (p.val - 1) = p.val
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt p.one_lt))
  have hleft : eLpNorm (fun x => PParabolic.Equation.pFlux p (b x) - PParabolic.Equation.pFlux p (c x)) p.dual.q μ =
      ‖PParabolic.Equation.Internal.pFluxLp p b - PParabolic.Equation.Internal.pFluxLp p c‖ₑ := by
    rw [Lp.enorm_def]
    apply eLpNorm_congr_ae
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p b, PParabolic.Equation.Internal.coeFn_pFluxLp p c,
      Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p b) (PParabolic.Equation.Internal.pFluxLp p c)] with x hb hc hs
    rw [hs]
    simp only [Pi.sub_apply, hb, hc]
  have hsub : eLpNorm (fun x => b x - c x) p.q μ = ‖b-c‖ₑ := by
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae (Lp.coeFn_sub b c).symm
  have hraw : eLpNorm (fun x => PParabolic.Equation.pFlux p (b x) - PParabolic.Equation.pFlux p (c x)) p.dual.q μ ≤
      ENNReal.ofReal K * eLpNorm (fun x => b x-c x) p.q μ ^ r := by
    calc
      _ ≤ eLpNorm (fun x => K * ‖b x-c x‖ ^ r) p.dual.q μ := by
        have hcont := PParabolic.Equation.Internal.continuous_pFlux (n := n) p
        apply eLpNorm_mono_ae ((hcont.comp_aestronglyMeasurable (Lp.memLp b).aestronglyMeasurable).sub
          (hcont.comp_aestronglyMeasurable (Lp.memLp c).aestronglyMeasurable))
        filter_upwards [] with x
        have h := PParabolic.Equation.Internal.pFlux_holder p hp (b x) (c x)
        have hnonneg : 0 ≤ K * ‖b x - c x‖ ^ r :=
          mul_nonneg hK.le (Real.rpow_nonneg (norm_nonneg _) _)
        simpa only [Pi.sub_apply, K, r, Real.norm_of_nonneg hnonneg] using h
      _ = ENNReal.ofReal K * eLpNorm (fun x => ‖b x-c x‖ ^ r) p.dual.q μ := by
        rw [show (fun x => K * ‖b x-c x‖ ^ r) =
          K • (fun x => ‖b x-c x‖ ^ r) from by funext x; simp]
        rw [eLpNorm_const_smul]
        congr 1
        rw [← ofReal_norm, Real.norm_of_nonneg hK.le]
      _ = ENNReal.ofReal K * eLpNorm (fun x => b x-c x) p.q μ ^ r := by
        have hm : AEStronglyMeasurable (fun x => b x - c x) μ :=
          (Lp.memLp b).aestronglyMeasurable.sub (Lp.memLp c).aestronglyMeasurable
        rw [eLpNorm_norm_rpow _ hm hr, hq]
  have hnorm : ‖PParabolic.Equation.Internal.pFluxLp p b-PParabolic.Equation.Internal.pFluxLp p c‖ₑ ≤
      ENNReal.ofReal K * ‖b-c‖ₑ ^ r := by
    rw [← hleft, ← hsub]
    exact hraw
  have hfin : ENNReal.ofReal K * ‖b-c‖ₑ ^ r ≠ ⊤ := by finiteness
  have ht := ENNReal.toReal_mono hfin hnorm
  simp only [← ofReal_norm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal hK.le] at ht
  simpa only [K, r] using ht

/-- The p-flux map on the source Lp class is norm-continuous in every range. -/
private theorem continuous_pFluxLp_dd12 {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    :
    Continuous (PParabolic.Equation.Internal.pFluxLp (μ := PParabolic.FunctionSpaces.spatialMeasure D) (n := n) p) := by
  by_cases hp : 2 < p.val
  · exact PParabolic.Existence.Internal.Replacement.continuous_pFluxLp_source p hp
  · apply continuous_iff_continuousAt.mpr
    intro c
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    let K : ℝ := (2 : ℝ) ^ (2-p.val)
    let r : ℝ := p.val-1
    have hr : 0 < r := sub_pos.mpr p.one_lt
    have harg : Tendsto (fun b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) => ‖b-c‖)
        (𝓝 c) (𝓝 0) := by
      have hsub : Tendsto
          (fun b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) => b - c)
          (𝓝 c) (𝓝 (c-c)) := by
        exact (tendsto_id : Tendsto (fun b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) => b)
          (𝓝 c) (𝓝 c)).sub
            (tendsto_const_nhds : Tendsto (fun _ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) => c)
              (𝓝 c) (𝓝 c))
      simpa only [sub_self, norm_zero] using hsub.norm
    have hbound : Tendsto (fun b => K * ‖b-c‖ ^ r) (𝓝 c) (𝓝 0) := by
      have h := (harg.rpow_const (Or.inr hr.le)).const_mul K
      simpa only [K, r, Real.zero_rpow hr.ne', mul_zero] using h
    exact squeeze_zero (fun b => norm_nonneg _)
      (fun b => norm_pFluxLp_difference_le_singular p (le_of_not_gt hp) b c) hbound

/-- The shifted operator on the source graph triple, with the source lift fixed. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD) :
    StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDual p hD
    (PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v) -
      PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t))

/-- The forcing on the source graph triple, with the source lift fixed. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) : StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  (-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap p hD)
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp p hD hDb F t) +
    (-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD)
      (PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t))

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection_apply {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (v : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v = v.val.fst.val.snd := by
  rfl

private theorem dd12ValueProjection_apply {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (v : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ValueProjection p hD v = v.val.fst.val.fst := by
  rfl

private theorem dd12FluxDensityToDual_apply {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (f : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDual p hD f v =
      ∫ x, inner ℝ (f x) (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  change PParabolic.Analysis.Internal.fluxLpPairing p f (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v) = _
  rw [PParabolic.Analysis.Internal.fluxLpPairing_apply, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection_apply]

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDual_apply {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (f : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDual p hD f v =
      ∫ x, f x * v.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  change ((innerSL ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure D)
      p.dual.q p.q f) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ValueProjection p hD v) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral, Wiener.Resolutivity.Dirichlet.dd12ValueProjection_apply]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [innerSL_apply_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator_apply {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v z : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z =
      ∫ x, inner ℝ
        (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x + v.val.fst.val.snd x) -
          PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x)) (z.val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator, Wiener.Resolutivity.Dirichlet.dd12FluxDensityToDual_apply,
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection_apply p hD v]
  apply integral_congr_ae
  filter_upwards [
    Lp.coeFn_add (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t)
      (v.val.fst.val.snd),
    PParabolic.Equation.Internal.coeFn_pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t +
      v.val.fst.val.snd),
    PParabolic.Equation.Internal.coeFn_pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t),
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t).coeFn_toLp,
    Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t +
      v.val.fst.val.snd)) (PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t))]
      with x hadd hflux hbase hlift hsub
  rw [hsub]
  change inner ℝ
      (PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t + v.val.fst.val.snd) x -
        PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t) x)
      (z.val.fst.val.snd x) = _
  have hlift' : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t x = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x := by
    simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp] using hlift
  rw [hflux, hbase, hadd]
  simp only [Pi.add_apply]
  rw [hlift']

private theorem dd12Forcing_apply {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v =
      -(∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp p hD hDb F t x *
        v.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
      ∫ x, inner ℝ
        (PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t) x)
        (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  delta PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing
  change -(PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDual p hD
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp p hD hDb F t) v) -
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDual p hD
      (PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t)) v = _
  rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDual_apply, dd12FluxDensityToDual_apply]

/-- The forcing pairing is the source formula for the actual derivatives of F. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing_apply_actual {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v =
      -(∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x * v.val.fst.val.fst x
        ∂PParabolic.FunctionSpaces.spatialMeasure D) -
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x))
        (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  rw [Wiener.Resolutivity.Dirichlet.dd12Forcing_apply]
  have htime : (fun x : PParabolic.Space n =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp p hD hDb F t x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t := by
    filter_upwards [(PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftTimeDerivative p hD hDb F t).coeFn_toLp] with x hx
    simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp] using hx
  have hgrad : (fun x : PParabolic.Space n =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t := by
    filter_upwards [(PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t).coeFn_toLp] with x hx
    simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp] using hx
  have hflux : (fun x : PParabolic.Space n =>
      PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t) x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x) := by
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t), hgrad]
      with x hx hg
    rw [hx, hg]
  have hscalarAE : (fun x : PParabolic.Space n =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp p hD hDb F t x * v.val.fst.val.fst x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x * v.val.fst.val.fst x := by
    filter_upwards [htime] with x hx
    rw [hx]
  have hscalar := integral_congr_ae hscalarAE
  have hvectorAE : (fun x : PParabolic.Space n =>
      inner ℝ (PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t) x)
        (v.val.fst.val.snd x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x))
        (v.val.fst.val.snd x) := by
    filter_upwards [hflux] with x hx
    rw [hx]
  have hvector := integral_congr_ae hvectorAE
  rw [hscalar, hvector]

private theorem continuous_dd12LiftGradientLp {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t) := by
  obtain ⟨G,hG,hGc,hEq⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  obtain ⟨l,hlc,_hvalue,hgrad⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth
      p hD hDb G hG hGc
  have hpath : Continuous (fun s : ℝ => (l s).val.snd) :=
    (WithLp.continuous_snd p.q _ _).comp
      (continuous_subtype_val.comp hlc)
  have hsource (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t = (l t.val).val.snd := by
    apply Lp.ext
    filter_upwards [
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t).coeFn_toLp,
      ae_restrict_mem hD.measurableSet,
      hgrad t.val] with x hLp hx hGgrad
    have hderiv :=
      PParabolic.Existence.Internal.Replacement.lifting_derivatives_of_local_extension F G hG hEq
        ⟨x,hx⟩ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have hraw : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x =
        PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => G (y,t.val)) x := by
      simpa [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient, PParabolic.Existence.Internal.Replacement.liftingGradient] using hderiv.1
    calc
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t x = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x := hLp
      _ = PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => G (y,t.val)) x := hraw
      _ = (l t.val).val.snd x := hGgrad.symm
  have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t) = fun t => (l t.val).val.snd := by
    funext t
    exact hsource t
  rw [heq]
  exact hpath.comp continuous_subtype_val

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.continuous_dd12LiftTimeDerivativeLp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp p hD hDb F t) := by
  obtain ⟨G,hG,hGc,hEq⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let B : PParabolic.Space n × ℝ → ℝ := fun z =>
    (fderiv ℝ G z) ((0 : PParabolic.Space n),(1 : ℝ))
  have hBc : Continuous B :=
    (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hBs : HasCompactSupport B := by
    have h := (hGc.fderiv (𝕜 := ℝ)).comp_left
      (g := fun A : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => A ((0 : PParabolic.Space n),(1 : ℝ))) (by
        simp only [zero_apply])
    exact h
  obtain ⟨C,hC⟩ := hBc.bounded_above_of_compact_support hBs
  let C₀ := max C 0
  have hbound (s : ℝ) : ∀ᵐ x ∂μ, ‖B (x,s)‖ ≤ C₀ := by
    filter_upwards [] with x
    exact (hC (x,s)).trans (le_max_left _ _)
  have hcont (x : PParabolic.Space n) : Continuous (fun s : ℝ => B (x,s)) :=
    hBc.comp (continuous_const.prodMk continuous_id)
  let gb : ℝ → PParabolic.Space n → ℝ := fun s x => B (x,s)
  have hmem (s : ℝ) : MemLp (gb s) p.dual.q μ :=
    MemLp.of_bound ((hBc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      C₀ (hbound s)
  have hpath : Continuous (fun s : ℝ => (hmem s).toLp (gb s)) :=
    PParabolic.Existence.Internal.Replacement.continuous_spatialLp_of_bounded μ p.dual gb hmem C₀
      (le_max_right _ _) hbound (Eventually.of_forall fun x => hcont x)
  have hsource (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp p hD hDb F t = (hmem t.val).toLp (gb t.val) := by
    apply Lp.ext
    filter_upwards [
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftTimeDerivative p hD hDb F t).coeFn_toLp,
      ae_restrict_mem hD.measurableSet,
      (hmem t.val).coeFn_toLp] with x hLp hx htarget
    dsimp only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp]
    have hloc := hEq (x,t.val) ⟨subset_closure hx,
      ⟨t.property.1.le,t.property.2.le⟩⟩
    rw [hLp]
    have hfd : fderiv ℝ F.toFun (x,t.val) = fderiv ℝ G (x,t.val) :=
      hloc.fderiv_eq.symm
    calc
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x = B (x,t.val) := by
        simp only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative,B,hfd]
      _ = (hmem t.val).toLp (gb t.val) x := htarget.symm
  have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp p hD hDb F t) =
        fun t => (hmem t.val).toLp (gb t.val) := by
    funext t
    exact hsource t
  rw [heq]
  exact hpath.comp continuous_subtype_val

private theorem continuous_dd12ShiftedOperator_in_v {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    Continuous (fun v : PParabolic.MixedGraph p hD =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v) := by
  let g := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t
  let G := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD
  have hG : Continuous G := G.continuous
  have hplus : Continuous (fun v => g + G v) := continuous_const.add hG
  have hflux : Continuous (fun v => PParabolic.Equation.Internal.pFluxLp p (g + G v)) :=
    (continuous_pFluxLp_dd12 p).comp hplus
  have hbase : Continuous (fun _ : PParabolic.MixedGraph p hD => PParabolic.Equation.Internal.pFluxLp p g) :=
    continuous_const
  change Continuous (fun v =>
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD (PParabolic.Equation.Internal.pFluxLp p (g + G v) - PParabolic.Equation.Internal.pFluxLp p g))
  exact (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD).continuous.comp (hflux.sub hbase)

private theorem continuous_dd12Forcing {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t) := by
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  have hd := PParabolic.Existence.Internal.Resolutivity.Dirichlet.continuous_dd12LiftTimeDerivativeLp p hD hDb F
  have hg := continuous_dd12LiftGradientLp hn p hD hDb F
  have hflux : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t)) :=
    (continuous_pFluxLp_dd12 p).comp hg
  change Continuous (fun t =>
    (-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap p hD)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp p hD hDb F t) +
      (-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD)
        (PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t)))
  exact ((-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap p hD).continuous.comp hd).add
    ((-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD).continuous.comp hflux)

private theorem dd12StrongDual_add_bound {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (u v : StrongDual ℝ (PParabolic.MixedGraph p hD)) :
    ‖u+v‖ ≤ ‖u‖ + ‖v‖ := by
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := inferInstance
  let _ : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ClmSpace (PParabolic.MixedGraph p hD) ℝ
  exact norm_add_le _ _

private instance dd12DualHolder (p : PParabolic.Exponent) : p.dual.q.HolderConjugate p.q :=
  p.holder_conjugate.symm

private theorem dd12NormLpPairing_le_one {E F α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace α]
    (μ : Measure α) (p : PParabolic.Exponent) (B : E →L[ℝ] F →L[ℝ] ℝ) (hB : ‖B‖ ≤ 1) :
    ‖B.lpPairing μ p.dual.q p.q‖ ≤ 1 := by
  let H := B.holderL μ p.dual.q p.q 1
  have hH : ‖H‖ ≤ 1 := (ContinuousLinearMap.norm_holderL_le B).trans hB
  let I : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM
  have hI : ‖I‖ ≤ 1 := L1.norm_Integral_le_one
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  change ‖I (H f g)‖ ≤ (1 * ‖f‖) * ‖g‖
  calc
    _ ≤ 1 * ‖H f g‖ := I.le_of_opNorm_le hI _
    _ ≤ 1 * ((1 * ‖f‖) * ‖g‖) := mul_le_mul_of_nonneg_left
      ((H f).le_opNorm g |>.trans
        (mul_le_mul_of_nonneg_right (H.le_of_opNorm_le hH f) (norm_nonneg g))) zero_le_one
    _ = _ := by simp only [one_mul]

private theorem dd12DensityPairingBounds {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (f : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (g : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v : PParabolic.MixedGraph p hD) :
    |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap p hD f v| ≤
        ‖f‖ * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ValueProjection p hD v‖ ∧
      |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD g v| ≤
        ‖g‖ * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ := by
  let PS : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ] ℝ :=
    (innerSL ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure D) p.dual.q p.q
  let PG : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ] ℝ :=
    PParabolic.Analysis.Internal.fluxLpPairing p
  have hPS : ‖PS‖ ≤ 1 := by
    change ‖(innerSL ℝ (E := ℝ)).lpPairing
      (PParabolic.FunctionSpaces.spatialMeasure D) p.dual.q p.q‖ ≤ 1
    exact dd12NormLpPairing_le_one (E := ℝ) (F := ℝ) (α := PParabolic.Space n)
      (μ := PParabolic.FunctionSpaces.spatialMeasure D) (p := p)
      (B := innerSL ℝ (E := ℝ)) (norm_innerSL_le ℝ)
  have hPG : ‖PG‖ ≤ 1 := by
    change ‖(innerSL ℝ (E := PParabolic.HilbertVec n)).lpPairing
      (PParabolic.FunctionSpaces.spatialMeasure D) p.dual.q p.q‖ ≤ 1
    exact dd12NormLpPairing_le_one (E := PParabolic.HilbertVec n) (F := PParabolic.HilbertVec n)
      (α := PParabolic.Space n) (μ := PParabolic.FunctionSpaces.spatialMeasure D) (p := p)
      (B := innerSL ℝ (E := PParabolic.HilbertVec n)) (norm_innerSL_le ℝ)
  constructor
  · change |PS f (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ValueProjection p hD v)| ≤ _
    calc
      _ = ‖PS f (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ValueProjection p hD v)‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖PS f‖ * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ValueProjection p hD v‖ := (PS f).le_opNorm _
      _ ≤ (1 * ‖f‖) * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ValueProjection p hD v‖ :=
        mul_le_mul_of_nonneg_right (PS.le_of_opNorm_le hPS f) (norm_nonneg _)
      _ = _ := by simp only [one_mul]
  · change |PG g (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v)| ≤ _
    calc
      _ = ‖PG g (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v)‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖PG g‖ * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ := (PG g).le_opNorm _
      _ ≤ (1 * ‖g‖) * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ :=
        mul_le_mul_of_nonneg_right (PG.le_of_opNorm_le hPG g) (norm_nonneg _)
      _ = _ := by simp only [one_mul]

private theorem dd12Forcing_memLp {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := inferInstance
  let _ : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ClmSpace (PParabolic.MixedGraph p hD) ℝ
  let _ : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := inferInstance
  have hBounds := @dd12LiftLp_norm_bounds n hn p D hD hDb a b F
  rcases hBounds with ⟨Mt, _Mg, Mf, _hMt, _hMg, _hMf, hLp⟩
  let S : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      StrongDual ℝ (PParabolic.MixedGraph p hD) := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap p hD
  let G : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      StrongDual ℝ (PParabolic.MixedGraph p hD) := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD
  let Sminus : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      StrongDual ℝ (PParabolic.MixedGraph p hD) := -S
  let Gminus : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      StrongDual ℝ (PParabolic.MixedGraph p hD) := -G
  let C : ℝ := ‖Sminus‖ * Mt + ‖Gminus‖ * Mf
  have hbound (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t‖ ≤ C := by
    let fTime : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp p hD hDb F t
    let fFlux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
      PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t)
    let u : StrongDual ℝ (PParabolic.MixedGraph p hD) := Sminus fTime
    let v : StrongDual ℝ (PParabolic.MixedGraph p hD) := Gminus fFlux
    have hSsize : ‖fTime‖ ≤ Mt := (hLp t).1
    have hGsize : ‖fFlux‖ ≤ Mf := (hLp t).2.2
    have hSop : ‖u‖ ≤ ‖Sminus‖ * Mt :=
      (Sminus.le_opNorm fTime).trans
        (mul_le_mul_of_nonneg_left hSsize (norm_nonneg Sminus))
    have hGop : ‖v‖ ≤ ‖Gminus‖ * Mf :=
      (Gminus.le_opNorm fFlux).trans
        (mul_le_mul_of_nonneg_left hGsize (norm_nonneg Gminus))
    change ‖u + v‖ ≤ C
    calc
      ‖u + v‖ ≤ ‖u‖ + ‖v‖ := dd12StrongDual_add_bound p hD u v
      _ ≤ ‖Sminus‖ * Mt + ‖Gminus‖ * Mf := add_le_add hSop hGop
      _ = C := rfl
  let _ : SecondCountableTopologyEither (PParabolic.FunctionSpaces.Evolution.Time a b)
      (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
    ⟨Or.inl (inferInstance : SecondCountableTopology (PParabolic.FunctionSpaces.Evolution.Time a b))⟩
  exact MemLp.of_bound
    (continuous_dd12Forcing hn p hD hDb F).aestronglyMeasurable C
    (Eventually.of_forall hbound)

private theorem dd12Forcing_gradient_bound {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b)
      (v : PParabolic.MixedGraph p hD),
      |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v| ≤
        C * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ := by
  obtain ⟨R, hR, _, _, _, hPoincare⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_poincare hn p hD hDb
  obtain ⟨Mt, _, Mf, hMt, _, hMf, hLp⟩ :=
    @dd12LiftLp_norm_bounds n hn p D hD hDb a b F
  let C : ℝ := Mt * R + Mf
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hMt hR.le) hMf
  refine ⟨C, hC, ?_⟩
  intro t v
  have hvalue : ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ValueProjection p hD v‖ ≤
      R * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ := by
    simpa only [dd12ValueProjection_apply p hD v,
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection_apply p hD v, Lp.norm_def] using hPoincare v
  let ft : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp p hD hDb F t
  let fg : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t)
  have hpair := dd12DensityPairingBounds p hD ft fg v
  have hS : |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap p hD ft v| ≤
      (Mt * R) * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ := by
    calc
      _ ≤ ‖ft‖ * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ValueProjection p hD v‖ := hpair.1
      _ ≤ Mt * (R * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖) :=
        mul_le_mul (hLp t).1 hvalue (norm_nonneg _) hMt
      _ = _ := by ring
  have hG : |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD fg v| ≤
      Mf * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ := by
    calc
      _ ≤ ‖fg‖ * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ := hpair.2
      _ ≤ _ := mul_le_mul_of_nonneg_right (hLp t).2.2 (norm_nonneg _)
  have hSneg : |(-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap p hD) ft v| ≤
      (Mt * R) * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ := by
    change |-(PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap p hD ft v)| ≤ _
    simpa only [abs_neg] using hS
  have hGneg : |(-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD) fg v| ≤
      Mf * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ := by
    change |-(PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD fg v)| ≤ _
    simpa only [abs_neg] using hG
  change |(-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap p hD) ft v +
      (-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD) fg v| ≤ C * _
  have htriangle : |(-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap p hD) ft v +
      (-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD) fg v| ≤
      |(-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap p hD) ft v| +
        |(-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD) fg v| := by
    have h := norm_add_le
      ((-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap p hD) ft v)
      ((-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD) fg v)
    simpa only [Real.norm_eq_abs] using h
  calc
    _ ≤ |(-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap p hD) ft v| +
        |(-PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD) fg v| := htriangle
    _ ≤ (Mt * R) * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ +
        Mf * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ := add_le_add hSneg hGneg
    _ = C * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ := by dsimp [C]; ring

private def dd12CoerciveUniform {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (c C : ℝ) : Prop :=
  ∀ {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD),
    c * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ ^ p.val -
      C * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ ^ p.val ≤
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v v

private def dd12GrowthUniform {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (C : ℝ) : Prop :=
  ∀ {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v z : PParabolic.MixedGraph p hD),
    |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z| ≤
      C * (‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ +
        ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖) ^ (p.val - 1) *
        ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD z‖

private theorem dd12ShiftedOperator_coercive {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ dd12CoerciveUniform hn p c C := by
  obtain ⟨c, C, hc, hC, hshift⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_shifted_flux p
  refine ⟨c, C, hc, hC, ?_⟩
  intro D hD hDb a b F t v
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let g := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t
  let gLp := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t
  let zLp := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v
  let z : PParabolic.Space n → PParabolic.HilbertVec n := fun x => v.val.fst.val.snd x
  have hgMem : MemLp g p.q μ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t
  have hzMem : MemLp z p.q μ := by
    simpa only [z] using (Lp.memLp (v.val.fst.val.snd))
  have hgToLp : gLp =ᵐ[μ] g := by
    filter_upwards [hgMem.coeFn_toLp] with x hx
    simpa only [gLp, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp, g] using hx
  have hZapply : zLp = v.val.fst.val.snd := by
    exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection_apply p hD v
  have hGpow : Integrable (fun x => ‖g x‖ ^ p.val) μ := by
    simpa only [PParabolic.Exponent.q_toReal] using
      hgMem.integrable_norm_rpow (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have hZpow : Integrable (fun x => ‖z x‖ ^ p.val) μ := by
    simpa only [z, PParabolic.Exponent.q_toReal] using
      hzMem.integrable_norm_rpow (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have hlow : Integrable (fun x => c * ‖z x‖ ^ p.val - C * ‖g x‖ ^ p.val) μ :=
    (hZpow.const_mul c).sub (hGpow.const_mul C)
  have hfirst : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (g x + z x)) (z x)) μ :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p (hgMem.add hzMem) hzMem
  have hbase : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (g x)) (z x)) μ :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hgMem hzMem
  have hhigh : Integrable (fun x =>
      inner ℝ (PParabolic.Equation.pFlux p (g x + z x)) (z x) -
        inner ℝ (PParabolic.Equation.pFlux p (g x)) (z x)) μ := hfirst.sub hbase
  have hpoint (x : PParabolic.Space n) : c * ‖z x‖ ^ p.val - C * ‖g x‖ ^ p.val ≤
      inner ℝ (PParabolic.Equation.pFlux p (g x + z x) - PParabolic.Equation.pFlux p (g x)) (z x) := by
    exact (hshift n hn (g x) (z x) 0).2.2.1
  have hint := integral_mono_ae hlow hhigh (Eventually.of_forall fun x => by
    simpa only [inner_sub_left] using hpoint x)
  have hoperator : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v v =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (g x + z x) - PParabolic.Equation.pFlux p (g x)) (z x) ∂μ := by
    rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator_apply]
  have hGpowEq : (∫ x, ‖g x‖ ^ p.val ∂μ) = ‖gLp‖ ^ p.val := by
    rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p gLp]
    apply integral_congr_ae
    filter_upwards [hgToLp] with x hx
    rw [← hx]
  have hZpowEq : (∫ x, ‖z x‖ ^ p.val ∂μ) = ‖zLp‖ ^ p.val := by
    rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p zLp]
    apply integral_congr_ae
    filter_upwards [] with x
    change ‖v.val.fst.val.snd x‖ ^ p.val = ‖zLp x‖ ^ p.val
    rw [hZapply]
  have hlowEq : (∫ x, c * ‖z x‖ ^ p.val - C * ‖g x‖ ^ p.val ∂μ) =
      c * ‖zLp‖ ^ p.val - C * ‖gLp‖ ^ p.val := by
    rw [integral_sub (hZpow.const_mul c) (hGpow.const_mul C), integral_const_mul,
      integral_const_mul, hZpowEq, hGpowEq]
  have hint' : (∫ x, c * ‖z x‖ ^ p.val - C * ‖g x‖ ^ p.val ∂μ) ≤
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (g x + z x) - PParabolic.Equation.pFlux p (g x)) (z x) ∂μ := by
    simpa only [inner_sub_left] using hint
  rw [hoperator]
  calc
    _ = ∫ x, c * ‖z x‖ ^ p.val - C * ‖g x‖ ^ p.val ∂μ := hlowEq.symm
    _ ≤ ∫ x, inner ℝ (PParabolic.Equation.pFlux p (g x + z x) - PParabolic.Equation.pFlux p (g x)) (z x) ∂μ := hint'

private theorem dd12GradientProjection_norm_le {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (v : PParabolic.MixedGraph p hD) :
    ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ ≤ ‖v‖ := by
  have hcomponent : ‖v.val.fst.val.snd‖ ≤ ‖v.val.fst‖ := by
    rw [PParabolic.FunctionSpaces.ZeroTraceClass.norm_eq p hD v.val.fst]
    let A : ℝ := ‖v.val.fst.val.fst‖
    let G : ℝ := ‖v.val.fst.val.snd‖
    have hsum : G ^ p.val ≤ A ^ p.val + G ^ p.val :=
      le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    have hroot := Real.rpow_le_rpow
      (Real.rpow_nonneg (norm_nonneg v.val.fst.val.snd) _)
      hsum (one_div_nonneg.mpr p.pos.le)
    have hGroot : (G ^ p.val) ^ (1 / p.val) = G := by
      dsimp [G]
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel p.pos.ne', Real.rpow_one]
    change G ≤ (A ^ p.val + G ^ p.val) ^ (1 / p.val)
    calc
      G = (G ^ p.val) ^ (1 / p.val) := hGroot.symm
      _ ≤ (A ^ p.val + G ^ p.val) ^ (1 / p.val) := hroot
  calc
    ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ = ‖v.val.fst.val.snd‖ := by
      rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection_apply]
    _ ≤ ‖v.val.fst‖ := hcomponent
    _ ≤ ‖v.val.fst‖ + ‖v.val.snd‖ := le_add_of_nonneg_right (norm_nonneg _)
    _ = ‖v‖ := by rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm]

private theorem dd12ShiftedFluxLp_growth {n : ℕ} (p : PParabolic.Exponent) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {D : Set (PParabolic.Space n)} {a b : ℝ}
      (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
      (hn : 1 ≤ n) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
      (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD),
      ‖PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t +
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v) -
        PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t)‖ ≤
        K * (‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ +
          ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖) ^ (p.val - 1) := by
  by_cases hp2 : p.val ≤ 2
  · let K : ℝ := (2 : ℝ) ^ (2 - p.val)
    have hK : 0 ≤ K := Real.rpow_nonneg (by norm_num) _
    refine ⟨K, hK, ?_⟩
    intro D a b F hn hD hDb t v
    let g := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t
    let z := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v
    have hflux := norm_pFluxLp_difference_le_singular p hp2 (g + z) g
    have hsub : g + z - g = z := by abel
    rw [hsub] at hflux
    calc
      _ ≤ K * ‖z‖ ^ (p.val - 1) := by simpa only [K] using hflux
      _ ≤ K * (‖g‖ + ‖z‖) ^ (p.val - 1) := by
        apply mul_le_mul_of_nonneg_left _ hK
        exact Real.rpow_le_rpow (norm_nonneg z)
          (le_add_of_nonneg_left (norm_nonneg g)) (sub_nonneg.mpr p.one_lt.le)
  · have hp2' : 2 < p.val := lt_of_not_ge hp2
    let K : ℝ := 2 * ((2 : ℝ) ^ (p.val - 2) + 1)
    have hK : 0 ≤ K := by
      dsimp [K]
      positivity
    refine ⟨K, hK, ?_⟩
    intro D a b F hn hD hDb t v
    let g := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t
    let z := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v
    have hflux := PParabolic.Existence.Internal.Replacement.norm_shifted_pFluxLp_source p hp2' g z
    have hsum1 : ‖g‖ ^ (p.val - 1) ≤ (‖g‖ + ‖z‖) ^ (p.val - 1) :=
      Real.rpow_le_rpow (norm_nonneg g)
        (le_add_of_nonneg_right (norm_nonneg z)) (by linarith only [hp2'])
    have hsum2 : ‖z‖ ^ (p.val - 1) ≤ (‖g‖ + ‖z‖) ^ (p.val - 1) :=
      Real.rpow_le_rpow (norm_nonneg z)
        (le_add_of_nonneg_left (norm_nonneg g)) (by linarith only [hp2'])
    calc
      _ ≤ ((2 : ℝ) ^ (p.val - 2) + 1) *
          (‖g‖ ^ (p.val - 1) + ‖z‖ ^ (p.val - 1)) := hflux
      _ ≤ ((2 : ℝ) ^ (p.val - 2) + 1) *
          ((‖g‖ + ‖z‖) ^ (p.val - 1) + (‖g‖ + ‖z‖) ^ (p.val - 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (by positivity)
      _ = K * (‖g‖ + ‖z‖) ^ (p.val - 1) := by dsimp [K]; ring

private theorem dd12ShiftedOperator_growth {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ K : ℝ, 0 ≤ K ∧ dd12GrowthUniform hn p K := by
  obtain ⟨K, hK, hflux⟩ := dd12ShiftedFluxLp_growth (n := n) p
  refine ⟨K, hK, ?_⟩
  intro D hD hDb a b F t v z
  let f := PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t +
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v) -
    PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t)
  have hpair := (dd12DensityPairingBounds p hD
    (0 : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) f z).2
  change |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD f z| ≤ _
  calc
    _ ≤ ‖f‖ * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD z‖ := hpair
    _ ≤ K * (‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ +
          ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖) ^ (p.val - 1) *
          ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD z‖ :=
      mul_le_mul_of_nonneg_right (hflux F hn hD hDb t v) (norm_nonneg _)

private theorem dd12ShiftedOperator_structural_constants {n : ℕ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      dd12CoerciveUniform hn p c C ∧ dd12GrowthUniform hn p C := by
  rcases @dd12ShiftedOperator_coercive n hn p with ⟨c, C₀, hc, hC₀, hcoerc⟩
  rcases @dd12ShiftedOperator_growth n hn p with ⟨K, _hK, hgrowth⟩
  refine ⟨c, max C₀ K, hc, lt_of_lt_of_le hC₀ (le_max_left C₀ K), ?_, ?_⟩
  · intro D hD hDb a b F t v
    have h := hcoerc hD hDb F t v
    have hpow : 0 ≤ ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ ^ p.val :=
      Real.rpow_nonneg (norm_nonneg _) _
    have hm := mul_le_mul_of_nonneg_right (le_max_left C₀ K) hpow
    linarith
  · intro D hD hDb a b F t v z
    calc
      _ ≤ K * (‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ +
          ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖) ^ (p.val - 1) *
            ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD z‖ := hgrowth hD hDb F t v z
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_right (le_max_right C₀ K)
          (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)

private theorem dd12ShiftedOperator_bounded_on_bounded {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (R : ℝ), 0 ≤ R →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ v z : PParabolic.MixedGraph p hD,
        ‖v‖ ≤ R → ‖z‖ ≤ 1 →
        |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z| ≤ C := by
  obtain ⟨K, hK, hgrowth⟩ := dd12ShiftedOperator_growth hn p
  obtain ⟨_, Mg, _, _, hMg, _, hLp⟩ :=
    @dd12LiftLp_norm_bounds n hn p D hD hDb a b F
  intro t R hR
  let C : ℝ := K * (Mg + R) ^ (p.val - 1)
  have hC : 0 ≤ C := mul_nonneg hK (Real.rpow_nonneg (add_nonneg hMg hR) _)
  refine ⟨C, hC, ?_⟩
  intro v z hv hz
  have hsum : ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ +
      ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ ≤ Mg + R :=
    add_le_add (hLp t).2.1
      ((dd12GradientProjection_norm_le p hD v).trans hv)
  have hpow := Real.rpow_le_rpow
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) hsum
    (sub_nonneg.mpr p.one_lt.le)
  let A : ℝ := K * (‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ +
    ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖) ^ (p.val - 1)
  have hA : 0 ≤ A := mul_nonneg hK
    (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)
  have hAle : A ≤ C := by
    dsimp [A, C]
    exact mul_le_mul_of_nonneg_left hpow hK
  have hzgrad : ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD z‖ ≤ 1 :=
    (dd12GradientProjection_norm_le p hD z).trans hz
  calc
    _ ≤ K * (‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ +
        ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖) ^ (p.val - 1) *
        ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD z‖ := hgrowth hD hDb F t v z
    _ ≤ A := by
      dsimp [A]
      calc
        _ ≤ (K * (‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ +
            ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖) ^ (p.val - 1)) * 1 :=
          mul_le_mul_of_nonneg_left hzgrad hA
        _ = _ := by simp
    _ ≤ C := hAle

private theorem dd12ShiftedOperator_monotone {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v w : PParabolic.MixedGraph p hD),
      Integrable (fun x => inner ℝ
        (PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t +
            v.val.fst.val.snd) x -
          PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t +
            w.val.fst.val.snd) x)
        (v.val.fst.val.snd x - w.val.fst.val.snd x))
          (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      0 ≤ ∫ x, inner ℝ
        (PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t +
            v.val.fst.val.snd) x -
          PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t +
            w.val.fst.val.snd) x)
        (v.val.fst.val.snd x - w.val.fst.val.snd x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  intro t v w
  let g := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t
  let gv := v.val.fst.val.snd
  let gw := w.val.fst.val.snd
  obtain ⟨_, _, _, _, hshift⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_shifted_flux p
  let Fv := PParabolic.Equation.Internal.pFluxLp p (g + gv)
  let Fw := PParabolic.Equation.Internal.pFluxLp p (g + gw)
  let d := gv - gw
  have hmem : MemLp (fun x : PParabolic.Space n => gv x - gw x) p.q
      (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have heq := Lp.coeFn_sub gv gw
    exact (Lp.memLp d).ae_eq heq
  have hfluxMem : MemLp (fun x : PParabolic.Space n => Fv x - Fw x) p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have heq := Lp.coeFn_sub Fv Fw
    exact (Lp.memLp (Fv - Fw)).ae_eq heq
  have hInt : Integrable (fun x => inner ℝ (Fv x - Fw x) (gv x - gw x))
      (PParabolic.FunctionSpaces.spatialMeasure D) := PParabolic.Analysis.Internal.integrable_dual_inner p hfluxMem hmem
  constructor
  · simpa only [Fv, Fw, g, gv, gw] using hInt
  · apply integral_nonneg_of_ae
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (g + gv),
      PParabolic.Equation.Internal.coeFn_pFluxLp p (g + gw), Lp.coeFn_add g gv, Lp.coeFn_add g gw]
      with x hfluxV hfluxW haddV haddW
    rw [hfluxV, hfluxW, haddV, haddW]
    simp only [Pi.add_apply, Pi.zero_apply]
    have hcancel : (PParabolic.Equation.pFlux p (g x + gv x) - PParabolic.Equation.pFlux p (g x)) -
        (PParabolic.Equation.pFlux p (g x + gw x) - PParabolic.Equation.pFlux p (g x)) =
        PParabolic.Equation.pFlux p (g x + gv x) - PParabolic.Equation.pFlux p (g x + gw x) := by abel
    have hnonneg := (hshift n hn (g x) (gv x) (gw x)).1
    rw [hcancel] at hnonneg
    exact hnonneg

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.continuous_dd12ShiftedOperator_in_t {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (v : PParabolic.MixedGraph p hD) :
    Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v) := by
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let g := fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t
  have hg : Continuous g := Wiener.Resolutivity.Dirichlet.continuous_dd12LiftGradientLp hn p hD hDb F
  have harg : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      g t + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v) :=
    hg.add continuous_const
  have hflux : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Equation.Internal.pFluxLp p (g t + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v)) :=
    (Wiener.Resolutivity.Dirichlet.continuous_pFluxLp_dd12 p).comp harg
  have hbase : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Equation.Internal.pFluxLp p (g t)) :=
    (Wiener.Resolutivity.Dirichlet.continuous_pFluxLp_dd12 p).comp hg
  change Continuous (fun tv =>
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD
      (PParabolic.Equation.Internal.pFluxLp p (g tv + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v) - PParabolic.Equation.Internal.pFluxLp p (g tv)))
  exact (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxDensityToDualLinearMap p hD).continuous.comp (hflux.sub hbase)

private theorem tendsto_dd12FluxLp_of_strong_gradient {ι : Type*} {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hn : 1 ≤ n)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) {l : Filter ι}
    (v : ι → PParabolic.MixedGraph p hD) (v₀ : PParabolic.MixedGraph p hD)
    (hv : Tendsto (fun i => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD (v i)) l
      (𝓝 (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v₀))) :
    Tendsto (fun i => PParabolic.Equation.Internal.pFluxLp p
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD (v i))) l
      (𝓝 (PParabolic.Equation.Internal.pFluxLp p
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v₀))) := by
  have hplus : Tendsto
      (fun i => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD (v i)) l
      (𝓝 (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v₀)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ι =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t) l
      (𝓝 (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t))).add hv
  exact (continuous_pFluxLp_dd12 p).tendsto _ |>.comp hplus

private def dd12OperatorDataBody {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (c C : ℝ) : Prop :=
    ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
      (a b : ℝ) (F : PParabolic.Existence.Replacement.SmoothLifting D a b),
    (∃ M : ℝ, 0 ≤ M ∧ ∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (x : PParabolic.Space n),
      x ∈ D → ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x‖ ≤ M ∧
        ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x‖ ≤ M) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      MemLp (fun x : PParabolic.Space n => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x)
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) ∧
    MemLp (fun t' : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t') p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b)
        (v : PParabolic.MixedGraph p hD),
      |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v| ≤
        C * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v z : PParabolic.MixedGraph p hD),
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z =
        ∫ x, inner ℝ
          (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x + v.val.fst.val.snd x) -
            PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x))
          (z.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD),
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v =
        -(∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x * v.val.fst.val.fst x
          ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x))
          (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD),
        c * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ ^ p.val -
          C * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ ^ p.val ≤
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v v) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v z : PParabolic.MixedGraph p hD),
        |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z| ≤
          C * (‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ +
            ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖) ^ (p.val - 1) *
            ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD z‖) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v w : PParabolic.MixedGraph p hD),
      Integrable (fun x => inner ℝ
        (PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t +
            v.val.fst.val.snd) x -
          PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t +
            w.val.fst.val.snd) x)
        (v.val.fst.val.snd x - w.val.fst.val.snd x))
          (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      0 ≤ ∫ x, inner ℝ
        (PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t +
            v.val.fst.val.snd) x -
          PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t +
            w.val.fst.val.snd) x)
        (v.val.fst.val.snd x - w.val.fst.val.snd x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∀ {ι : Type*} (l : Filter ι)
        (ξ : ι → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
        (ξ₀ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)),
      Tendsto ξ l (𝓝 ξ₀) →
        Tendsto (fun i => PParabolic.Equation.Internal.pFluxLp p (ξ i)) l (𝓝 (PParabolic.Equation.Internal.pFluxLp p ξ₀))) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      Continuous (fun v : PParabolic.MixedGraph p hD =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v)) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (R : ℝ), 0 ≤ R →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ v z : PParabolic.MixedGraph p hD,
        ‖v‖ ≤ R → ‖z‖ ≤ 1 →
          |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z| ≤ C) ∧
    (∀ v : PParabolic.MixedGraph p hD,
      Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v)) ∧
    Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t) ∧
    (∀ v : PParabolic.MixedGraph p hD,
      Measurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v)) ∧
    Measurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t)

private theorem dd12_operator_data_body {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ dd12OperatorDataBody hn p c C := by
  rcases @dd12ShiftedOperator_structural_constants n hn p with
    ⟨c, C, hc, hC, hcoerc, hgrowth⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro D hD hDb a b F
  refine ⟨PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftDerivatives_bounded hD hDb F, ?_⟩
  refine ⟨fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftTimeDerivative p hD hDb F t, ?_⟩
  refine ⟨fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t, ?_⟩
  refine ⟨dd12Forcing_memLp hn p hD hDb F, ?_⟩
  refine ⟨dd12Forcing_gradient_bound hn p hD hDb F, ?_⟩
  refine ⟨fun t v z => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator_apply hn p hD hDb F t v z, ?_⟩
  refine ⟨fun t v => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing_apply_actual hn p hD hDb F t v, ?_⟩
  refine ⟨hcoerc hD hDb F, hgrowth hD hDb F, ?_⟩
  refine ⟨dd12ShiftedOperator_monotone hn p hD hDb F, ?_⟩
  refine ⟨?_, ?_⟩
  · intro ι l ξ ξ₀ hξ
    exact (continuous_pFluxLp_dd12 p).tendsto ξ₀ |>.comp hξ
  · refine ⟨?_, ?_⟩
    · intro t
      exact continuous_dd12ShiftedOperator_in_v hn p hD hDb F t
    · refine ⟨dd12ShiftedOperator_bounded_on_bounded hn p hD hDb F, ?_⟩
      refine ⟨?_, ?_⟩
      · intro v
        exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.continuous_dd12ShiftedOperator_in_t hn p hD hDb F v
      · refine ⟨continuous_dd12Forcing hn p hD hDb F, ?_⟩
        refine ⟨?_, ?_⟩
        · intro v
          exact (PParabolic.Existence.Internal.Resolutivity.Dirichlet.continuous_dd12ShiftedOperator_in_t hn p hD hDb F v).measurable
        · exact (continuous_dd12Forcing hn p hD hDb F).measurable


/-- The shifted operator and forcing for the fixed smooth lift, with their
estimates and continuity properties. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_operator_data {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
      (a b : ℝ) (F : PParabolic.Existence.Replacement.SmoothLifting D a b),
    (∃ M : ℝ, 0 ≤ M ∧ ∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (x : PParabolic.Space n),
      x ∈ D → ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x‖ ≤ M ∧
        ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x‖ ≤ M) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      MemLp (fun x : PParabolic.Space n => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x)
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) ∧
    MemLp (fun t' : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t') p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b)
        (v : PParabolic.MixedGraph p hD),
      |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v| ≤
        C * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v z : PParabolic.MixedGraph p hD),
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z =
        ∫ x, inner ℝ
          (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x + v.val.fst.val.snd x) -
            PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x))
          (z.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD),
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v =
        -(∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x * v.val.fst.val.fst x
          ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x))
          (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD),
        c * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ ^ p.val -
          C * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ ^ p.val ≤
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v v) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v z : PParabolic.MixedGraph p hD),
        |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z| ≤
          C * (‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ +
            ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖) ^ (p.val - 1) *
            ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD z‖) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v w : PParabolic.MixedGraph p hD),
      Integrable (fun x => inner ℝ
        (PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t +
            v.val.fst.val.snd) x -
          PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t +
            w.val.fst.val.snd) x)
        (v.val.fst.val.snd x - w.val.fst.val.snd x))
          (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      0 ≤ ∫ x, inner ℝ
        (PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t +
            v.val.fst.val.snd) x -
          PParabolic.Equation.Internal.pFluxLp p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t +
            w.val.fst.val.snd) x)
        (v.val.fst.val.snd x - w.val.fst.val.snd x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∀ {ι : Type*} (l : Filter ι)
        (ξ : ι → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
        (ξ₀ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)),
      Tendsto ξ l (𝓝 ξ₀) →
        Tendsto (fun i => PParabolic.Equation.Internal.pFluxLp p (ξ i)) l (𝓝 (PParabolic.Equation.Internal.pFluxLp p ξ₀))) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      Continuous (fun v : PParabolic.MixedGraph p hD =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v)) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (R : ℝ), 0 ≤ R →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ v z : PParabolic.MixedGraph p hD,
        ‖v‖ ≤ R → ‖z‖ ≤ 1 →
          |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z| ≤ C) ∧
    (∀ v : PParabolic.MixedGraph p hD,
      Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v)) ∧
    Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t) ∧
    (∀ v : PParabolic.MixedGraph p hD,
      Measurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v)) ∧
    Measurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t) := by
  change ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ Wiener.Resolutivity.Dirichlet.dd12OperatorDataBody hn p c C
  exact Wiener.Resolutivity.Dirichlet.dd12_operator_data_body hn p

end Wiener.Resolutivity.Dirichlet

end
