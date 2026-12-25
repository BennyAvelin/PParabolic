/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyCore
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.Equation.Scaling.Reception.TimeTranslation

import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates
import PParabolic.Equation.Operator.Flux.Singular
import PParabolic.Existence.Resolutivity.Flux.HolderAndDegenerate
public import PParabolic.Existence.Reaction.HorizonRestriction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! Positive-part mask and endpoint flux balance for the energy identity. -/

@[expose] public section

open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Dirichlet

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftL2Value_exists {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    ∃ v : PParabolic.FunctionSpaces.ValueLp D,
      (v : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F.toFun (x, t.val)) := by
  let hm := PParabolic.Existence.Internal.Replacement.memLp_lifting_value hD hDb F t 2
  exact ⟨hm.toLp (fun x => F.toFun (x, t.val)), hm.coeFn_toLp⟩

noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftL2Value {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : PParabolic.FunctionSpaces.ValueLp D :=
  Classical.choose (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftL2Value_exists hD hDb F t)

private theorem dd2LiftL2Value_spec {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftL2Value hD hDb F t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => F.toFun (x, t.val)) :=
  Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftL2Value_exists hD hDb F t)

private theorem dd2LiftL2Value_unique {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (v : PParabolic.FunctionSpaces.ValueLp D)
    (hv : (v : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => F.toFun (x, t.val))) :
    v = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftL2Value hD hDb F t := by
  apply Lp.ext
  exact hv.trans (dd2LiftL2Value_spec hD hDb F t).symm

private theorem dd2_graphGradientLp_toSobolev {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (v : PParabolic.MixedGraph p hD) :
    (v.val.fst.val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) =
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD v).val.snd := by
  rfl

private theorem dd2LiftTimeDerivative_eq_compactExtension
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (G : PParabolic.Space n × ℝ → ℝ)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hEq : ∀ z∈closure D ×ˢ Icc a b, G =ᶠ[𝓝 z] F.toFun)
    (x : PParabolic.Space n) (hx : x ∈ D) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x t = (fderiv ℝ G (x, t.val)) (0, 1) := by
  have hloc := hEq (x, t.val) ⟨subset_closure hx, t.property⟩
  have hFd : DifferentiableAt ℝ F.toFun (x, t.val) :=
    (F.smooth.differentiableOn (by norm_num)).differentiableAt
      (F.isOpen.mem_nhds (F.contains ⟨subset_closure hx, t.property⟩))
  have hGd : DifferentiableAt ℝ G (x, t.val) :=
    hG.differentiable (by norm_num) (x, t.val)
  simp only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative]
  rw [hloc.fderiv_eq]

private theorem dd2LiftForcingPairing_spatial_integrable
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (v : PParabolic.MixedGraph p hD) :
    Integrable (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x t *
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  obtain ⟨G, hG, hcG, hEq⟩ := PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  let B : PParabolic.Space n × ℝ → ℝ := fun z => (fderiv ℝ G z) (0, 1)
  have hBc : Continuous B := (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hBs : HasCompactSupport B := hcG.fderiv_apply (𝕜 := ℝ) (0, 1)
  obtain ⟨C, hC⟩ := hBc.bounded_above_of_compact_support hBs
  have hBbound : ∀ᵐ x ∂μ, ‖B (x, t.val)‖ ≤ max C (0 : ℝ) :=
    Eventually.of_forall fun x => (hC (x, t.val)).trans (le_max_left C (0 : ℝ))
  have hv : Integrable (fun x => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x) μ := by
    have hm : MemLp (fun x => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x) 1 μ :=
      (Lp.memLp (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)).mono_exponent (by norm_num)
    exact hm.integrable le_rfl
  have hprod : Integrable (fun x =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x * B (x, t.val)) μ := by
    apply hv.mul_bdd
      (hBc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      hBbound
  have hEqAE : (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x t *
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x) =ᵐ[μ]
      (fun x => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x * B (x, t.val)) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    rw [dd2LiftTimeDerivative_eq_compactExtension F G hG hEq x hx t]
    ring
  exact hprod.congr hEqAE.symm

private theorem dd2LiftForcingPairing_sub_differenceLift
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F G : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : ℝ) (t : PParabolic.FunctionSpaces.Evolution.Time a b)
    (v : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) t v =
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t v - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G t v := by
  have hIf : Integrable (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    dd2LiftForcingPairing_spatial_integrable p hD hDb F (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) v
  have hIg : Integrable (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative G x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    dd2LiftForcingPairing_spatial_integrable p hD hDb G (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) v
  have hId : Integrable (fun x =>
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative G x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) *
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    apply (hIf.sub hIg).congr
    exact Eventually.of_forall fun x => by simp only [Pi.sub_apply, sub_mul]
  unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing
  calc
    _ = ∫ x, (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative G x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) *
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift_timeDerivative F G k x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) hx]
    _ = (∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative G x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      calc
        _ = ∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
              PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x -
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative G x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
              PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by
            change (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
              PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative G x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) *
                PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x = _
            exact sub_mul _ _ _
        _ = _ := integral_sub hIf hIg

/-- The actual L² positive-part value at one closed time. -/
@[irreducible] noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2PositiveValueAt {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (W : PParabolic.FunctionSpaces.Evolution.HPath D a b) (H : PParabolic.Existence.Replacement.SmoothLifting D a b) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : PParabolic.FunctionSpaces.ValueLp D :=
  Lp.posPart (W t + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftL2Value hD hDb H t)

/-- The exact difference of two correction paths plus their fixed smooth-lift
difference. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (u v L : PParabolic.FunctionSpaces.Evolution.HPath D a b) : PParabolic.FunctionSpaces.Evolution.HPath D a b := u - v + L

private theorem dd2LiftedFluxPairing_zero {n : ℕ} {D : Set (PParabolic.Space n)}
    {a b : ℝ} (p : PParabolic.Exponent) {hD : IsOpen D} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w t 0 = 0 := by
  have hz : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (0 : PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] 0 := by
    change ((0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
      PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] 0
    exact Lp.coeFn_zero _ _ _
  unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing
  calc
    _ = ∫ x, (0 : ℝ) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      rw [hx]
      simp
    _ = 0 := by simp

private theorem dd2LiftForcingPairing_zero {n : ℕ} {D : Set (PParabolic.Space n)}
    {a b : ℝ} (p : PParabolic.Exponent) {hD : IsOpen D} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (0 : PParabolic.MixedGraph p hD) = 0 := by
  have hz : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (0 : PParabolic.MixedGraph p hD) = 0 := by
    exact map_zero (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
  have hzFun : (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (0 : PParabolic.MixedGraph p hD) :
      PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] 0 := by
    rw [hz]
    exact Lp.coeFn_zero _ _ _
  unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing
  calc
    _ = ∫ x, (0 : ℝ) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hzFun] with x hx
      rw [hx]
      simp
    _ = 0 := by simp

private theorem dd2_lifted_test_result {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    {F : PParabolic.Existence.Replacement.SmoothLifting D a b}
    {w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (h : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD F w d)
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    Integrable (fun t => d t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      Integrable (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w t (ψ t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      Integrable (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (ψ t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∫ t, d t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
        ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b =
        -(∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  h.test ψ hψ

private theorem dd2_slice_integral_indicator {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (A : Set α) (hA : MeasurableSet A) (f : α → ℝ) :
    (∫ x, A.indicator f x ∂μ) = ∫ x, f x ∂μ.restrict A := by
  rw [integral_indicator hA]

private theorem dd2_sliceTest_memLp
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    {a b : ℝ} (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    MemLp ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  hq.indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t).nullMeasurableSet

private theorem dd2_slice_derivative_indicator_integral
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {hD : IsOpen D} {a b : ℝ}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    (∫ τ, (d₁ τ - d₂ τ) ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ τ, (d₁ τ - d₂ τ) (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hEq : (fun τ => (d₁ τ - d₂ τ) ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      (fun τ => (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator
        (fun σ => (d₁ σ - d₂ σ) (q σ)) τ) := by
    filter_upwards [] with τ
    by_cases hτ : τ ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t <;> simp [hτ]
  calc
    _ = ∫ τ, (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator
        (fun σ => (d₁ σ - d₂ σ) (q σ)) τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := integral_congr_ae hEq
    _ = _ := dd2_slice_integral_indicator (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) _
      (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t) _

private theorem dd2_slice_flux_indicator_integral
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    {a b : ℝ} {F G : PParabolic.Existence.Replacement.SmoothLifting D a b}
    {w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    (∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ) -
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ (q τ) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hEq : (fun τ =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      (fun τ => (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator (fun σ =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ σ (q σ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ σ (q σ)) τ) := by
    filter_upwards [] with τ
    by_cases hτ : τ ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t
    · simp [hτ]
    · simp [hτ, dd2LiftedFluxPairing_zero]
  calc
    _ = ∫ τ, (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator (fun σ =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ σ (q σ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ σ (q σ)) τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := integral_congr_ae hEq
    _ = _ := dd2_slice_integral_indicator (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) _
      (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t) _

private theorem dd2_slice_forcing_indicator_integral
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    {a b : ℝ} {F G : PParabolic.Existence.Replacement.SmoothLifting D a b}
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    (∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ) -
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F τ (q τ) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hEq : (fun τ =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      (fun τ => (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator (fun σ =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F σ (q σ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G σ (q σ)) τ) := by
    filter_upwards [] with τ
    by_cases hτ : τ ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t
    · simp [hτ]
    · simp [hτ, dd2LiftForcingPairing_zero]
  calc
    _ = ∫ τ, (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator (fun σ =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F σ (q σ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G σ (q σ)) τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := integral_congr_ae hEq
    _ = _ := dd2_slice_integral_indicator (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) _
      (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t) _

/-- Subtracting the two literal all-test lifted weak equations is valid for
every original Bochner test, before choosing the positive-part test. -/
private theorem dd2_sub_weak_test_identities
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    {a b : ℝ} {F G : PParabolic.Existence.Replacement.SmoothLifting D a b}
    {w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    {ψ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    (hiD₁ : Integrable (fun t => d₁ t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hiD₂ : Integrable (fun t => d₂ t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hiF₁ : Integrable (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ t (ψ t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hiF₂ : Integrable (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ t (ψ t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hiH₁ : Integrable (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (ψ t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hiH₂ : Integrable (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G t (ψ t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (eq₁ : (∫ t, d₁ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b =
      -(∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (eq₂ : (∫ t, d₂ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b =
      -(∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    (∫ t, (d₁ t - d₂ t) (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ t (ψ t) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b =
      -(∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (ψ t) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have hId : (∫ t, (d₁ t - d₂ t) (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      (∫ t, d₁ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
        ∫ t, d₂ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    calc
      _ = ∫ t, d₁ t (ψ t) - d₂ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by simp
      _ = _ := integral_sub hiD₁ hiD₂
  have hIf : (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ t (ψ t) -
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
        ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b :=
    integral_sub hiF₁ hiF₂
  have hIh : (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (ψ t) -
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
        ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b :=
    integral_sub hiH₁ hiH₂
  rw [hId, hIf, hIh]
  calc
    _ = ((∫ t, d₁ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
          ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
        ((∫ t, d₂ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
          ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by ring
    _ = (-(∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) -
        (-(∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
      linarith [eq₁, eq₂]
    _ = _ := by ring

private theorem dd2DifferenceWeakEquation
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    {a b : ℝ} {F G : PParabolic.Existence.Replacement.SmoothLifting D a b}
    {w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (h₁ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD F w₁ d₁)
    (h₂ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD G w₂ d₂)
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    (∫ t, (d₁ t - d₂ t) (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ t (ψ t) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b =
      -(∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (ψ t) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have ht₁ := dd2_lifted_test_result p hD h₁ ψ hψ
  have ht₂ := dd2_lifted_test_result p hD h₂ ψ hψ
  have hiD₁ := ht₁.1
  have hiF₁ := ht₁.2.1
  have hiH₁ := ht₁.2.2.1
  have eq₁ := ht₁.2.2.2
  have hiD₂ := ht₂.1
  have hiF₂ := ht₂.2.1
  have hiH₂ := ht₂.2.2.1
  have eq₂ := ht₂.2.2.2
  exact dd2_sub_weak_test_identities p hiD₁ hiD₂ hiF₁ hiF₂ hiH₁ hiH₂ eq₁ eq₂

/-- The two actual weak equations, tested by the positive-part path cut off
on the source time slice, give the dissipation balance before the chain rule. -/
private theorem dd2DifferenceWeakEquationWithSliceTest
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    {a b : ℝ} {F G : PParabolic.Existence.Replacement.SmoothLifting D a b}
    {w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (h₁ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD F w₁ d₁)
    (h₂ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD G w₂ d₂)
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    (∫ τ, (d₁ τ - d₂ τ) ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b =
      -(∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  exact dd2DifferenceWeakEquation p h₁ h₂ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q)
    (dd2_sliceTest_memLp p q hq s t)

/-- Restricting the actual weak-equation balance to any closed-time slice. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceWeakEquationOnSlice
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    {a b : ℝ} {F G : PParabolic.Existence.Replacement.SmoothLifting D a b}
    {w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (h₁ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD F w₁ d₁)
    (h₂ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD G w₂ d₂)
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    (∫ τ, (d₁ τ - d₂ τ) (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
      ∫ τ,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ (q τ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t =
      -(∫ τ,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F τ (q τ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  have hweak := Wiener.Resolutivity.Dirichlet.dd2DifferenceWeakEquationWithSliceTest p h₁ h₂ q hq s t
  have hD := Wiener.Resolutivity.Dirichlet.dd2_slice_derivative_indicator_integral (d₁ := d₁) (d₂ := d₂) q s t
  have hF := Wiener.Resolutivity.Dirichlet.dd2_slice_flux_indicator_integral p (F := F) (G := G)
    (w₁ := w₁) (w₂ := w₂) q s t
  have hR := Wiener.Resolutivity.Dirichlet.dd2_slice_forcing_indicator_integral p (F := F) (G := G) q s t
  calc
    _ = (∫ τ, (d₁ τ - d₂ τ) ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
        ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
      exact congrArg₂ (fun x y : ℝ => x + y) hD.symm hF.symm
    _ = -(∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator q τ)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hweak
    _ = _ := congrArg (fun x : ℝ => -x) hR

private theorem dd2DifferenceLiftForcingPairingOnSlice
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F G : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : ℝ)
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    (∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) τ (q τ)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
    ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F τ (q τ) -
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  apply integral_congr_ae
  exact Eventually.of_forall fun τ =>
    dd2LiftForcingPairing_sub_differenceLift p hD hDb F G k τ (q τ)

private theorem dd2EnergyFluxAlgebra
    (E D B X C : ℝ) (hE : E = D + B) (hW : D + X = -C)
    (hBC : B = C) : E + X = 0 := by
  linarith

/-- Testing the difference of the lifted weak equations with the positive-part
path gives its energy-flux balance. The path, continuous representative,
derivative, and smooth difference lift are the source objects; `hStage` gives
the endpoint chain. -/
private theorem dd2DissipationEnergyBalance
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    (hDb : Bornology.IsBounded D) {a b : ℝ}
    {F G : PParabolic.Existence.Replacement.SmoothLifting D a b} (k : ℝ)
    {w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (h₁ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD F w₁ d₁)
    (h₂ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD G w₂ d₂)
    {q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD} {Q : PParabolic.FunctionSpaces.Evolution.HPath D a b}
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hStage : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      (1 / 2 : ℝ) * ‖Q t‖ ^ 2 - (1 / 2 : ℝ) * ‖Q s‖ ^ 2 =
        (∫ τ, (d₁ τ - d₂ τ) (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
        (∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) τ (q τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      (1 / 2 : ℝ) * ‖Q t‖ ^ 2 - (1 / 2 : ℝ) * ‖Q s‖ ^ 2 +
        ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ (q τ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t = 0 := by
  intro s t hst
  have hweak := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceWeakEquationOnSlice p h₁ h₂ q hq s t
  have hForce := dd2DifferenceLiftForcingPairingOnSlice p hD hDb F G k q s t
  have hchain := hStage s t hst
  exact dd2EnergyFluxAlgebra
    ((1 / 2 : ℝ) * ‖Q t‖ ^ 2 - (1 / 2 : ℝ) * ‖Q s‖ ^ 2)
    (∫ τ, (d₁ τ - d₂ τ) (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) τ (q τ)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ (q τ) -
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F τ (q τ) -
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    hchain hweak hForce

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.exists_dd2_smooth_lift_sobolev_profile
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ L : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → PParabolic.Sobolev p hD,
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        ((L t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => F.toFun (x, t.val)) ∧
        ((L t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F · t) := by
  obtain ⟨G, hG, hcG, hEq⟩ := PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  obtain ⟨L, _hLcont, hLv, hLg⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth p hD hDb G hG hcG
  refine ⟨fun t => L t.val, ?_⟩
  intro t
  constructor
  · filter_upwards [hLv t.val, ae_restrict_mem hD.measurableSet] with x hx hxD
    have hloc := (hEq (x, t.val) ⟨subset_closure hxD, t.property⟩).eq_of_nhds
    exact hx.trans hloc
  · filter_upwards [hLg t.val, ae_restrict_mem hD.measurableSet] with x hx hxD
    have hder := PParabolic.Existence.Internal.Replacement.lifting_derivatives_of_local_extension F G hG hEq ⟨x, hxD⟩ t
    have hsource : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t = PParabolic.Existence.Internal.Replacement.liftingGradient F ⟨x, hxD⟩ t := rfl
    rw [hsource, hder.1]
    exact hx


private theorem dd2DifferenceLiftSpatialGradient
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (F G : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : ℝ) (x : PParabolic.Space n)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (hx : x ∈ D) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) x t =
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient G x t := by
  have hFpt : (x, t.val) ∈ F.neighborhood :=
    F.contains ⟨subset_closure hx, t.property⟩
  have hGpt : (x, t.val) ∈ G.neighborhood :=
    G.contains ⟨subset_closure hx, t.property⟩
  have hFfull : DifferentiableAt ℝ F.toFun (x, t.val) :=
    (F.smooth.differentiableOn (by norm_num)).differentiableAt
      (F.isOpen.mem_nhds hFpt)
  have hGfull : DifferentiableAt ℝ G.toFun (x, t.val) :=
    (G.smooth.differentiableOn (by norm_num)).differentiableAt
      (G.isOpen.mem_nhds hGpt)
  have hF : DifferentiableAt ℝ (fun y : PParabolic.Space n => F.toFun (y, t.val)) x :=
    hFfull.comp x (hasFDerivAt_prodMk_left x t.val).differentiableAt
  have hG : DifferentiableAt ℝ (fun y : PParabolic.Space n => G.toFun (y, t.val)) x :=
    hGfull.comp x (hasFDerivAt_prodMk_left x t.val).differentiableAt
  have hFG : DifferentiableAt ℝ
      (fun y : PParabolic.Space n => F.toFun (y, t.val) - G.toFun (y, t.val)) x := hF.sub hG
  apply PiLp.ext
  intro i
  change fderiv ℝ ((fun y : PParabolic.Space n =>
      F.toFun (y, t.val) - G.toFun (y, t.val)) - (fun _ => k))
      x (Pi.single i 1) = _
  rw [fderiv_sub hFG (differentiableAt_const k)]
  rw [show (fun y : PParabolic.Space n => F.toFun (y, t.val) - G.toFun (y, t.val)) =
      (fun y : PParabolic.Space n => F.toFun (y, t.val)) -
        (fun y : PParabolic.Space n => G.toFun (y, t.val)) by rfl]
  rw [fderiv_sub hF hG]
  simp only [fderiv_const_apply, sub_zero]
  change (fderiv ℝ (fun y : PParabolic.Space n => F.toFun (y, t.val)) x) (Pi.single i 1) -
      (fderiv ℝ (fun y : PParabolic.Space n => G.toFun (y, t.val)) x) (Pi.single i 1) =
    (PParabolic.HilbertVec.ofVec (fun j : Fin n =>
      (fderiv ℝ (fun y : PParabolic.Space n => F.toFun (y, t.val)) x) (Pi.single j 1))).ofLp i -
      (PParabolic.HilbertVec.ofVec (fun j : Fin n =>
        (fderiv ℝ (fun y : PParabolic.Space n => G.toFun (y, t.val)) x) (Pi.single j 1))).ofLp i
  rfl

private theorem dd2GraphGradient_sub_ae
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    (w₁ w₂ : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w₁ - w₂) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p w₁ x - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p w₂ x) := by
  have hLp : (w₁ - w₂).val.fst.val.snd =
      w₁.val.fst.val.snd - w₂.val.fst.val.snd := rfl
  change ((w₁ - w₂).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] (fun x => (w₁.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x -
        (w₂.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x)
  rw [hLp]
  exact Lp.coeFn_sub (w₁.val.fst.val.snd) (w₂.val.fst.val.snd)


/-- The ordered-lift positive part has the strict-mask gradient of the actual
Sobolev representative of the solution difference. -/
private theorem dd2PositivePartGradientMask
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (w : PParabolic.MixedGraph p hD) (W : PParabolic.FunctionSpaces.ValueLp D)
    (H : PParabolic.Existence.Replacement.SmoothLifting D a b) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b)
    (q : PParabolic.MixedGraph p hD)
    (hW : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w = W)
    (hQ : (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD q : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (W x + H.toFun (x, t.val)) 0)) :
    ∃ Z : PParabolic.Sobolev p hD,
      ((Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => w.val.snd x + H.toFun (x, t.val))) ∧
      ((Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p w x + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient H x t)) ∧
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p q =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        MeasureTheory.MemLp.toLp
          (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (Z.val.fst : PParabolic.Space n → ℝ)
            (Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
          (PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient
            (Lp.memLp Z.val.fst).aestronglyMeasurable (Lp.memLp Z.val.snd) 0) := by
  obtain ⟨L, hL⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.exists_dd2_smooth_lift_sobolev_profile p hD hDb H
  let Z : PParabolic.Sobolev p hD := PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD w + L t
  let Qz : PParabolic.Sobolev p hD := PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD q
  have hWae : (w.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (W : PParabolic.Space n → ℝ) := by
    have h := Lp.ext_iff.mp hW
    change (w.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (W : PParabolic.Space n → ℝ) at h
    exact h
  have hZvalue : (Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => w.val.snd x + H.toFun (x, t.val)) := by
    have hsum := Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD w).val.fst (L t).val.fst
    filter_upwards [hsum, w.property, (hL t).1] with x hsum hw hLift
    change (((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD w).val.fst + (L t).val.fst :
      Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ) x = _
    rw [hsum]
    change (w.val.fst.val.fst : PParabolic.Space n → ℝ) x +
      ((L t).val.fst : PParabolic.Space n → ℝ) x = _
    rw [hw, hLift]
  have hZgradient : (Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p w x + PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient H x t) := by
    have hsum := Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD w).val.snd (L t).val.snd
    have hgraph : (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p w : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD w).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
      exact Lp.ext_iff.mp (dd2_graphGradientLp_toSobolev p hD w)
    filter_upwards [hsum, (hL t).2, hgraph] with x hsum hLift hgraph
    change (((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD w).val.snd + (L t).val.snd :
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → PParabolic.HilbertVec n) x = _
    rw [hsum]
    change ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD w).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x +
      ((L t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x = _
    rw [hgraph, hLift]
  have hQvalue : (Qz.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (Z.val.fst x) 0) := by
    have hQ' : (q.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (W x + H.toFun (x, t.val)) 0) := by
      change (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD q : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _ at hQ
      exact hQ
    filter_upwards [q.property, hQ', hWae, hZvalue] with x hqScalar hq hW hZ
    change (q.val.fst.val.fst : PParabolic.Space n → ℝ) x = _
    rw [hqScalar, hq, ← hW, ← hZ]
  have hQclassvalue : (Qz.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      ((PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass Z).val.fst : PParabolic.Space n → ℝ) := by
    filter_upwards [hQvalue, PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae Z]
      with x hq hp
    exact hq.trans hp.symm
  have hclass : Qz = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass Z := by
    apply PParabolic.Sobolev.value_injective p hD
    apply Lp.ext
    exact hQclassvalue
  have hmask : (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass Z).val.snd =
      MeasureTheory.MemLp.toLp
        (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (Z.val.fst : PParabolic.Space n → ℝ)
          (Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
        (PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient
          (Lp.memLp Z.val.fst).aestronglyMeasurable (Lp.memLp Z.val.snd) 0) := by
    apply Lp.ext
    exact (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae Z).trans
      (MeasureTheory.MemLp.coeFn_toLp _).symm
  refine ⟨Z, hZvalue, hZgradient, ?_⟩
  have hgrad := congrArg (fun S : PParabolic.Sobolev p hD => S.val.snd) hclass
  have hgradFun := congrArg (fun u : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) =>
    (u : PParabolic.Space n → PParabolic.HilbertVec n)) hgrad
  have hmaskFun := congrArg (fun u : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) =>
    (u : PParabolic.Space n → PParabolic.HilbertVec n)) hmask
  have hgraph : (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p q : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      ((Qz.val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → PParabolic.HilbertVec n) := by
    exact Lp.ext_iff.mp (dd2_graphGradientLp_toSobolev p hD q)
  exact hgraph.trans (EventuallyEq.of_eq (hgradFun.trans hmaskFun))

/-- The positive part of the solution difference has the strict-superlevel
gradient mask of the lifted solution gradients. -/
private theorem dd2DissipationPositivePartGradientMask
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ}
    {F G : PParabolic.Existence.Replacement.SmoothLifting D a b} (k : ℝ)
    {w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hQsource : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q τ) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ τ - w₂ τ) : PParabolic.Space n → ℝ) x +
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x, τ.val)) 0)) :
    ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ∃ Z : PParabolic.Sobolev p hD,
        ((Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ τ - w₂ τ) : PParabolic.Space n → ℝ) x +
            (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x, τ.val))) ∧
        ((Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ τ x -
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G w₂ τ x)) ∧
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (q τ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          MeasureTheory.MemLp.toLp
            (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (Z.val.fst : PParabolic.Space n → ℝ)
              (Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
            (PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient
              (Lp.memLp Z.val.fst).aestronglyMeasurable (Lp.memLp Z.val.snd) 0) := by
  filter_upwards [hQsource] with τ hQ
  obtain ⟨Z, hZvalue, hZgradient, hMask⟩ :=
    dd2PositivePartGradientMask p hD hDb (w₁ τ - w₂ τ)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ τ - w₂ τ))
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) (q τ) rfl hQ
  have hGraph : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w₁ τ - w₂ τ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w₁ τ) x - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w₂ τ) x) :=
    dd2GraphGradient_sub_ae p (w₁ τ) (w₂ τ)
  have hSpatial :
      (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) x (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient G x (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact dd2DifferenceLiftSpatialGradient F G k x (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) hx
  have hActualGradient :
      (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w₁ τ - w₂ τ) x +
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) x (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ τ x -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G w₂ τ x) := by
    filter_upwards [hGraph, hSpatial] with x hxGraph hxSpatial
    rw [hxGraph, hxSpatial]
    simp only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient]
    abel
  refine ⟨Z, hZvalue, ?_, hMask⟩
  exact hZgradient.trans hActualGradient

/-- Subtracting the lifted weak equations and testing with the positive part
gives the endpoint energy balance, identifies the energy path with the positive
part, and identifies the test gradient. -/
private theorem dd2DissipationStep
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    (hDb : Bornology.IsBounded D) {a b : ℝ}
    {F G : PParabolic.Existence.Replacement.SmoothLifting D a b} (k : ℝ)
    {w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (h₁ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD F w₁ d₁)
    (h₂ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD G w₂ d₂)
    (W Q : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hWrep : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ τ - w₂ τ) = W.interior τ)
    (hQpath : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      Q t = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2PositiveValueAt hD hDb W (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) t)
    {q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hQsource : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q τ) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max ((W.interior τ : PParabolic.Space n → ℝ) x +
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x, τ.val)) 0))
    (hStage : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      (1 / 2 : ℝ) * ‖Q t‖ ^ 2 - (1 / 2 : ℝ) * ‖Q s‖ ^ 2 =
        (∫ τ, (d₁ τ - d₂ τ) (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
        (∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) τ (q τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) :
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      (1 / 2 : ℝ) * ‖Q t‖ ^ 2 - (1 / 2 : ℝ) * ‖Q s‖ ^ 2 +
        ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ (q τ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t = 0) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      Q t = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2PositiveValueAt hD hDb W (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) t) ∧
    (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ∃ Z : PParabolic.Sobolev p hD,
        ((Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ τ - w₂ τ) : PParabolic.Space n → ℝ) x +
            (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x, τ.val))) ∧
        ((Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ τ x -
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G w₂ τ x)) ∧
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (q τ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          MeasureTheory.MemLp.toLp
            (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (Z.val.fst : PParabolic.Space n → ℝ)
              (Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
            (PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient
              (Lp.memLp Z.val.fst).aestronglyMeasurable (Lp.memLp Z.val.snd) 0)) := by
  have hQsourceGraph : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q τ) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ τ - w₂ τ) : PParabolic.Space n → ℝ) x +
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x, τ.val)) 0) := by
    filter_upwards [hQsource, hWrep] with τ hq' hw'
    have hw : (W.interior τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ τ - w₂ τ) : PParabolic.Space n → ℝ) := by
      exact (Lp.ext_iff.mp hw').symm
    filter_upwards [hq', hw] with x hxQ hxW
    rw [hxW] at hxQ
    exact hxQ
  have hBalance := dd2DissipationEnergyBalance p hDb k h₁ h₂ hq hStage
  have hMask := dd2DissipationPositivePartGradientMask p hD hDb k q hQsourceGraph
  exact ⟨hBalance, hQpath, hMask⟩

private theorem dd2_shiftTime_memLp
    {X : Type*} [NormedAddCommGroup X] {a H : ℝ} {q : ℝ≥0∞}
    {f : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → X}
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H))) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 H => f (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t))
      q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) := by
  apply MemLp.comp_of_map _
    (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable.aemeasurable
  rw [PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime]
  exact hf

private theorem dd2_difference_pathDerivative
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S₁ : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (S₂ : PParabolic.BoxUnionEnergySolution p hD hDb hH G) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD (S₁.path - S₂.path)
      (S₁.derivative - S₂.derivative) := by
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2_graphDerivative_sub p hD S₁.path S₂.path S₁.derivative S₂.derivative
    S₁.derivativeMemLp S₂.derivativeMemLp S₁.pathDerivative S₂.pathDerivative

private theorem dd2_parent_weakEquation
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    {F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)}
    (S₁ : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (S₂ : PParabolic.BoxUnionEnergySolution p hD hDb hH G)
    (hWrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (S₁.correction t - S₂.correction t) =
        (S₁.path - S₂.path).interior t) :
    ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a (a + H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
        (S₁.derivative - S₂.derivative)
          (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
            (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (S₁.correction t - S₂.correction t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
  intro v φ hφ hcφ hsupport
  let W : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H) := S₁.path - S₂.path
  let d : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    S₁.derivative - S₂.derivative
  have hderiv := dd2_difference_pathDerivative p hD hDb hH F G S₁ S₂
  have hder := hderiv.test v φ hφ hcφ hsupport
  have htime (t : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) :
      PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
        (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) = t := by
    apply Subtype.ext
    simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime,
      PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime]
  have hTimeIntegral :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
        (S₁.derivative - S₂.derivative)
          (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
            (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      change (S₁.derivative - S₂.derivative)
        (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
          (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)) v * φ t.val = _
      rw [htime t]
  have hRepIntegral :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (S₁.correction t - S₂.correction t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
        inner ℝ (W.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
    apply integral_congr_ae
    filter_upwards [hWrep] with t ht
    have he := congrArg (fun y : PParabolic.FunctionSpaces.ValueLp D =>
      inner ℝ y (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val) ht
    simpa [W] using he
  have hFlip :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
        inner ℝ (W.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
    linarith [hder]
  exact hTimeIntegral.trans (hFlip.trans (congrArg Neg.neg hRepIntegral.symm))

private theorem dd2_liftForcingPairing_eq_adjoint
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hLd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))))
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (q : PParabolic.MixedGraph p hD) :
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t) q =
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t q := by
  have hAdj := (PParabolic.FunctionSpaces.Internal.source_function_space_A2 p hD hDb).2.2.2.2
  have hLd' : (Ld.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative, PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using
      hLd (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  rw [hAdj]
  rw [L2.inner_def]
  unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing
  apply integral_congr_ae
  filter_upwards [hLd', ae_restrict_mem hD.measurableSet] with x hx hxD
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hx]
  ring

private theorem dd2_integrable_timeSlice {a b : ℝ}
    {s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b} {f : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    Integrable f (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
  exact hf.mono_measure Measure.restrict_le_self

private theorem dd2_shift_unshift_identity {a H : ℝ}
    (τ : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) :
    PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
      (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ) = τ := by
  apply Subtype.ext
  simp only [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime,
    PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime]
  ring

private theorem dd2_dual_eval_shift_unshift
    {a H : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ E) (q : E)
    (τ : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) :
    d (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
      (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ)) q = d τ q := by
  rw [dd2_shift_unshift_identity τ]

private theorem dd2_orderedLift_parent_integrand
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a H : ℝ}
    {F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)} (k : ℝ)
    (d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (Ld : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H))
    (hLd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => (fderiv ℝ (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x,t.val))
        ((0 : PParabolic.Space n),(1 : ℝ))))
    (q : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD)
    (τ : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) :
    ((d₁ - d₂)
        (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
          (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ)) +
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ)) (q τ) =
      (d₁ τ - d₂ τ) (q τ) +
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) τ (q τ) := by
  calc
    _ = (d₁ - d₂)
          (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
            (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ)) (q τ) +
          PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ) (q τ) := rfl
    _ = (d₁ τ - d₂ τ) (q τ) +
          PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ) (q τ) := by
      exact congrArg (fun r : ℝ => r +
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ) (q τ))
        (dd2_dual_eval_shift_unshift (d₁ - d₂) (q τ) τ)
    _ = _ := congrArg (fun r : ℝ => (d₁ τ - d₂ τ) (q τ) + r)
      (dd2_liftForcingPairing_eq_adjoint p hD hDb
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) Ld hLd τ (q τ))

private theorem dd2_orderedLift_parentOutput
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a H : ℝ}
    (hH : 0 < H) {F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)} (k : ℝ)
    (S₁ : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (S₂ : PParabolic.BoxUnionEnergySolution p hD hDb hH G)
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), ∀ x ∈ frontier D,
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x,t.val) ≤ 0) :
    ∃ L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H),
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x,t.val))) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => (fderiv ℝ (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x,t.val))
          ((0 : PParabolic.Space n),(1 : ℝ)))) ∧
      ∃ q : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD,
        MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
        AEStronglyMeasurable q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t) =
            Lp.posPart ((S₁.path - S₂.path) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) +
              L.interior t)) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), s.val ≤ t.val →
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((S₁.path - S₂.path + L) t) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((S₁.path - S₂.path + L) s) 0 =
              ∫ τ, ((S₁.derivative - S₂.derivative)
                    (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
                      (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ)) +
                  PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ)) (q τ)
                ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), s.val ≤ t.val →
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((S₁.path - S₂.path + L) t) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((S₁.path - S₂.path + L) s) 0 =
              (∫ τ, (S₁.derivative τ - S₂.derivative τ) (q τ)
                  ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
              (∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) τ (q τ)
                  ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) := by
  let w : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD :=
    S₁.correction - S₂.correction
  let W : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H) := S₁.path - S₂.path
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) :=
    S₁.correctionMemLp.sub S₂.correctionMemLp
  have hWrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = W.interior t := by
    filter_upwards [S₁.pathRep, S₂.pathRep] with t h₁ h₂
    change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
        (S₁.correction t - S₂.correction t) =
      S₁.path.interior t - S₂.path.interior t
    rw [map_sub, h₁, h₂]
  let d : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    S₁.derivative - S₂.derivative
  let f0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun t =>
    d (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
  have hf0 : MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) :=
    dd2_shiftTime_memLp (S₁.derivativeMemLp.sub S₂.derivativeMemLp)
  have hweak := dd2_parent_weakEquation p hD hDb hH S₁ S₂ hWrep
  have hparent := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_DD22_parent_export.{0, 0, 0}
    (n := n) (D := D) hn hD hDb hH p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k)
    w hw W hWrep f0 hf0 hweak hboundary
  obtain ⟨L, Ld, hL, hLd, q, hq, hqsm, hshared,
    _, _, _, _, _, _, _, _, _, _, _, hEndpoint⟩ := hparent
  refine ⟨L, Ld, hL, hLd, q, hq, hqsm, hshared, hEndpoint, ?_⟩
  intro s t hst
  have htest₁ := S₁.weakEquation.test q hq
  have htest₂ := S₂.weakEquation.test q hq
  have hDbase : Integrable
      (fun τ => (S₁.derivative τ - S₂.derivative τ) (q τ))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
    apply (htest₁.1.sub htest₂.1).congr
    filter_upwards [] with τ
    rfl
  have hDslice : Integrable
      (fun τ => (S₁.derivative τ - S₂.derivative τ) (q τ))
      (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := dd2_integrable_timeSlice hDbase
  have hForceEq : (fun τ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) τ (q τ)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)]
      (fun τ => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F τ (q τ) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p G τ (q τ)) := by
    exact Eventually.of_forall fun τ =>
      dd2LiftForcingPairing_sub_differenceLift p hD hDb F G k τ (q τ)
  have hForceBase : Integrable
      (fun τ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) τ (q τ))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) :=
    (htest₁.2.2.1.sub htest₂.2.2.1).congr hForceEq.symm
  have hForceSlice : Integrable
      (fun τ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) τ (q τ))
      (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := dd2_integrable_timeSlice hForceBase
  have hPoint (τ : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) :
      ((S₁.derivative - S₂.derivative)
          (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
            (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ)) +
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ)) (q τ) =
        (S₁.derivative τ - S₂.derivative τ) (q τ) +
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) τ (q τ) := by
      exact dd2_orderedLift_parent_integrand (F := F) (G := G)
        p hD hDb k
        S₁.derivative S₂.derivative (Ld := Ld) hLd q τ
  have hRight :
      (∫ τ, ((S₁.derivative - S₂.derivative)
              (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
                (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ)) +
            PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ)) (q τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        (∫ τ, (S₁.derivative τ - S₂.derivative τ) (q τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
        ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) τ (q τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    calc
      _ = ∫ τ, (S₁.derivative τ - S₂.derivative τ) (q τ) +
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) τ (q τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
        apply integral_congr_ae
        exact Eventually.of_forall hPoint
      _ = _ := integral_add hDslice hForceSlice
  calc
    _ = ∫ τ, ((S₁.derivative - S₂.derivative)
          (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
            (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ)) +
          PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ)) (q τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hEndpoint s t hst
    _ = _ := hRight

private theorem dd2_orderedLift_initialEnergy_zero
    {n : ℕ} (_p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a H : ℝ} (hH : 0 < H)
    {F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)} (k : ℝ)
    (W L : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H))
    (hW0 : W (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH)) = 0)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x,t.val)))
    (hinitial : ∀ x ∈ D, F.toFun (x,a) ≤ G.toFun (x,a) + k) :
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy
      ((W + L) (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH))) 0 = 0 := by
  let s₀ : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H) := PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH)
  have hsum : (W + L) s₀ = L s₀ := by simp [s₀, hW0]
  apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff
    ((W + L) s₀) (0 : PParabolic.FunctionSpaces.ValueLp D)).2
  have hzero : ((0 : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun _ => 0) := Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
  filter_upwards [hL s₀, ae_restrict_mem hD.measurableSet, hzero]
    with x hx hxD hx0
  have hxsum : ((W + L) s₀ : PParabolic.FunctionSpaces.ValueLp D) x =
      F.toFun (x,a) - G.toFun (x,a) - k := by
    rw [hsum, hx]
    simp [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift, s₀, PParabolic.FunctionSpaces.Evolution.initialTime]
  rw [hxsum, hx0]
  exact sub_nonpos.mpr (by nlinarith [hinitial x hxD])

private theorem dd2_orderedLift_positivePartEnergyFluxBalance
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    (hDb : Bornology.IsBounded D)
    {a b : ℝ} {F G : PParabolic.Existence.Replacement.SmoothLifting D a b}
    {w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (h₁ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD F w₁ d₁)
    (h₂ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD G w₂ d₂)
    (k : ℝ) (Q : PParabolic.FunctionSpaces.Evolution.HPath D a b) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hStage : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Q t) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Q s) 0 =
        (∫ τ, (d₁ τ - d₂ τ) (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
        (∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) τ (q τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Q t) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Q s) 0 +
        ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ (q τ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t = 0 := by
  intro s t hst
  have hweak := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceWeakEquationOnSlice p h₁ h₂ q hq s t
  have hforce := dd2DifferenceLiftForcingPairingOnSlice p hD hDb F G k q s t
  have hchain := hStage s t hst
  linarith [hchain, hweak, hforce]

private theorem dd2_graphGradient_memLp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (q : PParabolic.MixedGraph p hD) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p q) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
  exact Lp.memLp (q.val.fst.val.snd)

private theorem dd2_liftSpatialGradient_memLp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F · (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) p.q
      (PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨L, hL⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.exists_dd2_smooth_lift_sobolev_profile p hD hDb F
  have hgradient : ((L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F · (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :=
    (hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).2
  exact (memLp_congr_ae hgradient).mp (Lp.memLp (L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).val.snd)

private theorem dd2_liftedGradient_memLp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w t) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
  have hw : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w t)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    dd2_graphGradient_memLp p hD (w t)
  have hF : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F · (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) p.q
      (PParabolic.FunctionSpaces.spatialMeasure D) := dd2_liftSpatialGradient_memLp p hD hDb F t
  exact hw.add hF

private theorem dd2_fluxDifference_eq_positiveSetIntegral
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a H : ℝ}
    {F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)}
    {w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD}
    (Zpath : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H)) (τ : PParabolic.FunctionSpaces.Evolution.Time a (a + H))
    (q : PParabolic.MixedGraph p hD)
    (hmask : ∃ Z : PParabolic.Sobolev p hD,
      ((Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (Zpath.interior τ : PParabolic.Space n → ℝ)) ∧
      ((Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ τ x -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G w₂ τ x)) ∧
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p q =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        MeasureTheory.MemLp.toLp
          (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (Z.val.fst : PParabolic.Space n → ℝ)
            (Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
          (PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient
            (Lp.memLp Z.val.fst).aestronglyMeasurable (Lp.memLp Z.val.snd) 0)) :
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ q - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G w₂ τ q =
      ∫ x in {x | 0 < (Zpath.interior τ : PParabolic.Space n → ℝ) x},
        inner ℝ
          (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ τ x) -
            PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G w₂ τ x))
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ τ x -
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G w₂ τ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
    Integrable (fun x => inner ℝ
      (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ τ x) -
        PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G w₂ τ x))
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ τ x -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G w₂ τ x))
      ((PParabolic.FunctionSpaces.spatialMeasure D).restrict
        {x | 0 < (Zpath.interior τ : PParabolic.Space n → ℝ) x}) := by
  rcases hmask with ⟨Z, hZvalue, hZgradient, hqgradient⟩
  have hU : Integrable
      (fun x => inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ τ x))
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p q x)) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p
      (dd2_liftedGradient_memLp p hD hDb F w₁ τ)
      (dd2_graphGradient_memLp p hD q)
  have hV : Integrable
      (fun x => inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G w₂ τ x))
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p q x)) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p
      (dd2_liftedGradient_memLp p hD hDb G w₂ τ)
      (dd2_graphGradient_memLp p hD q)
  have hset : MeasurableSet {x : PParabolic.Space n | 0 < (Zpath.interior τ : PParabolic.Space n → ℝ) x} :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable
  have hpoint : (fun x =>
      inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ τ x)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p q x) -
        inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G w₂ τ x)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p q x)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D]
      ({x | 0 < (Zpath.interior τ : PParabolic.Space n → ℝ) x}.indicator
        (fun x => inner ℝ
          (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ τ x) -
            PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G w₂ τ x))
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ τ x -
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G w₂ τ x))) := by
    have htoLp := (PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient
      (Lp.memLp Z.val.fst).aestronglyMeasurable (Lp.memLp Z.val.snd) 0).coeFn_toLp
    filter_upwards [hqgradient, htoLp, hZvalue, hZgradient] with x hxq hto hxv hxg
    have hq : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p q x =
        if 0 < (Z.val.fst : PParabolic.Space n → ℝ) x then
          (Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x else 0 := by
      simpa [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, Set.indicator_apply,
        Set.mem_ofPred_eq] using hxq.trans hto
    have hxv' : (Z.val.fst : PParabolic.Space n → ℝ) x =
        (Zpath.interior τ : PParabolic.Space n → ℝ) x := hxv
    have hxg' : (Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x =
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ τ x - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G w₂ τ x := hxg
    by_cases hs : 0 < (Zpath.interior τ : PParabolic.Space n → ℝ) x
    · have hs' : 0 < (Z.val.fst : PParabolic.Space n → ℝ) x := by rw [hxv']; exact hs
      have hq' : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p q x = (Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x := by
        simpa [hs'] using hq
      rw [hq', hxg']
      simp [hs, inner_sub_left]
    · have hs' : ¬ 0 < (Z.val.fst : PParabolic.Space n → ℝ) x := by
        rw [hxv']; exact hs
      have hq' : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p q x = 0 := by simpa [hs'] using hq
      rw [hq']
      simp [hs]
  have hindicator : Integrable
      ({x | 0 < (Zpath.interior τ : PParabolic.Space n → ℝ) x}.indicator
        (fun x => inner ℝ
          (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ τ x) -
            PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G w₂ τ x))
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ τ x -
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G w₂ τ x))) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (hU.sub hV).congr hpoint
  refine ⟨?_, (integrable_indicator_iff hset).mp hindicator⟩
  change (∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ τ x))
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p q x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
    (∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G w₂ τ x))
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p q x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = _
  rw [← integral_sub hU hV, ← integral_indicator hset]
  exact integral_congr_ae hpoint

private theorem dd2_flux_monotonicity_nonneg {n : ℕ} (p : PParabolic.Exponent)
    (hn : 1 ≤ n) (x y : PParabolic.HilbertVec n) :
    0 ≤ inner ℝ (PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y) (x - y) := by
  by_cases hp : p.val ≤ 2
  · have hB2 := (PParabolic.Equation.Internal.singular_weighted_monotonicity
      p hp hn 0 x y).2
    have hcoeff : 0 ≤ (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2) :=
      mul_nonneg (sub_nonneg.mpr (by linarith only [p.one_lt]))
        (Real.rpow_nonneg (by norm_num) _)
    have hden : 0 ≤ (0 : ℝ) + ‖x‖ + ‖y‖ := by positivity
    have hratio : 0 ≤ ‖x - y‖ ^ 2 /
        ((0 : ℝ) + ‖x‖ + ‖y‖) ^ (2 - p.val) :=
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg hden _)
    have hweighted : 0 ≤ (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2) *
        (‖x - y‖ ^ 2 / ((0 : ℝ) + ‖x‖ + ‖y‖) ^ (2 - p.val)) :=
      mul_nonneg hcoeff hratio
    have hB2' : (p.val - 1) * (2 : ℝ) ^ ((p.val - 2) / 2) *
        (‖x - y‖ ^ 2 / ((0 : ℝ) + ‖x‖ + ‖y‖) ^ (2 - p.val)) ≤
        inner ℝ (PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y) (x - y) := by
      simpa only [NNReal.coe_zero, PParabolic.Equation.Internal.regularizedFlux_zero_parameter] using hB2
    exact hweighted.trans hB2'
  · have hp2 : 2 ≤ p.val := by linarith
    have hB9 := (PParabolic.Existence.Internal.Resolutivity.pFlux_degenerate_coercivity p hp2).2 n x y
    have hconst : 0 ≤ (2 : ℝ) ^ (2 - p.val) / (p.val - 1) :=
      le_of_lt (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (sub_pos.mpr p.one_lt))
    have hnorm : 0 ≤ ‖x - y‖ ^ p.val :=
      Real.rpow_nonneg (norm_nonneg _) _
    exact (mul_nonneg hconst hnorm).trans hB9

private theorem dd2_orderedLift_positiveSetMask
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    {F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)} (k : ℝ)
    (S₁ : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (S₂ : PParabolic.BoxUnionEnergySolution p hD hDb hH G)
    (L : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H))
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x,t.val)))
    (q : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD)
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t) =
        Lp.posPart ((S₁.path - S₂.path) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) + L.interior t)) :
    ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      ∃ Z : PParabolic.Sobolev p hD,
        ((Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath S₁.path S₂.path L).interior τ : PParabolic.Space n → ℝ)) ∧
        ((Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S₁.correction τ x -
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G S₂.correction τ x)) ∧
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (q τ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          MeasureTheory.MemLp.toLp
            (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (Z.val.fst : PParabolic.Space n → ℝ)
              (Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
            (PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient
              (Lp.memLp Z.val.fst).aestronglyMeasurable (Lp.memLp Z.val.snd) 0) := by
  let W : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H) := S₁.path - S₂.path
  let w : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD :=
    S₁.correction - S₂.correction
  have hWrep : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w τ) = W.interior τ := by
    filter_upwards [S₁.pathRep, S₂.pathRep] with τ h₁ h₂
    change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
        (S₁.correction τ - S₂.correction τ) =
      S₁.path.interior τ - S₂.path.interior τ
    rw [map_sub, h₁, h₂]
  have hQsource : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q τ) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w τ) : PParabolic.Space n → ℝ) x +
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x, τ.val)) 0) := by
    filter_upwards [hshared, hWrep] with τ hq hw
    have hq' : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q τ) =
        Lp.posPart ((S₁.path - S₂.path).interior τ + L.interior τ) := by
      simpa [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hq
    have hqae := Lp.ext_iff.mp hq'
    have hpos := Lp.coeFn_posPart ((S₁.path - S₂.path).interior τ + L.interior τ)
    have hw' : (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w τ) : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] (W.interior τ : PParabolic.Space n → ℝ) := by
      exact Lp.ext_iff.mp hw
    have hsum := Lp.coeFn_add (W.interior τ) (L.interior τ)
    filter_upwards [hqae, hpos, hw', hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ), hsum]
      with x hq hpos hwx hLx hsumx
    have hval : ((W.interior τ + L.interior τ : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x =
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w τ) : PParabolic.Space n → ℝ) x +
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x, τ.val) := by
      have hLx' : (L.interior τ : PParabolic.Space n → ℝ) x =
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x, τ.val) := by
        simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hLx
      calc
        _ = (W.interior τ : PParabolic.Space n → ℝ) x +
            (L.interior τ : PParabolic.Space n → ℝ) x := hsumx
        _ = _ := congrArg₂ (fun u v : ℝ => u + v) hwx.symm hLx'
    calc
      _ = (Lp.posPart ((S₁.path - S₂.path).interior τ + L.interior τ)) x := hq
      _ = max ((W.interior τ + L.interior τ : PParabolic.FunctionSpaces.ValueLp D) x) 0 := hpos
      _ = _ := by rw [hval]
  have hmask := dd2DissipationPositivePartGradientMask p hD hDb k q hQsource
  filter_upwards [hmask, hWrep] with τ hτ hw
  obtain ⟨Z, hZvalue, hZgradient, hZmask⟩ := hτ
  have hWval : ((W.interior τ + L.interior τ : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w τ) : PParabolic.Space n → ℝ) x +
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x, τ.val)) := by
    have hWae : (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w τ) : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] (W.interior τ : PParabolic.Space n → ℝ) :=
      Lp.ext_iff.mp hw
    have hsum := Lp.coeFn_add (W.interior τ) (L.interior τ)
    filter_upwards [hsum, hWae, hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)] with x hsum hW hLx
    have hLx' : (L.interior τ : PParabolic.Space n → ℝ) x =
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x, τ.val) := by
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hLx
    calc
      _ = (W.interior τ : PParabolic.Space n → ℝ) x + (L.interior τ : PParabolic.Space n → ℝ) x := hsum
      _ = _ := congrArg₂ (fun u v : ℝ => u + v) hW.symm hLx'
  refine ⟨Z, hZvalue.trans hWval.symm, hZgradient, hZmask⟩

private def dd2OrderedLiftDissipationDensity
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    {F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)}
    (S₁ : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (S₂ : PParabolic.BoxUnionEnergySolution p hD hDb hH G)
    (L : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H)) (τ : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) : ℝ :=
  ∫ x in {x | 0 < ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath S₁.path S₂.path L).interior τ : PParabolic.Space n → ℝ) x},
    inner ℝ
      (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S₁.correction τ x) -
        PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G S₂.correction τ x))
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S₁.correction τ x -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G S₂.correction τ x) ∂PParabolic.FunctionSpaces.spatialMeasure D

private theorem dd2_orderedLift_totalDifference_ae
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    {F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)} (k : ℝ)
    (S₁ : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (S₂ : PParabolic.BoxUnionEnergySolution p hD hDb hH G)
    (L : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H))
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x,t.val)))
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H)) :
    ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath S₁.path S₂.path L) t : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => (S₁.path t : PParabolic.Space n → ℝ) x -
        (S₂.path t : PParabolic.Space n → ℝ) x + F.toFun (x,t.val) -
          G.toFun (x,t.val) - k) := by
  have hadd := Lp.coeFn_add ((S₁.path t - S₂.path t)) (L t)
  have hsub := Lp.coeFn_sub (S₁.path t) (S₂.path t)
  filter_upwards [hadd, hsub, hL t] with x haddx hsubx hLx
  change ((S₁.path t - S₂.path t + L t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x = _
  calc
    _ = ((S₁.path t - S₂.path t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x +
        (L t : PParabolic.FunctionSpaces.ValueLp D) x := haddx
    _ = _ := by
      rw [hsubx, hLx]
      simp [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift]
      ring

private theorem dd2_orderedLift_dissipation_properties
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a H : ℝ}
    (hH : 0 < H) {F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)}
    (S₁ : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (S₂ : PParabolic.BoxUnionEnergySolution p hD hDb hH G)
    (L : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H))
    (q : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)))
    (hmask : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      ∃ Z : PParabolic.Sobolev p hD,
        ((Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath S₁.path S₂.path L).interior τ : PParabolic.Space n → ℝ)) ∧
        ((Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S₁.correction τ x -
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G S₂.correction τ x)) ∧
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (q τ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          MeasureTheory.MemLp.toLp
            (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (Z.val.fst : PParabolic.Space n → ℝ)
              (Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
            (PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient
              (Lp.memLp Z.val.fst).aestronglyMeasurable (Lp.memLp Z.val.snd) 0)) :
    Integrable (fun τ => dd2OrderedLiftDissipationDensity p hD hDb hH S₁ S₂ L τ)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), s.val ≤ t.val →
      ∫ τ, dd2OrderedLiftDissipationDensity p hD hDb hH S₁ S₂ L τ
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t =
        ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F S₁.correction τ (q τ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G S₂.correction τ (q τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), s.val ≤ t.val →
      0 ≤ ∫ τ, dd2OrderedLiftDissipationDensity p hD hDb hH S₁ S₂ L τ
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  have htest₁ := S₁.weakEquation.test q hq
  have htest₂ := S₂.weakEquation.test q hq
  have hbase : Integrable
      (fun τ => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F S₁.correction τ (q τ) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G S₂.correction τ (q τ))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := htest₁.2.1.sub htest₂.2.1
  have hfluxEq : (fun τ => dd2OrderedLiftDissipationDensity p hD hDb hH S₁ S₂ L τ) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)]
      (fun τ => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F S₁.correction τ (q τ) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p G S₂.correction τ (q τ)) := by
    filter_upwards [hmask] with τ hτ
    obtain ⟨Z, hZv, hZg, hZmask⟩ := hτ
    exact (dd2_fluxDifference_eq_positiveSetIntegral p hD hDb
      (F := F) (G := G) (Zpath := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath S₁.path S₂.path L) τ (q τ)
      ⟨Z, hZv, hZg, hZmask⟩).1.symm
  have hDensity : Integrable
      (fun τ => dd2OrderedLiftDissipationDensity p hD hDb hH S₁ S₂ L τ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := hbase.congr hfluxEq.symm
  refine ⟨hDensity, ?_, ?_⟩
  · intro s t hst
    apply integral_congr_ae
    exact hfluxEq.filter_mono (ae_mono Measure.restrict_le_self)
  · intro s t hst
    apply integral_nonneg_of_ae
    exact Eventually.of_forall fun τ => by
      unfold dd2OrderedLiftDissipationDensity
      apply integral_nonneg_of_ae
      exact Eventually.of_forall fun x => dd2_flux_monotonicity_nonneg p hn
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S₁.correction τ x)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G S₂.correction τ x)

/-- The dissipation identity and order conclusion for two
energy solutions with their fixed smooth lifts. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2EnergyOrderStepCore
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a H : ℝ}
    (hH : 0 < H) {F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)}
    (S₁ : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (S₂ : PParabolic.BoxUnionEnergySolution p hD hDb hH G) (k : ℝ)
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), ∀ x ∈ frontier D,
      F.toFun (x,t.val) ≤ G.toFun (x,t.val) + k)
    (hinitial : ∀ x ∈ D, F.toFun (x,a) ≤ G.toFun (x,a) + k) :
    ∃ L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H),
      ∃ q : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD,
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x,t.val))) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (fderiv ℝ (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x,t.val))
            ((0 : PParabolic.Space n),(1 : ℝ)))) ∧
        MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
        AEStronglyMeasurable q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
        (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q τ) =
            Lp.posPart ((S₁.path - S₂.path) (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) + L.interior τ)) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), s.val ≤ t.val →
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((S₁.path - S₂.path + L) t) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((S₁.path - S₂.path + L) s) 0 =
              ∫ τ, ((S₁.derivative - S₂.derivative)
                    (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
                      (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ)) +
                  PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ)) (q τ)
                ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), s.val ≤ t.val →
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((S₁.path - S₂.path + L) t) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((S₁.path - S₂.path + L) s) 0 =
              (∫ τ, (S₁.derivative τ - S₂.derivative τ) (q τ)
                  ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
              (∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) τ (q τ)
                  ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
          (1 / 2 : ℝ) *
              ‖Lp.posPart ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath S₁.path S₂.path L) t - 0)‖ ^ 2 +
            ∫ (τ : PParabolic.FunctionSpaces.Evolution.Time a (a + H)), (∫ x in {x | 0 < ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath S₁.path S₂.path L).interior τ :
                PParabolic.Space n → ℝ) x},
              inner ℝ
                (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S₁.correction τ x) -
                  PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G S₂.correction τ x))
                (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S₁.correction τ x -
                  PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G S₂.correction τ x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
                (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH)) t = 0) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
          0 ≤ ∫ (τ : PParabolic.FunctionSpaces.Evolution.Time a (a + H)), (∫ x in {x | 0 < ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath S₁.path S₂.path L).interior τ :
                PParabolic.Space n → ℝ) x},
              inner ℝ
                (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S₁.correction τ x) -
                  PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G S₂.correction τ x))
                (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S₁.correction τ x -
                  PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G S₂.correction τ x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
                (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH)) t) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((S₁.path - S₂.path + L) t) 0 = 0) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            (S₁.path t : PParabolic.Space n → ℝ) x + F.toFun (x,t.val) ≤
              (S₂.path t : PParabolic.Space n → ℝ) x + G.toFun (x,t.val) + k) := by
  have hboundaryDiff : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), ∀ x ∈ frontier D,
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x,t.val) ≤ 0 := by
    intro t x hx
    change F.toFun (x,t.val) - G.toFun (x,t.val) - k ≤ 0
    linarith [hboundary t x hx]
  have hparent := Wiener.Resolutivity.Dirichlet.dd2_orderedLift_parentOutput (n := n) (hn := hn) (p := p) (D := D)
    (hD := hD) (hDb := hDb) (a := a) (H := H) (hH := hH)
    (F := F) (G := G) k S₁ S₂ hboundaryDiff
  obtain ⟨L, Ld, hL, hLd, q, hq, hqsm, hshared, hEndpoint, hStage⟩ := hparent
  let Zpath : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H) := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath S₁.path S₂.path L
  let t₀ : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H) := PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH)
  have hW0 : (S₁.path - S₂.path) t₀ = 0 := by
    apply sub_eq_zero.mpr
    exact S₁.initialZero.trans S₂.initialZero.symm
  have hInitialEnergy := Wiener.Resolutivity.Dirichlet.dd2_orderedLift_initialEnergy_zero p hD hH k
    (S₁.path - S₂.path) L (by simpa [t₀] using hW0) hL hinitial
  have hmask := Wiener.Resolutivity.Dirichlet.dd2_orderedLift_positiveSetMask p hD hDb hH k
    S₁ S₂ L hL q hshared
  have hDissProps := Wiener.Resolutivity.Dirichlet.dd2_orderedLift_dissipation_properties hn p hD hDb hH
    S₁ S₂ L q hq hmask
  have hEnergyFlux := Wiener.Resolutivity.Dirichlet.dd2_orderedLift_positivePartEnergyFluxBalance
    p hDb S₁.weakEquation S₂.weakEquation k Zpath q hq hStage
  have ht₀t (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H)) : t₀.val ≤ t.val := by
    change a ≤ t.val
    exact t.property.1
  refine ⟨L, Ld, q, hL, hLd, hq, hqsm, hshared, hEndpoint, hStage,
    ?_, ?_, ?_, ?_⟩
  · intro t
    have hbal := hEnergyFlux t₀ t (ht₀t t)
    have hinit : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Zpath t₀) 0 = 0 := by
      simpa [Zpath, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath] using hInitialEnergy
    have hden := hDissProps.2.1 t₀ t (ht₀t t)
    have hEnergy : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Zpath t) 0 +
        ∫ τ, Wiener.Resolutivity.Dirichlet.dd2OrderedLiftDissipationDensity p hD hDb hH S₁ S₂ L τ
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure t₀ t = 0 := by
      have hbal' := hbal
      rw [hinit, sub_zero] at hbal'
      rw [← hden] at hbal'
      exact hbal'
    simpa [Zpath, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath, PParabolic.Analysis.Internal.Analysis.positivePartEnergy,
      Wiener.Resolutivity.Dirichlet.dd2OrderedLiftDissipationDensity] using hEnergy
  · intro t
    exact hDissProps.2.2 t₀ t (ht₀t t)
  · intro t
    have hbalance := hEnergyFlux t₀ t (ht₀t t)
    have hden := hDissProps.2.1 t₀ t (ht₀t t)
    have hnonneg := hDissProps.2.2 t₀ t (ht₀t t)
    have hinit : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Zpath t₀) 0 = 0 := by
      simpa [Zpath, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath] using hInitialEnergy
    have hEnergy : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Zpath t) 0 +
        ∫ τ, Wiener.Resolutivity.Dirichlet.dd2OrderedLiftDissipationDensity p hD hDb hH S₁ S₂ L τ
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure t₀ t = 0 := by
      have hbal := hbalance
      rw [hinit, sub_zero, ← hden] at hbal
      exact hbal
    have hzero : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Zpath t) 0 = 0 := by
      have hpos := PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg (Zpath t) 0
      linarith [hEnergy, hnonneg, hpos]
    simpa [Zpath, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath] using hzero
  · intro t
    have hden := hDissProps.2.2 t₀ t (ht₀t t)
    have henergy := hDissProps.2.1 t₀ t (ht₀t t)
    have hbalance := hEnergyFlux t₀ t (ht₀t t)
    have hinit : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Zpath t₀) 0 = 0 := by
      simpa [Zpath, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath] using hInitialEnergy
    have hzero : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Zpath t) 0 = 0 := by
      have hbal := hbalance
      rw [hinit, sub_zero, ← henergy] at hbal
      have hnonneg := PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg (Zpath t) 0
      linarith [hbal, hden, hnonneg]
    have hZle := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff
      (Zpath t) (0 : PParabolic.FunctionSpaces.ValueLp D)).mp hzero
    have hrep := Wiener.Resolutivity.Dirichlet.dd2_orderedLift_totalDifference_ae p hD hDb hH k S₁ S₂ L hL t
    have hzeroFn : ((0 : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun _ => 0) := Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
    filter_upwards [hZle, hrep, hzeroFn] with x hx hrep hz
    change (Zpath t : PParabolic.Space n → ℝ) x ≤ ((0 : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x at hx
    rw [hz] at hx
    rw [hrep] at hx
    linarith

end Wiener.Resolutivity.Dirichlet

end
