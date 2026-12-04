/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.Pairing
public import PParabolic.Equation.Weak.AveragedResidual.TranslatedTests
public import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


/-! Actual joint forward-averaged residual from the literal weak source PDE. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.AveragedResidual
variable {n : ℕ}

/-- Full original energy plus the literal original PDE give the genuine forward
averaged weak inequality on arbitrary joint interior tests. The averaged flux
is the average of the original nonlinear flux. No time derivative is assumed. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.source_forwardAverage_inequality {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c h : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a c V G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V G) (hh : 0<h)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a (c-h))) (hφ : ∀ y, 0≤φ.val y) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V
    let f := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => PParabolic.Equation.pFlux p (G y) i)
    Integrable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y) μ ∧
    (∀ i, Integrable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f i (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) μ) ∧
    (∫ y, (∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f i (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y ∂μ) ≤ 0 := by
  let μx := volume.restrict D
  let μ := μx.prod (volume : Measure ℝ)
  let ν := volume.restrict (Ioc 0 h)
  let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V
  let f := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => PParabolic.Equation.pFlux p (G y) i)
  let q := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
  let Q := fun i : Fin n => fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i
  have hv : MemLp v p.q μ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hE.value_memLp
  have hf : ∀ i, MemLp (f i) p.dual.q μ := fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ ((PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp).eval_piLp i)
  have hq : MemLp q p.dual.q μ := by
    have hq₀ := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q
      (volume.prod volume)
    dsimp only [μ, μx]
    rw [Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) D]
    exact hq₀.restrict _
  have hQ : ∀ i, MemLp (Q i) p.q μ := by
    intro i
    have hQ₀ := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q
      (volume.prod volume)).eval_piLp i
    dsimp only [μ, μx]
    rw [Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) D]
    exact hQ₀.restrict _
  have hT := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardAverage_pairing_fubini μx p p.dual p.holder_conjugate.symm h v q hv hq
  have hS := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardAverage_pairing_fubini μx p.dual p p.holder_conjugate h
    (f i) (Q i) (hf i) (hQ i)
  let R : ℝ → ℝ := fun r =>
    (∑ i, ∫ y, f i (y.1,y.2+r)*Q i y ∂μ) -
      ∫ y, v (y.1,y.2+r)*q y ∂μ
  have hRint : Integrable R ν :=
    (integrable_finsetSum Finset.univ (fun i _ => (hS i).1)).sub hT.1
  have hRnonpos : ∀ᵐ r ∂ν, R r ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c) :=
      ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translatedTest_mem φ hr.1.le hr.2⟩
    have ht0 : (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G ψ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) ≤ 0 :=
      H.inequality ψ (fun y => by
        change 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ.val y
        rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest_apply]
        exact hφ _)
    have hti : Integrable (fun y => v y*q (y.1,y.2-r)) μ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integrable μx p p.dual p.holder_conjugate.symm r v q hv hq
    have hsi : ∀ i, Integrable (fun y => f i y*Q i (y.1,y.2-r)) μ := fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integrable μx p.dual p p.holder_conjugate r (f i) (Q i) (hf i) (hQ i)
    have heq : R r = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G ψ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c := by
      dsimp only [R]
      have hs (i : Fin n) : (∫ y, f i (y.1,y.2+r)*Q i y ∂μ) =
          ∫ y, f i y*Q i (y.1,y.2-r) ∂μ :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integral_eq μx p.dual p p.holder_conjugate r
          (f i) (Q i) (hf i) (hQ i)
      simp_rw [hs]
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integral_eq μx p p.dual p.holder_conjugate.symm r v q hv hq]
      rw [← integral_finsetSum Finset.univ (fun i _ => hsi i), ← integral_sub
        (integrable_finsetSum Finset.univ (fun i _ => hsi i)) hti]
      rw [show (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G ψ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) =
        ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G ψ) y ∂μ by
          simpa only [mul_one, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, μ, μx] using PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_pairing_eq (μ := μx)
            (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G ψ) (fun _ => 1)]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y.2 ∈ Ioo a c
      · simp only [v, f, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, mem_prod, mem_univ, true_and, hy,
          indicator_of_mem]
        change _ = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ) y
        rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.testTimeDerivative_translateTest r φ.property.1,
          PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.testSpatialGradient_translateTest r φ.property.1, PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]
        dsimp only [Q, q]
        simp_rw [mul_comm (PParabolic.Equation.pFlux p (G y) _)]
        ring
      · have hny : y ∉ univ ×ˢ Ioo a c := fun hmem => hy hmem.2
        simp only [v, f, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, indicator_of_notMem hny, zero_mul,
          Finset.sum_const_zero, sub_zero]
    rw [heq]
    exact ht0
  have hRle : (∫ r, R r ∂ν) ≤ 0 := integral_nonpos_of_ae hRnonpos
  refine ⟨hT.2.1, fun i => (hS i).2.1, ?_⟩
  rw [integral_sub (integrable_finsetSum Finset.univ (fun i _ => (hS i).2.1)) hT.2.1,
    integral_finsetSum Finset.univ (fun i _ => (hS i).2.1)]
  simp_rw [(hS _).2.2]
  rw [hT.2.2, ← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun i _ => (hS i).1),
    ← mul_sub, ← integral_sub (integrable_finsetSum Finset.univ (fun i _ => (hS i).1)) hT.1]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hh).le hRle

/-- Literal original local source consumer. All full-energy data on the chosen
compactly contained subcylinder are constructed from its original membership. -/
private theorem local_source_forwardAverage_inequality {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b T a c h : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hUD : closure U ⊆ D) (hba : b<a) (hac : a<c) (hcT : c<T) (hh : 0<h)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder U a (c-h))) (hφ : ∀ y, 0≤φ.val y) :
    let μ := (volume.restrict U).prod (volume : Measure ℝ)
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V
    let f := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => PParabolic.Equation.pFlux p (G y) i)
    Integrable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y) μ ∧
    (∀ i, Integrable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f i (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) μ) ∧
    (∫ y, (∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f i (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y ∂μ) ≤ 0 :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.source_forwardAverage_inequality
    ((PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.restrict (h := H) (subset_closure.trans hUD) hba.le hcT.le))
    (H.localEnergy U hU hcU hUD a c hba hac hcT) hh φ hφ

end Wiener.LocalEnergy.Weak.AveragedResidual
