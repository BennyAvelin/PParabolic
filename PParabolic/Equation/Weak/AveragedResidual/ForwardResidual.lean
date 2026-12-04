/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.Quotient
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


/-! Temporal averaging of the actual forced difference residual.
The flux is kept as the average of its original physical coordinates. -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.AveragedResidual

private theorem smooth_test_memLp {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) (q : ℝ≥0∞) :
    MemLp φ.val q ((volume.restrict D).prod volume) := by
  rw [Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) D]
  exact (φ.property.1.continuous.memLp_of_hasCompactSupport
    (μ := volume.prod volume) φ.property.2.1).restrict _

/-- Temporal translation and Fubini preserve the original forced residual.
In particular the flux here is not replaced by the flux of an average. -/
private theorem forwardAverage_forced_residual
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {b T h : ℝ}
    (Q : PParabolic.Space n × ℝ → ℝ) (F : Fin n → PParabolic.Space n × ℝ → ℝ)
    (R : PParabolic.Space n × ℝ → ℝ)
    (hQ : MemLp Q p.q ((volume.restrict D).prod volume))
    (hF : ∀ i, MemLp (F i) p.dual.q ((volume.restrict D).prod volume))
    (hR : MemLp R p.dual.q ((volume.restrict D).prod volume))
    (hres : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
        (∑ i, F i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-R y*φ.val y
        ∂(volume.restrict D).prod volume) ≤ 0)
    (hh : 0 < h) (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b (T-h)))
    (hφ : ∀ y, 0 ≤ φ.val y) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let Qh := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => Q (y.1,t)) y.2
    let Fh := fun i (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2
    let Rh := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => R (y.1,t)) y.2
    Integrable (fun y => Qh y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y) μ ∧
    (∀ i, Integrable (fun y => Fh i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) μ) ∧
    Integrable (fun y => Rh y*φ.val y) μ ∧
    (∫ y, -Qh y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y+
      (∑ i, Fh i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-Rh y*φ.val y ∂μ) ≤ 0 := by
  dsimp only
  let μx := volume.restrict D
  let μ := μx.prod (volume : Measure ℝ)
  let ν := volume.restrict (Ioc 0 h)
  let q := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
  let S := fun i : Fin n => fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i
  have hq : MemLp q p.dual.q μ := by
    dsimp only [μ,μx]
    rw [Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) D]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q
      (volume.prod volume)).restrict _
  have hS : ∀ i, MemLp (S i) p.q μ := by
    intro i
    dsimp only [μ,μx]
    rw [Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) D]
    exact ((PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q
      (volume.prod volume)).eval_piLp i).restrict _
  have hφp : MemLp φ.val p.q μ := smooth_test_memLp φ p.q
  have hT := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardAverage_pairing_fubini μx p p.dual p.holder_conjugate.symm h Q q hQ hq
  have hB := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardAverage_pairing_fubini μx p.dual p p.holder_conjugate h
    (F i) (S i) (hF i) (hS i)
  have hL := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardAverage_pairing_fubini μx p.dual p p.holder_conjugate h R φ.val hR hφp
  let V : ℝ → ℝ := fun r => -(∫ y, Q (y.1,y.2+r)*q y ∂μ)+
    (∑ i, ∫ y, F i (y.1,y.2+r)*S i y ∂μ)-∫ y, R (y.1,y.2+r)*φ.val y ∂μ
  have hVi : Integrable V ν :=
    (hT.1.neg.add (integrable_finsetSum Finset.univ (fun i _ => (hB i).1))).sub hL.1
  have hV0 : ∀ᵐ r ∂ν, V r ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
      ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ.val,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translatedTest_mem φ hr.1.le hr.2⟩
    have hψ0 : ∀ y, 0 ≤ ψ.val y := fun y => by
      change 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ.val y
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest_apply]
      exact hφ _
    have hTi := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integrable μx p p.dual p.holder_conjugate.symm r Q q hQ hq
    have hBi := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integrable μx p.dual p p.holder_conjugate
      r (F i) (S i) (hF i) (hS i)
    have hLi := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integrable μx p.dual p p.holder_conjugate r R φ.val hR hφp
    have he : V r = ∫ y, -Q y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y+
        (∑ i, F i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y i)-R y*ψ.val y ∂μ := by
      dsimp only [V]
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integral_eq μx p p.dual p.holder_conjugate.symm r Q q hQ hq,
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integral_eq μx p.dual p p.holder_conjugate r R φ.val hR hφp]
      have hshift (i : Fin n) : (∫ y, F i (y.1,y.2+r)*S i y ∂μ) =
          ∫ y, F i y*S i (y.1,y.2-r) ∂μ :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integral_eq μx p.dual p p.holder_conjugate r
          (F i) (S i) (hF i) (hS i)
      simp_rw [hshift]
      rw [← integral_neg,← integral_finsetSum Finset.univ (fun i _ => hBi i),
        ← integral_add (f := fun y => -(Q y*q (y.1,y.2-r)))
          (g := fun y => ∑ i, F i y*S i (y.1,y.2-r))
          hTi.neg (integrable_finsetSum Finset.univ (fun i _ => hBi i)),
        ← integral_sub (f := fun y => -(Q y*q (y.1,y.2-r))+
          ∑ i, F i y*S i (y.1,y.2-r)) (g := fun y => R y*φ.val (y.1,y.2-r))
          (hTi.neg.add (integrable_finsetSum Finset.univ (fun i _ => hBi i))) hLi]
      apply integral_congr_ae
      filter_upwards [] with y
      dsimp only [ψ]
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.testTimeDerivative_translateTest r φ.property.1,
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.testSpatialGradient_translateTest r φ.property.1,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest_apply]
      dsimp only [q,S]
      ring
    rw [he]
    exact hres ψ hψ0
  refine ⟨hT.2.1,fun i => (hB i).2.1,hL.2.1,?_⟩
  have hVint : (∫ r, V r ∂ν) ≤ 0 := integral_nonpos_of_ae hV0
  simp_rw [neg_mul]
  change (∫ y, -(PParabolic.Analysis.Internal.movingTimeAverage h (fun t => Q (y.1,t)) y.2*q y)+
    (∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*S i y)-
    PParabolic.Analysis.Internal.movingTimeAverage h (fun t => R (y.1,t)) y.2*φ.val y ∂μ) ≤ 0
  rw [integral_sub (f := fun y => -(PParabolic.Analysis.Internal.movingTimeAverage h (fun t => Q (y.1,t)) y.2*q y)+
      ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*S i y)
      (g := fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => R (y.1,t)) y.2*φ.val y)
      (hT.2.1.neg.add (integrable_finsetSum Finset.univ (fun i _ => (hB i).2.1)))
      hL.2.1,
    integral_add (f := fun y => -(PParabolic.Analysis.Internal.movingTimeAverage h (fun t => Q (y.1,t)) y.2*q y))
      (g := fun y => ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*S i y)
      hT.2.1.neg (integrable_finsetSum Finset.univ (fun i _ => (hB i).2.1)),
    integral_neg,integral_finsetSum Finset.univ (fun i _ => (hB i).2.1)]
  have hBval (i : Fin n) := (hB i).2.2
  simp_rw [hBval]
  rw [hT.2.2,hL.2.2,← Finset.mul_sum,← integral_finsetSum Finset.univ (fun i _ => (hB i).1),
    ← mul_neg,← mul_add,← mul_sub,
    ← integral_neg,← integral_add (f := fun r => -(∫ y, Q (y.1,y.2+r)*q y ∂μ))
      (g := fun r => ∑ i, ∫ y, F i (y.1,y.2+r)*S i y ∂μ)
      hT.1.neg (integrable_finsetSum Finset.univ (fun i _ => (hB i).1)),
    ← integral_sub (f := fun r => -(∫ y, Q (y.1,y.2+r)*q y ∂μ)+
      ∑ i, ∫ y, F i (y.1,y.2+r)*S i y ∂μ)
      (g := fun r => ∫ y, R (y.1,y.2+r)*φ.val y ∂μ)
      (hT.1.neg.add (integrable_finsetSum Finset.univ (fun i _ => (hB i).1))) hL.1]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh.le) hVint

/-- The same averaged residual has the actual finite difference as its time
coefficient. This follows from the original coefficient's Lp and L1 data. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifference_forced_residual
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {b T h : ℝ}
    (Q : PParabolic.Space n × ℝ → ℝ) (F : Fin n → PParabolic.Space n × ℝ → ℝ)
    (R : PParabolic.Space n × ℝ → ℝ)
    (hQ : MemLp Q p.q ((volume.restrict D).prod volume))
    (hQi : Integrable Q ((volume.restrict D).prod volume))
    (hF : ∀ i, MemLp (F i) p.dual.q ((volume.restrict D).prod volume))
    (hR : MemLp R p.dual.q ((volume.restrict D).prod volume))
    (hres : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
        (∑ i, F i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-R y*φ.val y
        ∂(volume.restrict D).prod volume) ≤ 0)
    (hh : 0 < h) (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b (T-h)))
    (hφ : ∀ y, 0 ≤ φ.val y) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let Fh := fun i (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2
    let Rh := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => R (y.1,t)) y.2
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h Q y*φ.val y) μ ∧
    (∀ i, Integrable (fun y => Fh i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) μ) ∧
    Integrable (fun y => Rh y*φ.val y) μ ∧
    (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h Q y*φ.val y+
      (∑ i, Fh i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-Rh y*φ.val y ∂μ) ≤ 0 := by
  dsimp only
  obtain ⟨hT,hB,hL,hineq⟩ := Wiener.LocalEnergy.Weak.AveragedResidual.forwardAverage_forced_residual p Q F R hQ hF hR hres hh φ hφ
  obtain ⟨hD,hDeq⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.integral_forwardDifferenceQuotient_test hQ hQi hh φ
  dsimp only at hT hB hL hineq
  refine ⟨hD,hB,hL,?_⟩
  rw [integral_sub (f := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h Q y*φ.val y+
      ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)
      (g := fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => R (y.1,t)) y.2*φ.val y)
      (hD.add (integrable_finsetSum Finset.univ (fun i _ => hB i))) hL,
    integral_add (f := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h Q y*φ.val y)
      (g := fun y => ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)
      hD (integrable_finsetSum Finset.univ (fun i _ => hB i)),hDeq]
  simp_rw [neg_mul] at hineq
  rw [integral_sub (f := fun y => -(PParabolic.Analysis.Internal.movingTimeAverage h (fun t => Q (y.1,t)) y.2*
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y)+∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)
      (g := fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => R (y.1,t)) y.2*φ.val y)
      (hT.neg.add (integrable_finsetSum Finset.univ (fun i _ => hB i))) hL,
    integral_add (f := fun y => -(PParabolic.Analysis.Internal.movingTimeAverage h (fun t => Q (y.1,t)) y.2*
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y))
      (g := fun y => ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)
      hT.neg (integrable_finsetSum Finset.univ (fun i _ => hB i)),integral_neg] at hineq
  exact hineq

end Wiener.LocalEnergy.Weak.AveragedResidual
