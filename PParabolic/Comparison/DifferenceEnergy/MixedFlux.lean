/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Testing.MixedResidual
public import PParabolic.Equation.Weak.AveragedResidual.Source
public import PParabolic.Equation.Weak.Testing.ScalarPrimitive
public import Mathlib.MeasureTheory.Function.L2Space
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.AveragedResidual
variable {n : ℕ}
private theorem mixed_flux_forwardAverage_inequality {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c h : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hV : MemLp V p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hres : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c), (∀ y, 0 ≤ ψ.val y) →
      (∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) ≤ 0)
    (hh : 0<h)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a (c-h))) (hφ : ∀ y, 0≤φ.val y) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V
    let f := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => F y i)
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
  let f := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => F y i)
  let q := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
  let Q := fun i : Fin n => fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i
  have hv : MemLp v p.q μ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV
  have hf : ∀ i, MemLp (f i) p.dual.q μ := fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hF.eval_piLp i)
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
    have ht0 : (∫ y, (fun y => -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y + inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y)) y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) ≤ 0 :=
      hres ψ (fun y => by
        change 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ.val y
        rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest_apply]
        exact hφ _)
    have hti : Integrable (fun y => v y*q (y.1,y.2-r)) μ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integrable μx p p.dual p.holder_conjugate.symm r v q hv hq
    have hsi : ∀ i, Integrable (fun y => f i y*Q i (y.1,y.2-r)) μ := fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integrable μx p.dual p p.holder_conjugate r (f i) (Q i) (hf i) (hQ i)
    have heq : R r = ∫ y, (fun y => -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y + inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y)) y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c := by
      dsimp only [R]
      have hs (i : Fin n) : (∫ y, f i (y.1,y.2+r)*Q i y ∂μ) =
          ∫ y, f i y*Q i (y.1,y.2-r) ∂μ :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integral_eq μx p.dual p p.holder_conjugate r
          (f i) (Q i) (hf i) (hQ i)
      simp_rw [hs]
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integral_eq μx p p.dual p.holder_conjugate.symm r v q hv hq]
      rw [← integral_finsetSum Finset.univ (fun i _ => hsi i), ← integral_sub
        (integrable_finsetSum Finset.univ (fun i _ => hsi i)) hti]
      rw [show (∫ y, (fun y => -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y + inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y)) y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) =
        ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c ((fun y => -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y + inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y))) y ∂μ by
          simpa only [mul_one, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, μ, μx] using PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_pairing_eq (μ := μx)
            ((fun y => -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y + inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y))) (fun _ => 1)]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y.2 ∈ Ioo a c
      · simp only [v, f, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, mem_prod, mem_univ, true_and, hy,
          indicator_of_mem]
        change _ = -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ) y +
          inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ) y)
        rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.testTimeDerivative_translateTest r φ.property.1,
          PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.testSpatialGradient_translateTest r φ.property.1, PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]
        dsimp only [Q, q]
        simp_rw [mul_comm (F y _)]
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

theorem _root_.PParabolic.Comparison.Internal.LocalEnergy.Weak.AveragedResidual.integral_mixed_forwardDifferenceQuotient_test {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c h : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    (hv : MemLp v p.q ((volume.restrict D).prod volume))
    (hv2 : MemLp v 2 ((volume.restrict D).prod volume)) (hh : 0<h)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c)) :
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ.val y)
      ((volume.restrict D).prod volume) ∧
    (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ.val y ∂(volume.restrict D).prod volume) =
      -(∫ y, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y
        ∂(volume.restrict D).prod volume) := by
  have hq := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient hv h
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hphi : MemLp φ.val p.dual.q ((volume.restrict D).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) D]
    exact (φ.property.1.continuous.memLp_of_hasCompactSupport (μ := volume.prod volume)
      φ.property.2.1).restrict _
  have hqi := hq.integrable_mul hphi
  change Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ.val y) _ at hqi
  have htest : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) p.dual.q ((volume.restrict D).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) D]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q
      (volume.prod volume)).restrict _
  have havg := (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardAverage_pairing_fubini (volume.restrict D) p p.dual
    p.holder_conjugate.symm h v (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) hv htest).2.1
  refine ⟨hqi, ?_⟩
  rw [integral_prod _ hqi, integral_prod _ havg, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hv2.integrable_sq.prod_right_ae,hv2.aestronglyMeasurable.prodMk_left] with x hx hxm
  have hx2 : MemLp (fun t => v (x,t)) 2 volume :=
    (memLp_two_iff_integrable_sq hxm).mpr hx
  have hs : tsupport (fun t => φ.val (x,t)) ⊆ Ioo a c := by
    have hsubset : tsupport (fun t => φ.val (x,t)) ⊆
        (fun t => (x,t)) ⁻¹' tsupport φ.val := by
      apply closure_minimal _ (isClosed_closure.preimage (continuous_const.prodMk continuous_id))
      intro t ht
      exact subset_tsupport φ.val ht
    exact fun t ht => (φ.property.2.2 (hsubset ht)).2
  have hφx : ContDiff ℝ ∞ (fun t => φ.val (x,t)) :=
    φ.property.1.comp (contDiff_const.prodMk contDiff_id)
  have heq := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.integral_differenceQuotient_mul (hx2.locallyIntegrable (by norm_num)) hh hφx hs
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient,
    PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section φ.property.1 x] using heq


/-- Arbitrary-domain mixed flux gives the actual finite-difference residual on smooth tests. -/
private theorem mixed_flux_forwardDifferenceQuotient_inequality {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c h : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hV : MemLp V p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hV2 : MemLp V 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hres : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c), (∀ y, 0 ≤ ψ.val y) →
      (∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) ≤ 0)
    (hh : 0<h) (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a (c-h))) (hφ : ∀ y, 0≤φ.val y) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V
    let f := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => F y i)
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ.val y) μ ∧
    (∀ i, Integrable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f i (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) μ) ∧
    (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ.val y +
      ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f i (y.1,t)) y.2 *
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i ∂μ) ≤ 0 := by
  have hv := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV
  have hv2 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV2
  obtain ⟨hti,hsi,hineq⟩ := mixed_flux_forwardAverage_inequality hV hF hres hh φ hφ
  obtain ⟨hqi,heq⟩ := PParabolic.Comparison.Internal.LocalEnergy.Weak.AveragedResidual.integral_mixed_forwardDifferenceQuotient_test hv hv2 hh φ
  refine ⟨hqi,hsi,?_⟩
  rw [integral_add hqi (integrable_finsetSum Finset.univ (fun i _ => hsi i)),heq]
  rw [integral_sub (integrable_finsetSum Finset.univ (fun i _ => hsi i)) hti] at hineq
  linarith only [hineq]

/-- Original mixed flux and product L2 produce the actual averaged vector residual. -/
theorem _root_.PParabolic.Comparison.Internal.LocalEnergy.Weak.AveragedResidual.mixed_flux_averaged_residual {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c h : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hV : MemLp V p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hV2 : MemLp V 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hres : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c), (∀ y, 0 ≤ ψ.val y) →
      (∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) ≤ 0)
    (hh : 0<h) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V)
    let A := fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => F z i) (y.1,t)) y.2
    MemLp Q 2 μ ∧ MemLp A p.dual.q μ ∧
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a (c-h)), (∀ y, 0 ≤ φ.val y) →
      (∫ y, Q y * φ.val y + inner ℝ (A y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) ∂μ) ≤ 0 := by
  dsimp only
  refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV2) h,
    MemLp.of_eval_piLp (fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage _ p.dual
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hF.eval_piLp i)) hh),?_⟩
  intro φ hφ
  have heq (y : PParabolic.Space n × ℝ) :
      inner ℝ (PParabolic.HilbertVec.ofVec (fun i => PParabolic.Analysis.Internal.movingTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => F z i) (y.1,t)) y.2))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) =
      ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => F z i) (y.1,t)) y.2 *
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply,conj_trivial]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  simp_rw [heq]
  exact (Wiener.LocalEnergy.Weak.AveragedResidual.mixed_flux_forwardDifferenceQuotient_inequality hV hV2 hF hres hh φ hφ).2.2

/-- Mixed density consumes the produced raw residual; the flux is completely arbitrary. -/
private theorem mixed_flux_averaged_compact_test {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c h : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hV : MemLp V p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hV2 : MemLp V 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c))
    (hres : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c), (∀ y, 0 ≤ ψ.val y) →
      (∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y +
        inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) ≤ 0)
    (hh : 0<h)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKΩ : K ⊆ PParabolic.spaceTimeCylinder D a (c-h))
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsupp : Function.support f ⊆ K) (hf : MemLp f 2 volume)
    (hg : MemLp g p.q volume) (hf0 : ∀ᵐ y ∂volume, 0 ≤ f y)
    (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V)
    let A := fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => F z i) (y.1,t)) y.2
    Integrable (fun y => Q y*f y) μ ∧
      Integrable (fun y => inner ℝ (A y) (g y)) μ ∧
      (∫ y, Q y*f y + inner ℝ (A y) (g y) ∂μ) ≤ 0 := by
  obtain ⟨hQ,hA,hR⟩ := PParabolic.Comparison.Internal.LocalEnergy.Weak.AveragedResidual.mixed_flux_averaged_residual hV hV2 hF hres hh
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.mixed_residual_of_spatial_distribution p hD hQ hA hR
    K hK hKΩ f g hsupp hf hg hf0 hweak
end Wiener.LocalEnergy.Weak.AveragedResidual
