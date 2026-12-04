/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Renormalized.ShiftedTests
public import PParabolic.Equation.Weak.Renormalized.DiscretePrimitive
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Renormalized
end Wiener.LocalEnergy.Weak.Renormalized


/-! The original weak source produces the actual discrete convex inequality.
Global representatives are only zero extensions of the true interior source. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Renormalized
open AveragedResidual

private theorem integral_spatial_restrict_eq_integral {n : ℕ} {D : Set (PParabolic.Space n)}
    {f : PParabolic.Space n × ℝ → ℝ} (hf : ∀ y, y.1 ∉ D → f y = 0) :
    (∫ y, f y ∂(volume.restrict D).prod volume) = ∫ y, f y := by
  rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => hf y (fun hx => hy ⟨hx,mem_univ y.2⟩))

private theorem averaged_flux_globalExtension_eq {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {a c h : ℝ} (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {x : PParabolic.Space n} (hx : x ∈ D) (t : ℝ) (i : Fin n) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.averagedSourceFlux p a c h G (x,t) i =
      PParabolic.Analysis.Internal.movingTimeAverage h
        (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension D a c (fun y => PParabolic.Equation.pFlux p (G y) i) (x,r)) t := by
  have heq : (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => PParabolic.Equation.pFlux p (G y) i) (x,r)) =
      (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension D a c (fun y => PParabolic.Equation.pFlux p (G y) i) (x,r)) := by
    funext r
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension_eq_sourceTimeExtension _ hx r).symm
  change PParabolic.Analysis.Internal.movingTimeAverage h (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c
    (fun y => PParabolic.Equation.pFlux p (G y) i) (x,r)) t = _
  rw [heq]

/-- Actual source nonlinear testing in full product Lebesgue coordinates.
The physical flux is the average of the ORIGINAL p-flux. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.local_source_global_nonlinear_residual {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T a c h m M : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hUD : closure U ⊆ D) (hba : b < a) (hac : a < c) (hcT : c < T)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, V y ∈ Icc m M)
    (hh : 0 < h) (q : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ PParabolic.spaceTimeCylinder U a (c-h)) (hq0 : ∀ y, 0 ≤ q y)
    (N : ℝ → ℝ) (hN : ContDiff ℝ 1 N) {A : ℝ} (hA : ∀ s, |deriv N s| ≤ A)
    (hN0 : ∀ s ∈ Icc m M, 0 ≤ N s) :
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a c V
    let g := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a c G
    let dg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h v) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h g)
    (∫ y, (h⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h v y-v y))*PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue q N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h v) y +
      ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h
        (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a c (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,r)) y.2 * dg y i) ≤ 0 := by
  obtain ⟨_,_,hineq⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.local_source_shifted_nonlinear_residual H U hU hcU hUD hba hac hcT
    hr hh q hq hcq hsq hq0 N hN hA hN0
  let v := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a c V
  let g := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension U a c G
  let f := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue q N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h v)
  let dg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h v) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h g)
  have hfzero {y : PParabolic.Space n × ℝ} (hy : y ∉ tsupport q) : f y = 0 := by
    simp only [f, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue, image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hdgzero {y : PParabolic.Space n × ℝ} (hy : y ∉ tsupport q) : dg y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_eq_zero q N _ _ hy
  have hsupport : ∀ y : PParabolic.Space n × ℝ, y.1 ∉ U →
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V) y*f y +
        ∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.averagedSourceFlux p a c h G y i*dg y i = 0 := by
    intro y hy
    have hyq : y ∉ tsupport q := fun hyt => hy (hsq hyt).1
    simp only [hfzero hyq, hdgzero hyq, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Wiener.LocalEnergy.Weak.Renormalized.integral_spatial_restrict_eq_integral hsupport] at hineq
  convert hineq using 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ tsupport q
  · have hx := (hsq hy).1
    have hv (t : ℝ) := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.globalExtension_eq_sourceTimeExtension (a := a) (c := c) V hx t
    change (h⁻¹*(v (y.1,y.2+h)-v y))*f y + _ =
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V) y*f y + _
    have hqeq : h⁻¹*(v (y.1,y.2+h)-v y) =
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V) y := by
      rw [show v (y.1,y.2+h) = PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V (y.1,y.2+h) from hv _,
        show v y = PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V y from hv y.2]
      rfl
    rw [hqeq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Wiener.LocalEnergy.Weak.Renormalized.averaged_flux_globalExtension_eq p G hx y.2 i]
  · change (h⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h v y-v y))*f y + ∑ i, _*dg y i = _
    simp only [hfzero hy, hdgzero hy, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]

end Wiener.LocalEnergy.Weak.Renormalized
