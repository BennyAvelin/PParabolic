/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Equation.Weak.RawOpen
import PParabolic.Equation.Weak.Renormalized.Distribution
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The distributional integral of the actual zero extension is the integral of
its strictly masked gradient and positive part on the original cylinder. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.zeroExtension_weak_integral {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (k : ℝ)
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q)
    (hQtime : Q ⊆ univ ×ˢ Ioo a b) (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
    let E := PParabolic.spaceTimeCylinder D a b
    let v : PParabolic.Space n × ℝ → ℝ := fun z => D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1
    let Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => D.indicator (fun x =>
      if k < uraw (x,z.2) then G (x,z.2) else 0) z.1
    (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ y) =
      ∫ y in E, -max (uraw y-k) 0 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        (if k < uraw y then inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) else 0) := by
  classical
  let E := PParabolic.spaceTimeCylinder D a b
  let v : PParabolic.Space n × ℝ → ℝ := fun z => D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1
  let Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => D.indicator (fun x =>
    if k < uraw (x,z.2) then G (x,z.2) else 0) z.1
  let f : PParabolic.Space n × ℝ → ℝ := fun y => -max (uraw y-k) 0 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
    (if k < uraw y then inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) else 0)
  have hEq : ∀ y ∈ Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ y = E.indicator f y := by
    intro y hy
    by_cases hd : y.1 ∈ D
    · have he : y ∈ E := ⟨hd,(hQtime hy).2⟩
      simp only [indicator_of_mem he, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, v, Gv, indicator_of_mem hd, f]
      split_ifs <;> simp only [PParabolic.Equation.Internal.pFlux_zero,inner_zero_left]
    · have he : y ∉ E := fun h => hd h.1
      simp only [indicator_of_notMem he, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, v, Gv, indicator_of_notMem hd,
        PParabolic.Equation.Internal.pFlux_zero, inner_zero_left, neg_zero, zero_mul, add_zero]
  have hf0 : ∀ y ∉ Q, f y = 0 := by
    intro y hy
    have hs : y ∉ tsupport φ.val := fun h => hy (φ.property.2.2 h)
    have ht : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y = 0 := by
      rw [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, fderiv_of_notMem_tsupport ℝ hs, zero_apply]
    have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y = 0 := by
      apply PiLp.ext
      intro i
      simp only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, fderiv_of_notMem_tsupport ℝ hs, zero_apply, PiLp.zero_apply]
    simp only [f, ht, hg, mul_zero, inner_zero_right, ite_self, add_zero]
  calc
    (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ y) = ∫ y in Q, E.indicator f y :=
      setIntegral_congr_fun hQ.measurableSet hEq
    _ = ∫ y in Q ∩ E, f y := by
      rw [integral_indicator (show MeasurableSet E from hD.measurableSet.prod measurableSet_Ioo),
        Measure.restrict_restrict (show MeasurableSet E from hD.measurableSet.prod measurableSet_Ioo), inter_comm]
    _ = ∫ y in E, f y := by
      symm
      rw [← Measure.restrict_restrict hQ.measurableSet]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict E) (fun y hy => hf0 y hy)).symm
end Wiener.Resolutivity.Dirichlet
