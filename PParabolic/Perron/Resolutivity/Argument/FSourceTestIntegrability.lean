/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.ShiftedMinty
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Each term of the shifted source equation is genuinely integrable. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.source_test_integrability {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    Integrable (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z +
      inner ℝ (PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (a z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun z => q.val z * φ z) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u φ) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let sourceTestFinite : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    have h := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
    exact ⟨by simpa only [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] using h.measure_univ_lt_top⟩
  let sourceTestHolder : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hφ hcφ p.dual.q
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  have hg := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hφ hcφ p.q
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  have hflux := PParabolic.Equation.Internal.Replacement.memLp_shiftedFlux p (Lp.memLp a)
    (Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u))
  have htime := (Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u)).neg.integrable_mul ht
  have hspace := PParabolic.Analysis.Internal.integrable_dual_inner p hflux hg
  have hmain : Integrable (fun z => -PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z +
      inner ℝ (PParabolic.Equation.pFlux p (a z + PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u z) - PParabolic.Equation.pFlux p (a z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    htime.add hspace
  have hqtop : MemLp (q.val : PParabolic.Space n × ℝ → ℝ) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (Lp.memLp q.val).mono_measure (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d).ge
  have hq : MemLp (q.val : PParabolic.Space n × ℝ → ℝ) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    hqtop.mono_exponent le_top
  have htest : MemLp φ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    hφ.continuous.memLp_of_hasCompactSupport hcφ
  let sourceTestDualHolder : ENNReal.HolderConjugate p.dual.q p.q :=
    p.holder_conjugate.symm
  have hforce := hq.integrable_mul htest
  exact ⟨hmain, hforce, hmain.sub hforce⟩

/-- The complete source integrand vanishes outside the same test support. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand_zero_off_support {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (φ : PParabolic.Space n × ℝ → ℝ) {z : PParabolic.Space n × ℝ}
    (hz : z ∉ tsupport φ) : PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u φ z = 0 := by
  have hd := fderiv_of_notMem_tsupport ℝ hz
  have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z = 0 := by
    apply PiLp.ext
    intro i
    simp only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, hd, zero_apply,
      PParabolic.HilbertVec.ofVec, PiLp.toLp_apply, PiLp.zero_apply]
  simp only [PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hd,
    zero_apply, mul_zero, hg, inner_zero_right, add_zero,
    image_eq_zero_of_notMem_tsupport hz, sub_zero]
end Wiener.Resolutivity.Argument
end
