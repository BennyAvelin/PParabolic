/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Euler.Equation
import PParabolic.Equation.Weak.Testing.TestDerivatives
public import PParabolic.Equation.Weak.Testing.SpatialFluxTransport
import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualProfileSource

/-! The classical residual and support properties of smooth p-fluxes. -/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff Topology

namespace PParabolic.Equation

/-- The classical parabolic residual of a smooth profile, with the time
derivative minus the spatial divergence of its p-flux. -/
def classicalResidual {n : ℕ} (p : PParabolic.Exponent)
    (v : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v z -
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence
      (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v y)) z

/-- For `p > 2`, the p-flux of a smooth joint spatial gradient is C¹. -/
theorem contDiff_pFlux_comp_testSpatialGradient {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    {v : PParabolic.Space n × ℝ → ℝ} (hv : ContDiff ℝ (∞ : ℕ∞ω) v) :
    ContDiff ℝ 1 (fun z => PParabolic.Equation.pFlux p
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v z)) := by
  change ContDiff ℝ 1
    (PParabolic.Equation.pFlux p ∘ PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v)
  exact (PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source p hp).comp
    (PParabolic.Equation.LocalEnergy.Weak.contDiff_testSpatialGradient hv)

/-- The p-flux of the spatial gradient has compact support whenever the
profile has compact support. -/
theorem hasCompactSupport_pFlux_comp_testSpatialGradient {n : ℕ}
    (p : PParabolic.Exponent) {v : PParabolic.Space n × ℝ → ℝ}
    (hv : HasCompactSupport v) :
    HasCompactSupport (fun z => PParabolic.Equation.pFlux p
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v z)) := by
  apply HasCompactSupport.intro hv.isCompact
  intro z hz
  have hgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v z = 0 := by
    apply PiLp.ext
    intro i
    change fderiv ℝ v z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = 0
    exact image_eq_zero_of_notMem_tsupport
      (f := fun y => fderiv ℝ v y (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
      (fun h => hz ((tsupport_fderiv_apply_subset ℝ
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) h))
  simp [hgrad, PParabolic.Equation.Internal.pFlux_zero]

/-- The classical residual of a smooth profile is continuous for `p > 2`. -/
theorem continuous_classicalResidual {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) {v : PParabolic.Space n × ℝ → ℝ}
    (hv : ContDiff ℝ (∞ : ℕ∞ω) v) :
    Continuous (classicalResidual p v) := by
  change Continuous (fun z =>
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v z -
      PParabolic.Equation.Internal.spaceTimeSpatialDivergence
        (fun y => PParabolic.Equation.pFlux p
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v y)) z)
  exact ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const).sub
    (PParabolic.Equation.Internal.continuous_spaceTimeSpatialDivergence
      (contDiff_pFlux_comp_testSpatialGradient p hp hv))

/-- The p-flux of the spatial gradient vanishes outside the topological
support of the profile. -/
theorem pFlux_testSpatialGradient_eq_zero_of_notMem_tsupport {n : ℕ}
    (p : PParabolic.Exponent) {v : PParabolic.Space n × ℝ → ℝ}
    (z : PParabolic.Space n × ℝ) (hz : z ∉ tsupport v) :
    PParabolic.Equation.pFlux p
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v z) = 0 := by
  have hgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v z = 0 := by
    apply PiLp.ext
    intro i
    change fderiv ℝ v z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = 0
    exact image_eq_zero_of_notMem_tsupport
      (f := fun y => fderiv ℝ v y (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
      (fun h => hz ((tsupport_fderiv_apply_subset ℝ
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) h))
  simp [hgrad, PParabolic.Equation.Internal.pFlux_zero]

/-- The spatial divergence of the p-flux of the spatial gradient vanishes
outside the topological support of the profile. -/
theorem spaceTimeSpatialDivergence_pFlux_eq_zero_of_notMem_tsupport {n : ℕ}
    (p : PParabolic.Exponent) {v : PParabolic.Space n × ℝ → ℝ}
    (z : PParabolic.Space n × ℝ) (hz : z ∉ tsupport v) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence
      (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v y)) z = 0 := by
  have hsupport :
      Function.support (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v y)) ⊆ tsupport v := by
    intro y hy
    by_contra hny
    have hzero := pFlux_testSpatialGradient_eq_zero_of_notMem_tsupport p (v := v) y hny
    exact (Function.mem_support.mp hy) hzero
  have hcoord (i : Fin n) :
      tsupport (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v y) i) ⊆ tsupport v := by
    apply closure_minimal
    · intro y hy
      have hmem : y ∈ Function.support (fun w => PParabolic.Equation.pFlux p
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v w)) := by
        rw [Function.mem_support]
        intro hzero
        have hi0 : PParabolic.Equation.pFlux p
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v y) i = 0 := by
          simpa only [PiLp.zero_apply] using congrArg (fun F : PParabolic.HilbertVec n => F i) hzero
        exact (Function.mem_support.mp hy) hi0
      exact hsupport hmem
    · exact isClosed_tsupport (f := v)
  unfold PParabolic.Equation.Internal.spaceTimeSpatialDivergence
  apply Finset.sum_eq_zero
  intro i hi
  have hnot : z ∉ tsupport (fun y => PParabolic.Equation.pFlux p
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v y) i) :=
    fun h => hz (hcoord i h)
  exact image_eq_zero_of_notMem_tsupport
    (f := fun y => fderiv ℝ (fun w => PParabolic.Equation.pFlux p
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v w) i) y
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
    (fun h => hnot ((tsupport_fderiv_apply_subset ℝ
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) h))

/-- The classical residual vanishes outside the topological support of the
profile. -/
theorem classicalResidual_eq_zero_of_notMem_tsupport {n : ℕ}
    (p : PParabolic.Exponent) {v : PParabolic.Space n × ℝ → ℝ}
    (z : PParabolic.Space n × ℝ) (hz : z ∉ tsupport v) :
    classicalResidual p v z = 0 := by
  have hdt := image_eq_zero_of_notMem_tsupport
    (f := fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v y)
    (fun h => hz ((tsupport_fderiv_apply_subset ℝ (0, 1)) h))
  rw [classicalResidual, hdt,
    spaceTimeSpatialDivergence_pFlux_eq_zero_of_notMem_tsupport p (v := v) z hz, sub_self]

end PParabolic.Equation
