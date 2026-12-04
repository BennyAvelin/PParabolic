/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Temporal support for backward time tests. -/
module
public import PParabolic.Equation.Weak.Basic.Integrability
import Mathlib.Analysis.Calculus.FDeriv.Prod
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


/-! Genuine temporal translates of arbitrary joint compact smooth tests. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace Wiener.LocalEnergy.Weak.AveragedResidual
variable {n : ℕ}

def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeTranslate (r : ℝ) : (PParabolic.Space n × ℝ) ≃ₜ (PParabolic.Space n × ℝ) :=
  Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.addLeft (-r))

def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest (r : ℝ) (φ : PParabolic.Space n × ℝ → ℝ) : PParabolic.Space n × ℝ → ℝ :=
  φ ∘ PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeTranslate r

@[simp] theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest_apply (r : ℝ) (φ : PParabolic.Space n × ℝ → ℝ)
    (y : PParabolic.Space n × ℝ) : PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ y = φ (y.1, y.2-r) := by
  change φ (y.1, -r+y.2) = _
  rw [sub_eq_neg_add]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translatedTest_mem {D : Set (PParabolic.Space n)} {a c h r : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a (c-h))) (hr0 : 0 ≤ r) (hrh : r ≤ h) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ ∈ PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c) := by
  refine ⟨φ.property.1.comp (show ContDiff ℝ ∞ (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeTranslate r y) by
    change ContDiff ℝ ∞ (fun y : PParabolic.Space n × ℝ => (y.1, -r+y.2)); fun_prop),
    φ.property.2.1.comp_homeomorph (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeTranslate r), ?_⟩
  change tsupport (φ.val ∘ PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeTranslate r) ⊆ _
  rw [tsupport_comp_eq_preimage]
  intro y hy
  have ht := φ.property.2.2 hy
  refine ⟨ht.1, ?_, ?_⟩ <;> change _ at ht
  · have hl : a < -r+y.2 := ht.2.1
    linarith only [hl, hr0]
  · have hu : -r+y.2 < c-h := ht.2.2
    linarith only [hu, hrh]

private theorem fderiv_translateTest (r : ℝ) {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (y : PParabolic.Space n × ℝ) :
    fderiv ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ) y = fderiv ℝ φ (y.1, y.2-r) := by
  have ht : HasFDerivAt (fun y : PParabolic.Space n × ℝ => (y.1, y.2-r))
      (ContinuousLinearMap.id ℝ (PParabolic.Space n × ℝ)) y := by
    simpa only [Prod.sub_def, sub_zero, id_eq] using
      (hasFDerivAt_id (𝕜 := ℝ) y).sub_const ((0 : PParabolic.Space n), r)
  have hf := ((hφ.differentiable (by simp)) (y.1,y.2-r)).hasFDerivAt.comp y ht
  rw [show PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ = (fun y => φ (y.1,y.2-r)) from funext (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest_apply r φ)]
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hf.fderiv

@[simp] theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.testTimeDerivative_translateTest (r : ℝ) {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ) y = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y.1,y.2-r) := by
  unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
  rw [Wiener.LocalEnergy.Weak.AveragedResidual.fderiv_translateTest r hφ]

@[simp] theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.testSpatialGradient_translateTest (r : ℝ) {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ) y = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (y.1,y.2-r) := by
  unfold PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
  rw [Wiener.LocalEnergy.Weak.AveragedResidual.fderiv_translateTest r hφ]

/-- Assuming `H` is a local weak subsolution, translating a nonnegative smooth
test by `r ∈ [0,h]` gives the stated integrable weak residual with nonpositive
integral. The argument permits jumps in the original subsolution. -/
private theorem translated_source_inequality {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {a c h : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a c V G) (hD : IsOpen D) (hac : a<c)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a (c-h))) (hφ : ∀ y, 0≤φ.val y)
    {r : ℝ} (hr0 : 0≤r) (hrh : r≤h) :
    Integrable (fun y => -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y.1,y.2-r) +
      inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (y.1,y.2-r)))
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) ∧
    (∫ y, -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y.1,y.2-r) +
      inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (y.1,y.2-r))
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) ≤ 0 := by
  let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c) :=
    ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translatedTest_mem φ hr0 hrh⟩
  have hψ : ∀ y, 0≤ψ.val y := fun y => by
    change 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ.val y
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest_apply]
    exact hφ (y.1,y.2-r)
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G ψ = fun y =>
      -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y.1,y.2-r) +
      inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (y.1,y.2-r)) := by
    funext y
    exact congrArg₂ (fun u v => -V y*u + inner ℝ (PParabolic.Equation.pFlux p (G y)) v)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.testTimeDerivative_translateTest r φ.property.1 y)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.testSpatialGradient_translateTest r φ.property.1 y)
  exact ⟨heq ▸ H.toHasLocalEnergy.integrable_weakIntegrand hD hac ψ,
    heq ▸ H.inequality ψ hψ⟩
end Wiener.LocalEnergy.Weak.AveragedResidual
