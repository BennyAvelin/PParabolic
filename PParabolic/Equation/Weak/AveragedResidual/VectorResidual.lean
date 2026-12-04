/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.Quotient
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


/-! Hilbert-vector interface for the actual mixed-norm forward source residual. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.AveragedResidual
variable {n : ℕ}

/-- The actual forward average of each physical nonlinear flux coordinate,
assembled into the original Hilbert-vector carrier. -/
def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.averagedSourceFlux (p : PParabolic.Exponent) (a c h : ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage h
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2

@[simp] theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.averagedSourceFlux_apply (p : PParabolic.Exponent) (a c h : ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (y : PParabolic.Space n × ℝ) (i : Fin n) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.averagedSourceFlux p a c h G y i = PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2 := rfl

/-- Original bounded weak source data produce the mixed L2 / Lp' coefficient
classes and their actual residual inequality on every nonnegative joint smooth
compact interior test. This is directly ready for spatial mixed-norm density. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.local_source_vector_residual {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b T a c h : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hUD : closure U ⊆ D) (hba : b<a) (hac : a<c) (hcT : c<T) (hh : 0<h)
    (B : ℝ) (hB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, ‖V y‖≤B) :
    let μ := (volume.restrict U).prod (volume : Measure ℝ)
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V)
    let F := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.averagedSourceFlux p a c h G
    MemLp Q 2 μ ∧ MemLp F p.dual.q μ ∧
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder U a (c-h)), (∀ y, 0≤φ.val y) →
      Integrable (fun y => Q y * φ.val y + inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)) μ ∧
      (∫ y, Q y * φ.val y + inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) ∂μ) ≤ 0 := by
  obtain ⟨hQ, hF⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.local_source_residual_memberships H U hU hcU hUD hba hac hcT hh B hB
  refine ⟨hQ, MemLp.of_eval_piLp hF, ?_⟩
  intro φ hφ
  obtain ⟨hti, hsi, hineq⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.local_source_forwardDifferenceQuotient_inequality H U hU hcU hUD hba hac hcT hh φ hφ
  have heq (y : PParabolic.Space n × ℝ) :
      inner ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.averagedSourceFlux p a c h G y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) =
        ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h
          (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2 *
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  simp_rw [heq]
  exact ⟨hti.add (integrable_finsetSum Finset.univ (fun i _ => hsi i)), hineq⟩

end Wiener.LocalEnergy.Weak.AveragedResidual
