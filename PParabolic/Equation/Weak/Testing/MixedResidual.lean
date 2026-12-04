/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Density.Nonnegative
public import PParabolic.Equation.Weak.AveragedResidual.VectorResidual
public import PParabolic.Equation.Operator.FluxLpContinuity
import PParabolic.Equation.Weak.Renormalized.MixedResidual
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Mixed-norm residual identities follow by approximation with compact
nonnegative tests. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Testing

private theorem inner_eq_sum_mul {n : ℕ} (v w : PParabolic.HilbertVec n) :
    inner ℝ v w = ∑ i, v i * w i := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- A compact nonnegative spatial weak pair is admissible for a mixed
value-L2 / gradient-Lp residual. Approximation is produced, not assumed. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.mixed_residual_of_spatial_distribution
    {n : ℕ} (p : PParabolic.Exponent) {U : Set (PParabolic.Space n)} {a c : ℝ}
    (hU : IsOpen U) {Q : PParabolic.Space n × ℝ → ℝ}
    {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hQ : MemLp Q 2 ((volume.restrict U).prod volume))
    (hF : MemLp F p.dual.q ((volume.restrict U).prod volume))
    (hres : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder U a c), (∀ y, 0 ≤ φ.val y) →
      (∫ y, Q y * φ.val y + inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)
        ∂(volume.restrict U).prod volume) ≤ 0)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKΩ : K ⊆ PParabolic.spaceTimeCylinder U a c)
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsupp : Function.support f ⊆ K) (hf : MemLp f 2 volume)
    (hg : MemLp g p.q volume) (hf0 : ∀ᵐ y ∂volume, 0 ≤ f y)
    (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) :
    Integrable (fun y => Q y * f y) ((volume.restrict U).prod volume) ∧
    Integrable (fun y => inner ℝ (F y) (g y)) ((volume.restrict U).prod volume) ∧
    (∫ y, Q y * f y + inner ℝ (F y) (g y)
      ∂(volume.restrict U).prod volume) ≤ 0 := by
  obtain ⟨hQf, hFg, hnonpos⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.mixed_residual_nonpos p hU
    K hK hKΩ f g hsupp hf hg hf0 hweak Q (fun i y => F y i) hQ
    (fun i => hF.eval_piLp i)
    (fun φ hφ => by simpa only [Wiener.LocalEnergy.Weak.Testing.inner_eq_sum_mul] using hres φ hφ)
  refine ⟨hQf, ?_, ?_⟩
  · exact (integrable_finsetSum Finset.univ (fun i _ => hFg i)).congr
      (Eventually.of_forall fun y => (Wiener.LocalEnergy.Weak.Testing.inner_eq_sum_mul (F y) (g y)).symm)
  · simpa only [Wiener.LocalEnergy.Weak.Testing.inner_eq_sum_mul] using hnonpos

/-- The actual bounded local weak source internally supplies every residual
coefficient and the smooth-test inequality before mixed-norm density is used.
The remaining f,g premises are the genuine admissibility contract, rather than
a supplied nonlinear identity or supplied approximation sequence. -/
private theorem local_source_test_of_spatial_distribution
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T a c h : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hUD : closure U ⊆ D) (hba : b<a) (hac : a<c) (hcT : c<T) (hh : 0<h)
    (B : ℝ) (hB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, ‖V y‖ ≤ B)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKΩ : K ⊆ PParabolic.spaceTimeCylinder U a (c-h))
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsupp : Function.support f ⊆ K) (hf : MemLp f 2 volume)
    (hg : MemLp g p.q volume) (hf0 : ∀ᵐ y ∂volume, 0 ≤ f y)
    (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) :
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V)
    let F := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.averagedSourceFlux p a c h G
    Integrable (fun y => Q y * f y) ((volume.restrict U).prod volume) ∧
    Integrable (fun y => inner ℝ (F y) (g y)) ((volume.restrict U).prod volume) ∧
    (∫ y, Q y * f y + inner ℝ (F y) (g y)
      ∂(volume.restrict U).prod volume) ≤ 0 := by
  obtain ⟨hQ, hF, hres⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.local_source_vector_residual
    H U hU hcU hUD hba hac hcT hh B hB
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.mixed_residual_of_spatial_distribution p hU hQ hF
    (fun φ hφ => (hres φ hφ).2) K hK hKΩ f g hsupp hf hg hf0 hweak

end Wiener.LocalEnergy.Weak.Testing
