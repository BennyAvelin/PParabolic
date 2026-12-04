/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.BottomIdentified
import PParabolic.Equation.Evolution.PositiveDifferenceTestDensity
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

/-- The exact bottom weak supersolution inequality holds for every
nonnegative compact smooth tensor, over the actual spatial domain. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottom_barrier_tensor_weak_sign {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (a b : ℝ) (x₀ : PParabolic.Space n) (K L : ℝ) (hK : 0 ≤ K)
    (hL : (n:ℝ)*(K*(p.val/(p.val-1)))^(p.val-1) ≤ L)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ D) (hφ0 : ∀ x, 0 ≤ φ x)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo a b) (hθ0 : ∀ t, 0 ≤ θ t) :
    0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L)
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L))
      (fun z : PParabolic.Space n × ℝ => φ z.1 * θ z.2) y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume := by
  let ψ : PParabolic.Space n × ℝ → ℝ := fun y => φ y.1 * θ y.2
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := (hφ.comp contDiff_fst).mul (hθ.comp contDiff_snd)
  have hcs : HasCompactSupport ψ := (hcφ.prod hcθ).of_isClosed_subset (isClosed_tsupport _)
    (PParabolic.Equation.Internal.Evolution.tsupport_mul_tensor_subset_source φ θ)
  have hs : tsupport ψ ⊆ D ×ˢ Ioo a b :=
    (PParabolic.Equation.Internal.Evolution.tsupport_mul_tensor_subset_source φ θ).trans (Set.prod_mono hsφ hsθ)
  let test : PParabolic.Analysis.smoothTestSubmodule (Set.univ : Set (PParabolic.Space n × ℝ)) :=
    ⟨ψ,hψ,hcs,subset_univ _⟩
  have htest : ∀ y, 0 ≤ test.val y := fun y => mul_nonneg (hφ0 _) (hθ0 _)
  have H := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottom_barrier_weak_gradient_identified p x₀ a K L hK hL
  obtain ⟨_,_,G,_hG,_heq,_hweak,hH⟩ := H
  have h := hH test htest
  simp only [Measure.restrict_univ] at h
  have hzero : ∀ y, y ∉ D ×ˢ (univ : Set ℝ) →
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L)
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L)) ψ y = 0 := by
    intro y hy
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
    intro hyψ
    exact hy ⟨(hs hyψ).1,mem_univ _⟩
  have heq : (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L)
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L)) ψ y) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L)
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L)) ψ y
        ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume := by
    rw [Measure.volume_eq_prod]
    calc
      _ = ∫ y in D ×ˢ (univ : Set ℝ), PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L)
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L)) ψ y
          ∂((volume : Measure (PParabolic.Space n)).prod volume) := by
            symm
            exact setIntegral_eq_integral_of_forall_compl_eq_zero hzero
      _ = _ := by rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [← heq]
  exact h
end Wiener.Resolutivity.Dirichlet
end
