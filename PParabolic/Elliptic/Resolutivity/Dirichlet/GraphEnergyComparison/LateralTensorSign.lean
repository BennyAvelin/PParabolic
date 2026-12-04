/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.LateralIdentified
import PParabolic.Equation.Evolution.PositiveDifferenceTestDensity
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

/-- A lateral weak supersolution has the nonnegative tensor inequality with
its actual smooth spatial gradient. -/
theorem _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateral_barrier_tensor_weak_sign {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ)
    (B : PParabolic.Space n → ℝ) (hB : ContDiff ℝ (⊤ : ℕ∞) B) (c ε A L t₀ : ℝ)
    (hu : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b)
      (fun y => c+ε+A*B y.1+L*|y.2-t₀|))
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ D) (hφ0 : ∀ x, 0 ≤ φ x)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo a b) (hθ0 : ∀ t, 0 ≤ θ t) :
    0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
      (fun y => c+ε+A*B y.1+L*|y.2-t₀|)
      (fun y => A • PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ B y.1 (PParabolic.FunctionSpaces.Internal.basisVec i)))
      (fun z : PParabolic.Space n × ℝ => φ z.1 * θ z.2) y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume := by
  let Ω := D ×ˢ Ioo a b
  let ψ : PParabolic.Space n × ℝ → ℝ := fun y => φ y.1 * θ y.2
  let u : PParabolic.Space n × ℝ → ℝ := fun y => c+ε+A*B y.1+L*|y.2-t₀|
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => A • PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ B y.1 (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := (hφ.comp contDiff_fst).mul (hθ.comp contDiff_snd)
  have hcs : HasCompactSupport ψ := (hcφ.prod hcθ).of_isClosed_subset (isClosed_tsupport _)
    (PParabolic.Equation.Internal.Evolution.tsupport_mul_tensor_subset_source φ θ)
  have hs : tsupport ψ ⊆ Ω :=
    (PParabolic.Equation.Internal.Evolution.tsupport_mul_tensor_subset_source φ θ).trans (Set.prod_mono hsφ hsθ)
  let test : PParabolic.Analysis.smoothTestSubmodule Ω := ⟨ψ,hψ,hcs,hs⟩
  have htest : ∀ y, 0 ≤ test.val y := fun y => mul_nonneg (hφ0 _) (hθ0 _)
  have hU : IsOpen Ω := hD.prod isOpen_Ioo
  obtain ⟨_hcoh,G,_hG,_heq,_hweak,hH⟩ :=
    PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateral_barrier_weak_gradient_identified p hU B hB c ε A L t₀ hu
  have h := hH test htest
  have hzero : ∀ y, y ∉ (univ : Set (PParabolic.Space n)) ×ˢ Ioo a b →
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H ψ y = 0 := by
    intro y hy
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
    intro hyψ
    exact hy ⟨mem_univ _,(hs hyψ).2⟩
  have heq : (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H ψ y) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H ψ y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume := by
    change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H ψ y ∂volume.restrict (D ×ˢ Ioo a b)) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    calc
      _ = ∫ y in (univ : Set (PParabolic.Space n)) ×ˢ Ioo a b,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H ψ y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume := by
            rw [← Measure.prod_restrict, Measure.restrict_univ]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hzero
  rw [heq] at h
  exact h
end Wiener.Resolutivity.Dirichlet
end
