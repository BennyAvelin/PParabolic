/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- A smooth entropy slope annihilating the negative axis agrees with its
composition with the positive part. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_positive_part {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (s : ℝ) :
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (max s 0) = PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ s := by
  by_cases hs : 0 ≤ s
  · rw [max_eq_left hs]
  · have hz := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).2.2.1
    rw [max_eq_right (le_of_not_ge hs), hz 0 le_rfl, hz s (le_of_not_ge hs)]

/-- Every source positive-part slice yields a smooth entropy slice with the
same cutoff, source value, source gradient, and supported approximants. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.smooth_entropy_source_positive_slice {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (q : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (s : PParabolic.Space n → ℝ) (G : PParabolic.Space n → Fin n → ℝ)
    (hq : q.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => max (s x) 0)
    (hgrad : ∀ i : Fin n, (fun x => q.grad x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => if 0 < s x then G x i else 0)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (w.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (s x)) ∧
      (∀ i : Fin n, (fun x => w.grad x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ x * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (s x) *
          (if 0 < s x then G x i else 0)) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (s x) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∧
      (∀ m, tsupport (w.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => w.approx m x - w.toFun x)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (w.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - w.grad x i)
          p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
  obtain ⟨w, hw, hwg, hws, _, _⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_smooth_entropy_test p q φ hφ hcφ hε hδ
  refine ⟨w, ?_, ?_, hws, w.tendsto_approx, w.tendsto_approx_grad⟩
  · filter_upwards [hq] with x hx
    rw [hw]
    dsimp only
    rw [hx, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_positive_part hε hδ]
  · intro i
    filter_upwards [hq, hgrad i] with x hx hg
    rw [hwg]
    dsimp only
    rw [hx, hg, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_positive_part hε hδ]
    by_cases hs : 0 < s x
    · simp [max_eq_left hs.le, hs]
    · simp [hs]

end Wiener.Resolutivity.Dirichlet
end
