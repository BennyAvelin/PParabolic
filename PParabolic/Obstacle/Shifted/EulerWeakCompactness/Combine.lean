/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny

@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private instance proveRN155cC11CombineGraphDualNormedAddCommGroup
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p hD

private instance proveRN155cC11CombineGraphDualNormedSpace
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p hD

private instance proveRN155cC11CombineDualTimeNormedAddCommGroup
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    NormedAddCommGroup (PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedAddCommGroup p hD T

private instance proveRN155cC11CombineDualTimeNormedSpace
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    NormedSpace ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedSpace p hD T

private instance proveRN155cC11CombineDualModule
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    Module ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedSpace p hD T).toModule

/-- Compose weak convergence on the first subsequence with the ordered
weak-star convergence on its further subsequence. -/
private theorem cData_c11_combine_subsequences
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (N : ℕ)
    (u : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (du : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (H : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uLimit : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (duLimit : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ)
    (huWeak : ∀ L : StrongDual ℝ
      (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
      Tendsto (fun k => L (u (N + ρ k))) atTop (𝓝 (L uLimit)))
    (hduWeak : ∀ L : StrongDual ℝ
      (PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
      Tendsto (fun k => L (du (N + ρ k))) atTop (𝓝 (L duLimit)))
    (hxiWeak : ∀ L : StrongDual ℝ
      (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun k => L (xi (N + ρ k))) atTop (𝓝 (L xiLimit)))
    (muLimit : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hmuNonneg : 0 ≤ muLimit) (hmuBound : muLimit ≤ H)
    (hmuWeakStar : ∀ v : Lp ℝ (1 : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      Tendsto (fun k => ∫ y, mu (N + ρ (τ k)) y * v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
        atTop (𝓝 (∫ y, muLimit y * v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) :
    ∃ uOut : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
    ∃ duOut : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
    ∃ xiOut : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    ∃ muOut : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ L : StrongDual ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
        Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L uOut))) ∧
      (∀ L : StrongDual ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
        Tendsto (fun k => L (du (σ k))) atTop (𝓝 (L duOut))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L (xi (σ k))) atTop (𝓝 (L xiOut))) ∧
      0 ≤ muOut ∧ muOut ≤ H ∧
      (∀ v : Lp ℝ (1 : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, mu (σ k) y * v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
          atTop (𝓝 (∫ y, muOut y * v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) := by
  let σ : ℕ → ℕ := fun k => N + ρ (τ k)
  have hσ : StrictMono σ := by
    intro a b hab
    exact Nat.add_lt_add_left ((hρ.comp hτ) hab) N
  refine ⟨uLimit, duLimit, xiLimit, muLimit, σ, hσ, ?_, ?_, ?_,
    hmuNonneg, hmuBound, ?_⟩
  · intro L
    have h := (huWeak L).comp hτ.tendsto_atTop
    change Tendsto (fun k => L (u (N + ρ (τ k)))) atTop
      (𝓝 (L uLimit)) at h
    exact h
  · intro L
    have h := (hduWeak L).comp hτ.tendsto_atTop
    change Tendsto (fun k => L (du (N + ρ (τ k)))) atTop
      (𝓝 (L duLimit)) at h
    exact h
  · intro L
    have h := (hxiWeak L).comp hτ.tendsto_atTop
    change Tendsto (fun k => L (xi (N + ρ (τ k)))) atTop
      (𝓝 (L xiLimit)) at h
    exact h
  · intro v
    exact hmuWeakStar v

end Wiener.Resolutivity.Obstacle
end
