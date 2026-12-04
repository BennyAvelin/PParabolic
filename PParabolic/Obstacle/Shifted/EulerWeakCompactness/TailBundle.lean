/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.BoundedBundle
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private instance proveRN155cTailDualTimeNormedAddCommGroup
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    NormedAddCommGroup (PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedAddCommGroup p hD T

private instance proveRN155cTailDualTimeNormedSpace
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    NormedSpace ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedSpace p hD T

private instance proveRN155cTailDualTimeModule
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    Module ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedSpace p hD T).toModule

/-- Apply joint compactness on a bounded tail and return the corresponding
subsequence of the original sequence. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_c11_bounded_tail_subsequence
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (du : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (H : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hμfinite : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (N : ℕ) (C : ℝ)
    (hBound : ∀ k, ‖u (N + k)‖ ≤ C ∧ ‖du (N + k)‖ ≤ C ∧
      ‖xi (N + k)‖ ≤ C ∧ ‖mu (N + k)‖ ≤ C)
    (hReactionOrder : ∀ k, 0 ≤ mu (N + k) ∧ mu (N + k) ≤ H) :
    ∃ uLimit : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
    ∃ duLimit : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
    ∃ xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    ∃ muLimit : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d), ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      (∀ L : StrongDual ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
        Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L uLimit))) ∧
      (∀ L : StrongDual ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
        Tendsto (fun k => L (du (σ k))) atTop (𝓝 (L duLimit))) ∧
      (∀ L : StrongDual ℝ
        (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L (xi (σ k))) atTop (𝓝 (L xiLimit))) ∧
      0 ≤ muLimit ∧ muLimit ≤ H ∧
      (∀ v : Lp ℝ (1 : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, mu (σ k) y * v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
          atTop (𝓝 (∫ y, muLimit y * v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) := by
  let uTail : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T :=
    fun k => u (N + k)
  let duTail : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T :=
    fun k => du (N + k)
  let xiTail : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    fun k => xi (N + k)
  let muTail : ℕ → Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    fun k => mu (N + k)
  have hTail := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_c11_bounded_bundle_subsequence d uTail duTail xiTail
    muTail H hμfinite C hBound hReactionOrder
  rcases hTail with
    ⟨uLimit, duLimit, xiLimit, muLimit, τ, hτ, huWeak, hduWeak,
      hxiWeak, hNonneg, hUpper, hWeakStar⟩
  let σ : ℕ → ℕ := fun k => N + τ k
  have hσ : StrictMono σ := by
    intro i j hij
    change N + τ i < N + τ j
    exact Nat.add_lt_add_left (hτ hij) N
  refine ⟨uLimit, duLimit, xiLimit, muLimit, σ, hσ, ?_, ?_, ?_,
    hNonneg, hUpper, ?_⟩
  · intro L
    simpa only [σ, uTail] using huWeak L
  · intro L
    simpa only [Wiener.Resolutivity.Obstacle.proveRN155cTailDualTimeNormedAddCommGroup,
      Wiener.Resolutivity.Obstacle.proveRN155cTailDualTimeNormedSpace, Wiener.Resolutivity.Obstacle.proveRN155cTailDualTimeModule,
      σ, duTail] using hduWeak L
  · intro L
    simpa only [σ, xiTail] using hxiWeak L
  · intro v
    simpa only [σ, muTail] using hWeakStar v

end Wiener.Resolutivity.Obstacle
end
