/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.AnchorBound
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data

public section
noncomputable section

namespace Wiener.Resolutivity.Data

open MeasureTheory Filter
open scoped ENNReal Topology

/-- The source anchoring estimate and locally uniform diagonal representative theorem. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.Data.anchor_and_diagonal_limit {n : ℕ}
    (_hn : 1 ≤ n) (u : ℕ → PParabolic.Space n → ℝ) (L : NNReal) (M : ℝ)
    (hcont : ∀ k, Continuous (u k))
    (hLip : ∀ k x y, |u k x-u k y| ≤ (L:ℝ)*PParabolic.spatialLength (x-y))
    (hLp : ∀ k, MemLp (u k) (ENNReal.ofReal 2) volume)
    (hL2 : ∀ k, Real.sqrt (∫ x, |u k x| ^ (2:ℝ) ∂volume) ≤ M) :
    (∀ k x₀ r, 0 < r →
      |u k x₀| ≤ M / Real.sqrt (volume (PParabolic.euclideanBall (n := n) r)).toReal + (L:ℝ)*r) ∧
    (∀ k x₀ r, 0 < r →
      (∀ x ∈ {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r},
        |u k x₀| ≤ |u k x| + (L:ℝ)*r) ∧
      0 < volume {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r} ∧
      volume {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r} < ⊤ ∧
      volume {y : PParabolic.Space n | PParabolic.spatialLength (x₀-y) < r} =
        volume (PParabolic.euclideanBall (n := n) r)) ∧
    (∀ x₀ : PParabolic.Space n, ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ k x,
      PParabolic.spatialLength (x₀-x) ≤ R → |u k x| ≤ C) ∧
    (∀ x₀ : PParabolic.Space n, ∀ R : ℝ, 0 ≤ R → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ k x y,
        PParabolic.spatialLength (x₀-x) ≤ R → PParabolic.spatialLength (x₀-y) ≤ R →
        PParabolic.spatialLength (x-y) < δ → |u k x-u k y| < ε) ∧
    (∀ g : PParabolic.Space n → ℝ, Continuous g → g =ᵐ[volume] 0 → ∀ x, g x = 0) ∧
    (∀ f : PParabolic.Space n → ℝ,
      (∀ R : ℝ, 0 < R →
        MemLp f (ENNReal.ofReal 2) (volume.restrict (PParabolic.euclideanBall (n := n) R))) →
      (∀ R : ℝ, 0 < R →
        Tendsto (fun k => eLpNorm (fun x => u k x - f x) (ENNReal.ofReal 2)
          (volume.restrict (PParabolic.euclideanBall (n := n) R))) atTop (𝓝 0)) →
      ∃ (v : PParabolic.Space n → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
        (∀ x y, |v x-v y| ≤ (L:ℝ)*PParabolic.spatialLength (x-y)) ∧ Continuous v ∧
        (∀ K : Set (PParabolic.Space n), IsCompact K →
          TendstoUniformlyOn (fun j => u (σ j)) v atTop K) ∧
        (∀ R : ℝ, 0 < R → v =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R)] f) ∧
        v =ᵐ[volume] f ∧
        (∃ g : ∀ (m : ℕ), {x : PParabolic.Space n // PParabolic.spatialLength x ≤ (m:ℝ)+1} → ℝ,
          (∀ (m : ℕ), TendstoUniformly (fun j (x : {y : PParabolic.Space n // PParabolic.spatialLength y ≤ (m:ℝ)+1}) =>
            u (σ j) x.1) (g m) atTop) ∧
          (∀ (m k : ℕ), m ≤ k → ∀ (x : PParabolic.Space n), ∀ hxm : PParabolic.spatialLength x ≤ (m:ℝ)+1,
            ∀ hxk : PParabolic.spatialLength x ≤ (k:ℝ)+1,
              g k ⟨x,hxk⟩ = g m ⟨x,hxm⟩)) ∧
        (∀ w : PParabolic.Space n → ℝ,
          (∀ x y, |w x-w y| ≤ (L:ℝ)*PParabolic.spatialLength (x-y)) → Continuous w →
          (∀ R : ℝ, 0 < R → w =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R)] f) → w = v) ∧
        (∀ (τ : ℕ → ℕ) (w : PParabolic.Space n → ℝ), StrictMono τ →
          (∀ K : Set (PParabolic.Space n), IsCompact K →
            TendstoUniformlyOn (fun j => u (τ j)) w atTop K) →
          (∀ x y, |w x-w y| ≤ (L:ℝ)*PParabolic.spatialLength (x-y)) → Continuous w →
          (∀ R : ℝ, 0 < R → w =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R)] f) ∧ w = v)) := by
  have _ := hcont
  exact PParabolic.FunctionSpaces.Internal.lipschitz_L2loc_limit_representative u L M hLip hLp hL2

end Wiener.Resolutivity.Data
