/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison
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
open Wiener.Evolution
namespace Wiener.Resolutivity.Dirichlet
section
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.parentGraphA : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.parentGraphS : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.parentDualA : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.parentDualS : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_barrier_lift_comparison
    (hn : 1 ≤ n) (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    (w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hw₁ : MemLp w₁ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hw₂ : MemLp w₂ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (ℓ₁ ℓ₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD)
    (hℓ₁ : MemLp ℓ₁ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hℓ₂ : MemLp ℓ₂ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (F₁ F₂ : PParabolic.Space n × ℝ → ℝ)
    (hFc₁ : ContinuousOn F₁ (closure D ×ˢ Icc a b))
    (hFc₂ : ContinuousOn F₂ (closure D ×ˢ Icc a b))
    (hFv₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ₁ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)))
    (hFv₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ₂ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₂ (x,t.val)))
    (W₁ W₂ L₁ L₂ : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hWv₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ t) = W₁.interior t)
    (hWv₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₂ t) = W₂.interior t)
    (hLv₁ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L₁ t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)))
    (hLv₂ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L₂ t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₂ (x,t.val)))
    (d₁ e₁ d₂ e₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₁ : MemLp e₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₂ : MemLp e₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hWd₁ : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d₁) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((W₁) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hLd₁ : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (e₁) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((L₁) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hWd₂ : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d₂) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((W₂) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hLd₂ : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (e₂) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((L₂) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ x ∈ frontier D, F₁ (x,t.val) ≤ F₂ (x,t.val))
    (hsub : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a b d₁ e₁
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁ t)+ℓ₁ t).val.snd x))
    (hsuper : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a b d₂ e₂
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₂ t)+ℓ₂ t).val.snd x))
    (hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (W₁+L₁) (PParabolic.FunctionSpaces.Evolution.initialTime hab) x ≤ (W₂+L₂) (PParabolic.FunctionSpaces.Evolution.initialTime hab) x)
 :
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      ‖Lp.posPart (((W₁+L₁)-(W₂+L₂)) t)‖ = 0) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (W₁+L₁) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x ≤ (W₂+L₂) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) := by
  have hh := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_ordered_comparison p hD hn hDb hab w₁ w₂ hw₁ hw₂ ℓ₁ ℓ₂
    hℓ₁ hℓ₂ F₁ F₂ hFc₁ hFc₂ hFv₁ hFv₂ W₁ W₂ L₁ L₂ hWv₁ hWv₂ hLv₁ hLv₂
    d₁ e₁ d₂ e₂ hd₁ he₁ hd₂ he₂ hWd₁ hLd₁ hWd₂ hLd₂ hboundary hsub hsuper hinit
  obtain ⟨q, _, _, _, _, _, _, _, hfinal⟩ := hh.2.2.2.2
  constructor
  · intro t
    exact (hfinal t).2.1
  · filter_upwards with t
    exact (hfinal (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).2.2
end
end Wiener.Resolutivity.Dirichlet
end
