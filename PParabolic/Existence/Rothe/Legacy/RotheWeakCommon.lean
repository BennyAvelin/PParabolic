/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.Rothe.Legacy.RotheWeakSubsequence
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Obstacle

/-- Four bounded sequences admit one weak subsequence; an injective time map
and a vanishing strong gap identify the two primal limits. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_common_weak_limit_of_gap
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : ℝ} (hT : 0 < T) (p : PParabolic.Exponent)
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (J : Lp V p.q (PParabolic.FunctionSpaces.timeMeasure T) →L[ℝ] Lp H p.q (PParabolic.FunctionSpaces.timeMeasure T))
    (hJ : Function.Injective J)
    (x z : ℕ → Lp V p.q (PParabolic.FunctionSpaces.timeMeasure T))
    (d b : ℕ → Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure T))
    (hx : ∃ C : ℝ, ∀ j, ‖x j‖ ≤ C)
    (hz : ∃ C : ℝ, ∀ j, ‖z j‖ ≤ C)
    (hd : ∃ C : ℝ, ∀ j, ‖d j‖ ≤ C)
    (hb : ∃ C : ℝ, ∀ j, ‖b j‖ ≤ C)
    (hgap : Tendsto (fun j => ‖J (z j - x j)‖) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (u : Lp V p.q (PParabolic.FunctionSpaces.timeMeasure T))
        (D B : Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure T)),
      StrictMono σ ∧
      (∀ L : StrongDual ℝ (Lp V p.q (PParabolic.FunctionSpaces.timeMeasure T)),
        Tendsto (fun j => L (x (σ j))) atTop (𝓝 (L u))) ∧
      (∀ L : StrongDual ℝ (Lp V p.q (PParabolic.FunctionSpaces.timeMeasure T)),
        Tendsto (fun j => L (z (σ j))) atTop (𝓝 (L u))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure T)),
        Tendsto (fun j => L (d (σ j))) atTop (𝓝 (L D))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure T)),
        Tendsto (fun j => L (b (σ j))) atTop (𝓝 (L B))) := by
  obtain ⟨σ, U, Z, D, B, hσ, hU, hZ, hD, hB⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_exists_common_weak_subsequence_four hT p hV x z d b hx hz hd hb
  have hsub : Tendsto (fun j => J (z (σ j) - x (σ j))) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero).2 (hgap.comp hσ.tendsto_atTop)
  have heq : U = Z := PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_weak_limits_equal_of_strong_difference J hJ
    (fun j => x (σ j)) (fun j => z (σ j)) U Z hU hZ hsub
  refine ⟨σ, U, D, B, hσ, hU, ?_, hD, hB⟩
  simpa only [heq] using hZ

end Wiener.Resolutivity.Obstacle
end
