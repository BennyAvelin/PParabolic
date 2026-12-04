/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
namespace Wiener.Resolutivity.Obstacle

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_comparison_algebra (T₀ T₁ I₀ I₁ Q₀ Q₁ en total M E R : ℝ)
    (h₀ : 0 ≤ T₀+I₀-Q₀) (h₁ : 0 ≤ T₁+I₁-Q₁)
    (ht : T₀+T₁ = -en) (hq : Q₀+Q₁ = 0) (hf : I₀+I₁ = -total)
    (hs : total = M+E) (hb : -E ≤ R) :
    0 ≤ (T₀+I₀-Q₀)+(T₁+I₁-Q₁) ∧ en+total ≤ 0 ∧ en+M ≤ R := by
  refine ⟨add_nonneg h₀ h₁, ?_, ?_⟩
  · linarith only [h₀,h₁,ht,hq,hf]
  · linarith only [h₀,h₁,ht,hq,hf,hs,hb]
end Wiener.Resolutivity.Obstacle
