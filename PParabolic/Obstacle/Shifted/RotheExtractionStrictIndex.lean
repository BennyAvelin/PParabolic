/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Data.Nat.Order.Lemmas
import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
namespace Wiener.Resolutivity.Obstacle

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionIndex (sigma : ℕ → ℕ) : ℕ → ℕ := fun j => sigma j + 1

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtraction_index_strict {sigma : ℕ → ℕ}
    (hsigma : StrictMono sigma) :
    StrictMono (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionIndex sigma) := by
  intro i j hij
  have hs := hsigma hij
  simp only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionIndex]
  omega

end Wiener.Resolutivity.Obstacle
end
