/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Logic.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
namespace Wiener.Resolutivity.Obstacle
/-- Extend an existing five-witness construction without changing its witnesses. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_extend_tuple {A B C D E F : Type*}
    (R : A → B → C → D → E → Prop)
    (S T : A → B → C → D → E → F → Prop)
    (h : ∃ a b c d e, R a b c d e ∧ ∃ f, S a b c d e f)
    (ht : ∀ a b c d e f, R a b c d e → S a b c d e f → T a b c d e f) :
    ∃ a b c d e, R a b c d e ∧ ∃ f, S a b c d e f ∧ T a b c d e f := by
  obtain ⟨a,b,c,d,e,hr,f,hs⟩ := h
  exact ⟨a,b,c,d,e,hr,f,hs,ht a b c d e f hr hs⟩
end Wiener.Resolutivity.Obstacle
